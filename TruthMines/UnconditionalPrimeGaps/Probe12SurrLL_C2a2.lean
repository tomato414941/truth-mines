import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_ccc2_p0 : List (List Int) := [
  [
    Int.ofNat 2637151962906214, Int.negSucc 5258214922485775, Int.ofNat 4848789391101594, Int.negSucc 3503885969933392, Int.ofNat 1399679761087507, Int.ofNat 503504571349415, Int.negSucc 1322750003606698, Int.ofNat 1010787387406045,
    Int.negSucc 231610456125104, Int.negSucc 336263434579006, Int.ofNat 470494357664777, Int.negSucc 333089420065827, Int.ofNat 155026396855975, Int.negSucc 46999162799521, Int.ofNat 7464320542824, Int.negSucc 198632321732,
    Int.ofNat 521988467169, Int.negSucc 614215711210, Int.ofNat 260007850157, Int.negSucc 69298719558, Int.negSucc 23756383059, Int.ofNat 104745674872, Int.negSucc 84045378888, Int.negSucc 9200116071,
    Int.ofNat 47194204519, Int.negSucc 16056116508, Int.negSucc 10630859044, Int.ofNat 8061644257, Int.negSucc 301280336, Int.negSucc 1060461883, Int.ofNat 947652594, Int.negSucc 729554264,
    Int.negSucc 264404474, Int.ofNat 453696391, Int.ofNat 19613837, Int.negSucc 35296269, Int.negSucc 11022194, Int.negSucc 110680400, Int.ofNat 25064611, Int.ofNat 100045934,
    Int.negSucc 19704328, Int.negSucc 59494509, Int.ofNat 5472388, Int.ofNat 30686071, Int.ofNat 6740010, Int.negSucc 13956797, Int.negSucc 12849208, Int.ofNat 3699536,
    Int.ofNat 13220381, Int.ofNat 2915389, Int.negSucc 9588239, Int.negSucc 6474246, Int.ofNat 3637116, Int.ofNat 6345033, Int.ofNat 2117168, Int.negSucc 2506437,
    Int.negSucc 3797134, Int.negSucc 1350712, Int.ofNat 1206407, Int.ofNat 1408551, Int.ofNat 680465, Int.ofNat 78010, Int.negSucc 257612, Int.negSucc 220912,
    Int.negSucc 102454, Int.negSucc 34604, Int.ofNat 3882, Int.ofNat 8385, Int.ofNat 6008, Int.ofNat 3224, Int.ofNat 1153, Int.ofNat 457,
    Int.ofNat 115, Int.ofNat 37, Int.ofNat 7, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4296373707284766, Int.ofNat 7393220897482284, Int.negSucc 4506332869477222, Int.ofNat 1504327635737937, Int.ofNat 340143623539010, Int.negSucc 786053596468015, Int.ofNat 434078855186852, Int.negSucc 13507112354274,
    Int.negSucc 135018301677758, Int.ofNat 69697068893546, Int.ofNat 27461822970631, Int.negSucc 60737990942261, Int.ofNat 41452881716328, Int.negSucc 13388634286515, Int.negSucc 605727745073, Int.ofNat 2004069441706,
    Int.ofNat 417031951779, Int.negSucc 1578628071339, Int.ofNat 1056216482454, Int.negSucc 145473350001, Int.negSucc 298378466090, Int.ofNat 262179925970, Int.negSucc 72972754780, Int.negSucc 46494590033,
    Int.ofNat 60187476660, Int.negSucc 22988478741, Int.negSucc 8895431240, Int.ofNat 14642625260, Int.negSucc 4913617420, Int.negSucc 2674696044, Int.ofNat 3159764996, Int.negSucc 797645358,
    Int.negSucc 724295276, Int.ofNat 551048971, Int.negSucc 43336136, Int.ofNat 42505450, Int.ofNat 67513231, Int.negSucc 223372987, Int.ofNat 7840491, Int.ofNat 174954551,
    Int.negSucc 30967846, Int.negSucc 98721661, Int.ofNat 16340004, Int.ofNat 50895787, Int.ofNat 5521488, Int.negSucc 23882002, Int.negSucc 19104621, Int.ofNat 6172657,
    Int.ofNat 21789760, Int.ofNat 6385044, Int.negSucc 16136852, Int.negSucc 13736929, Int.ofNat 5546381, Int.ofNat 13821865, Int.ofNat 4827809, Int.negSucc 6039590,
    Int.negSucc 7434020, Int.negSucc 2252079, Int.ofNat 2110778, Int.ofNat 2851646, Int.ofNat 1454998, Int.ofNat 58282, Int.negSucc 488043, Int.negSucc 433788,
    Int.negSucc 217315, Int.negSucc 59716, Int.ofNat 4944, Int.ofNat 17198, Int.ofNat 12314, Int.ofNat 6094, Int.ofNat 2457, Int.ofNat 838,
    Int.ofNat 251, Int.ofNat 66, Int.ofNat 15, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17663186837936360, Int.ofNat 32893852186791741, Int.negSucc 26052170495451619, Int.ofNat 16411230198707737, Int.negSucc 6757178405221424, Int.negSucc 58032390088483, Int.ofNat 2771125869429023, Int.negSucc 2301469809869243,
    Int.ofNat 694123379881771, Int.ofNat 465158470808004, Int.negSucc 757006603107307, Int.ofNat 540037739668540, Int.negSucc 253997203776254, Int.ofNat 85660100190404, Int.negSucc 22859546885159, Int.ofNat 5906464570042,
    Int.negSucc 572865792353, Int.negSucc 1754290773667, Int.ofNat 1614002448343, Int.negSucc 262180296071, Int.negSucc 509089937664, Int.ofNat 346011471094, Int.negSucc 1869612126, Int.negSucc 79428806174,
    Int.ofNat 33328762147, Int.negSucc 12766534787, Int.ofNat 1967029497, Int.ofNat 12265678514, Int.negSucc 8966192856, Int.negSucc 2670220922, Int.ofNat 4385074077, Int.negSucc 363685124,
    Int.negSucc 936788967, Int.ofNat 252532621, Int.negSucc 96583181, Int.ofNat 154006680, Int.ofNat 135971136, Int.negSucc 233249942, Int.negSucc 24935955, Int.ofNat 154989195,
    Int.negSucc 24944081, Int.negSucc 80478000, Int.ofNat 21521895, Int.ofNat 40941702, Int.negSucc 1711635, Int.negSucc 19977924, Int.negSucc 13200584, Int.ofNat 5069306,
    Int.ofNat 17782085, Int.ofNat 6793774, Int.negSucc 13739105, Int.negSucc 14410101, Int.ofNat 4393552, Int.ofNat 14906323, Int.ofNat 5066647, Int.negSucc 7077701,
    Int.negSucc 7200090, Int.negSucc 1788011, Int.ofNat 1876836, Int.ofNat 2893195, Int.ofNat 1506675, Int.negSucc 46710, Int.negSucc 464262, Int.negSucc 426510,
    Int.negSucc 224685, Int.negSucc 49334, Int.ofNat 2770, Int.ofNat 17795, Int.ofNat 12420, Int.ofNat 5727, Int.ofNat 2547, Int.ofNat 753,
    Int.ofNat 265, Int.ofNat 57, Int.ofNat 17, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14742202311627546, Int.ofNat 29374842165958795, Int.negSucc 28123482059294445, Int.ofNat 24101411984102547, Int.negSucc 17086235529034914, Int.ofNat 8988247196784496, Int.negSucc 2479077547274662, Int.negSucc 948918621844787,
    Int.ofNat 1661979367383371, Int.negSucc 1050084230438266, Int.ofNat 318439515767189, Int.ofNat 54559725948519, Int.negSucc 124218173073001, Int.ofNat 80238173964282, Int.negSucc 34002180241225, Int.ofNat 10264794685363,
    Int.negSucc 1400572994324, Int.negSucc 1072430279012, Int.ofNat 1111816383692, Int.negSucc 403971916141, Int.negSucc 177557098302, Int.ofNat 307723562754, Int.negSucc 133465528584, Int.negSucc 39351469255,
    Int.ofNat 72534563281, Int.negSucc 26856145387, Int.negSucc 9091216712, Int.ofNat 14018120067, Int.negSucc 5308329715, Int.negSucc 1685362296, Int.ofNat 3129731591, Int.negSucc 1207553389,
    Int.negSucc 659403878, Int.ofNat 632226010, Int.negSucc 38564951, Int.ofNat 48711911, Int.ofNat 35480352, Int.negSucc 233755417, Int.ofNat 32752048, Int.ofNat 177893843,
    Int.negSucc 43389368, Int.negSucc 98348959, Int.ofNat 21409735, Int.ofNat 50644777, Int.ofNat 3603522, Int.negSucc 24635210, Int.negSucc 18666841, Int.ofNat 7523714,
    Int.ofNat 22309263, Int.ofNat 5082471, Int.negSucc 17279373, Int.negSucc 12969014, Int.ofNat 6853853, Int.ofNat 13754077, Int.ofNat 3934294, Int.negSucc 6397122,
    Int.negSucc 7246034, Int.negSucc 1972608, Int.ofNat 2297841, Int.ofNat 2835984, Int.ofNat 1347744, Int.ofNat 1221, Int.negSucc 502382, Int.negSucc 426421,
    Int.negSucc 204650, Int.negSucc 53331, Int.ofNat 7193, Int.ofNat 17407, Int.ofNat 11969, Int.ofNat 5808, Int.ofNat 2315, Int.ofNat 774,
    Int.ofNat 232, Int.ofNat 60, Int.ofNat 14, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6825594311245057, Int.negSucc 10202986129676737, Int.ofNat 1600606575035095, Int.ofNat 7884891455870381, Int.negSucc 13843600920145712, Int.ofNat 14187351888571045, Int.negSucc 10051042934381198, Int.ofNat 4533324944704280,
    Int.negSucc 405559928026122, Int.negSucc 1355591140261841, Int.ofNat 1380690547207983, Int.negSucc 782127227830957, Int.ofNat 278168764372178, Int.negSucc 44726006852843, Int.negSucc 13147352494732, Int.ofNat 10640797627159,
    Int.negSucc 2313651187267, Int.negSucc 626543248733, Int.ofNat 726842143381, Int.negSucc 399388292757, Int.ofNat 59402262043, Int.ofNat 221338117750, Int.negSucc 217154072076, Int.ofNat 14485776414,
    Int.ofNat 91594049412, Int.negSucc 44151177413, Int.negSucc 13341329623, Int.ofNat 16559984828, Int.negSucc 3368980947, Int.negSucc 1063751484, Int.ofNat 2098672691, Int.negSucc 1847531302,
    Int.negSucc 313675394, Int.ofNat 931325534, Int.negSucc 43641725, Int.negSucc 45724827, Int.negSucc 41062735, Int.negSucc 222644249, Int.ofNat 88063504, Int.ofNat 189402287,
    Int.negSucc 66132188, Int.negSucc 110255282, Int.ofNat 25937144, Int.ofNat 58475106, Int.ofNat 5588695, Int.negSucc 29420079, Int.negSucc 22070187, Int.ofNat 10733456,
    Int.ofNat 25657124, Int.ofNat 2687359, Int.negSucc 20230750, Int.negSucc 11179694, Int.ofNat 9092218, Int.ofNat 12629222, Int.ofNat 2838021, Int.negSucc 5958912,
    Int.negSucc 7269093, Int.negSucc 1978039, Int.ofNat 2706275, Int.ofNat 2758719, Int.ofNat 1186326, Int.ofNat 22549, Int.negSucc 539834, Int.negSucc 422080,
    Int.negSucc 183416, Int.negSucc 54987, Int.ofNat 11715, Int.ofNat 17113, Int.ofNat 11390, Int.ofNat 5843, Int.ofNat 2040, Int.ofNat 787,
    Int.ofNat 193, Int.ofNat 61, Int.ofNat 11, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24296188140539330, Int.negSucc 45473039633779550, Int.ofNat 36477674567111093, Int.negSucc 23215023942724690, Int.ofNat 9061613242651473, Int.ofNat 1883188867742392, Int.negSucc 7074357786428101, Int.ofNat 6941822872199353,
    Int.negSucc 4105566395173427, Int.ofNat 1274393553380520, Int.ofNat 251407943459550, Int.negSucc 584601123922207, Int.ofNat 385675400813257, Int.negSucc 147873808252780, Int.ofNat 27754577983820, Int.ofNat 3595758775005,
    Int.negSucc 3086506509276, Int.negSucc 510281071538, Int.ofNat 1198927519207, Int.negSucc 492844711563, Int.negSucc 88475217151, Int.ofNat 241919897224, Int.negSucc 154637441645, Int.ofNat 16435537390,
    Int.ofNat 56691713277, Int.negSucc 43340149633, Int.ofNat 1870005633, Int.ofNat 15147583395, Int.negSucc 8064617154, Int.negSucc 789675912, Int.ofNat 2994915352, Int.negSucc 1567843990,
    Int.negSucc 281033651, Int.ofNat 686283150, Int.negSucc 160651601, Int.ofNat 38566593, Int.ofNat 13299689, Int.negSucc 215858760, Int.ofNat 79347686, Int.ofNat 161556855,
    Int.negSucc 75017006, Int.negSucc 89982033, Int.ofNat 37932602, Int.ofNat 49409419, Int.negSucc 4300059, Int.negSucc 27538162, Int.negSucc 15389313, Int.ofNat 11858025,
    Int.ofNat 21824817, Int.ofNat 1156586, Int.negSucc 18525973, Int.negSucc 10515561, Int.ofNat 8762451, Int.ofNat 13148240, Int.ofNat 2544577, Int.negSucc 7051362,
    Int.negSucc 6984587, Int.negSucc 1294042, Int.ofNat 2647695, Int.ofNat 2724380, Int.ofNat 1157741, Int.negSucc 103520, Int.negSucc 533200, Int.negSucc 404432,
    Int.negSucc 180171, Int.negSucc 42363, Int.ofNat 11819, Int.ofNat 17393, Int.ofNat 11207, Int.ofNat 5342, Int.ofNat 1989, Int.ofNat 687,
    Int.ofNat 186, Int.ofNat 51, Int.ofNat 10, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16897429593657397, Int.negSucc 34490833050368834, Int.ofNat 35185518225000985, Int.negSucc 32973637880585692, Int.ofNat 26137739083520664, Int.negSucc 15895734367410978, Int.ofNat 5695541305165761, Int.ofNat 1222140205044892,
    Int.negSucc 3821679641406064, Int.ofNat 3330405899970799, Int.negSucc 1776092832655542, Int.ofNat 551240949345756, Int.negSucc 12517685277868, Int.negSucc 82838246599274, Int.ofNat 39836634425065, Int.negSucc 4330638886554,
    Int.negSucc 3079457704029, Int.negSucc 34785500205, Int.ofNat 1707264893094, Int.negSucc 788728811646, Int.negSucc 225888020098, Int.ofNat 324456276241, Int.negSucc 89317289286, Int.negSucc 3892932518,
    Int.ofNat 16292910163, Int.negSucc 32971869589, Int.ofNat 19894413306, Int.ofNat 10357942035, Int.negSucc 13885327356, Int.ofNat 207411548, Int.ofNat 4336314642, Int.negSucc 1230033019,
    Int.negSucc 401170220, Int.ofNat 299849072, Int.negSucc 251328143, Int.ofNat 193707902, Int.ofNat 80793270, Int.negSucc 223977992, Int.ofNat 55967196, Int.ofNat 127107220,
    Int.negSucc 77036060, Int.negSucc 60425951, Int.ofNat 49123352, Int.ofNat 34058159, Int.negSucc 16017456, Int.negSucc 22425806, Int.negSucc 6454113, Int.ofNat 11576679,
    Int.ofNat 16235990, Int.ofNat 250899, Int.negSucc 15800612, Int.negSucc 10302083, Int.ofNat 8106830, Int.ofNat 14155617, Int.ofNat 2107501, Int.negSucc 8571325,
    Int.negSucc 6435975, Int.negSucc 424533, Int.ofNat 2454870, Int.ofNat 2714333, Int.ofNat 1132977, Int.negSucc 277659, Int.negSucc 507404, Int.negSucc 383673,
    Int.negSucc 179349, Int.negSucc 24737, Int.ofNat 10351, Int.ofNat 17942, Int.ofNat 11017, Int.ofNat 4642, Int.ofNat 2001, Int.ofNat 540,
    Int.ofNat 191, Int.ofNat 37, Int.ofNat 11, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 6692950929568092, Int.ofNat 10116731005984395, Int.negSucc 1632632012937773, Int.negSucc 8503970997110004, Int.ofNat 15909395563324017, Int.negSucc 17623307525553597, Int.ofNat 13807069391714175, Int.negSucc 7382020243997001,
    Int.ofNat 1802288725459563, Int.ofNat 1111135594540235, Int.negSucc 1629786908099834, Int.ofNat 1039906309687297, Int.negSucc 396822241621081, Int.ofNat 71430017772309, Int.ofNat 10590732804899, Int.negSucc 6864324300810,
    Int.negSucc 1688477094604, Int.ofNat 1410672238857, Int.ofNat 916892150542, Int.negSucc 1233609263921, Int.ofNat 282321303210, Int.ofNat 319667596906, Int.negSucc 256686464235, Int.ofNat 31213064260,
    Int.ofNat 52350693325, Int.negSucc 37906341932, Int.ofNat 11399209973, Int.ofNat 6336305695, Int.negSucc 10361238316, Int.ofNat 3146151080, Int.ofNat 2879271765, Int.negSucc 2387845257,
    Int.negSucc 78715735, Int.ofNat 622276072, Int.negSucc 164085739, Int.ofNat 138151452, Int.negSucc 46421912, Int.negSucc 230390095, Int.ofNat 124287435, Int.ofNat 138966503,
    Int.negSucc 98137337, Int.negSucc 67165031, Int.ofNat 50464065, Int.ofNat 37112402, Int.negSucc 12767968, Int.negSucc 24434339, Int.negSucc 9828742, Int.ofNat 13780949,
    Int.ofNat 19453718, Int.negSucc 2199217, Int.negSucc 19124014, Int.negSucc 8130469, Int.ofNat 11230586, Int.ofNat 12830412, Int.ofNat 79933, Int.negSucc 8219680,
    Int.negSucc 6009741, Int.negSucc 283367, Int.ofNat 2876414, Int.ofNat 2610950, Int.ofNat 880889, Int.negSucc 288753, Int.negSucc 532751, Int.negSucc 371808,
    Int.negSucc 150624, Int.negSucc 22224, Int.ofNat 14615, Int.ofNat 17529, Int.ofNat 10192, Int.ofNat 4416, Int.ofNat 1719, Int.ofNat 501,
    Int.ofNat 157, Int.ofNat 33, Int.ofNat 9, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p1 : List (List Int) := [
  [
    Int.negSucc 20865019635001318, Int.ofNat 39995538233774002, Int.negSucc 34421303611820492, Int.ofNat 24791417244220415, Int.negSucc 12598279850525018, Int.ofNat 1184118922094981, Int.ofNat 6094062809430705, Int.negSucc 8044174954417880,
    Int.ofNat 6139860822920869, Int.negSucc 3058675355059666, Int.ofNat 785063261964077, Int.ofNat 170443369756852, Int.negSucc 277224483652272, Int.ofNat 131967238739983, Int.negSucc 27941712389449, Int.negSucc 1253696760292,
    Int.ofNat 566849205643, Int.ofNat 1626292532330, Int.negSucc 527782435468, Int.negSucc 906103360779, Int.ofNat 857772536388, Int.negSucc 19930630744, Int.negSucc 369118293769, Int.ofNat 168307501119,
    Int.ofNat 59240548637, Int.negSucc 68832394935, Int.ofNat 9024024841, Int.ofNat 9335571780, Int.negSucc 6298346009, Int.ofNat 3940473413, Int.ofNat 360300796, Int.negSucc 2989756896,
    Int.ofNat 785364317, Int.ofNat 917145879, Int.negSucc 249979353, Int.ofNat 974911, Int.negSucc 151874814, Int.negSucc 178094043, Int.ofNat 209108230, Int.ofNat 128150100,
    Int.negSucc 134967174, Int.negSucc 70797650, Int.ofNat 60174532, Int.ofNat 43348890, Int.negSucc 12904513, Int.negSucc 30310782, Int.negSucc 12029272, Int.ofNat 19156592,
    Int.ofNat 22223469, Int.negSucc 7052230, Int.negSucc 22208922, Int.negSucc 4220634, Int.ofNat 14169768, Int.ofNat 10469692, Int.negSucc 1755278, Int.negSucc 7544738,
    Int.negSucc 5762379, Int.negSucc 49638, Int.ofNat 3401833, Int.ofNat 2385431, Int.ofNat 612099, Int.negSucc 274034, Int.negSucc 573253, Int.negSucc 350784,
    Int.negSucc 117019, Int.negSucc 22766, Int.ofNat 20418, Int.ofNat 16515, Int.ofNat 9174, Int.ofNat 4309, Int.ofNat 1326, Int.ofNat 506,
    Int.ofNat 105, Int.ofNat 35, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10200959946393333, Int.ofNat 21828600720473001, Int.negSucc 24858451009563467, Int.ofNat 26543524173652755, Int.negSucc 24237132595001963, Int.ofNat 17558897963082899, Int.negSucc 8810382667264570, Int.ofNat 1374718674486277,
    Int.ofNat 2585893971613090, Int.negSucc 3198824326994667, Int.ofNat 2091475925569750, Int.negSucc 854137964153562, Int.ofNat 172087827761098, Int.ofNat 27039682227184, Int.negSucc 29362795273449, Int.ofNat 7317476598573,
    Int.negSucc 365928192489, Int.ofNat 393943740811, Int.negSucc 306746290753, Int.negSucc 381804059314, Int.ofNat 621050137944, Int.negSucc 241453716988, Int.negSucc 168442911955, Int.ofNat 204494792829,
    Int.negSucc 31994173223, Int.negSucc 59234326714, Int.ofNat 34836238062, Int.ofNat 2809065797, Int.negSucc 10703858343, Int.ofNat 4947171081, Int.ofNat 408450362, Int.negSucc 2445403699,
    Int.ofNat 1083855059, Int.ofNat 509415583, Int.negSucc 386061902, Int.ofNat 95962918, Int.negSucc 117733248, Int.negSucc 137576494, Int.ofNat 210904641, Int.ofNat 73311730,
    Int.negSucc 146018594, Int.negSucc 36873447, Int.ofNat 72472692, Int.ofNat 28838450, Int.negSucc 23827147, Int.negSucc 27072677, Int.negSucc 3706180, Int.ofNat 20996784,
    Int.ofNat 16991978, Int.negSucc 10298280, Int.negSucc 19958035, Int.negSucc 1671997, Int.ofNat 14200736, Int.ofNat 9702629, Int.negSucc 2773887, Int.negSucc 8291613,
    Int.negSucc 5079167, Int.ofNat 831255, Int.ofNat 3379860, Int.ofNat 2190950, Int.ofNat 480724, Int.negSucc 394775, Int.negSucc 560027, Int.negSucc 316101,
    Int.negSucc 102296, Int.negSucc 10472, Int.ofNat 21183, Int.ofNat 15941, Int.ofNat 8509, Int.ofNat 3742, Int.ofNat 1160, Int.ofNat 419,
    Int.ofNat 86, Int.ofNat 28, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9221184415533415, Int.negSucc 16328755584597324, Int.ofNat 10352098035450366, Int.negSucc 1918897436138791, Int.negSucc 6307214821765782, Int.ofNat 11361218746723680, Int.negSucc 11762774574673783, Int.ofNat 8487872466151507,
    Int.negSucc 4096656421538175, Int.ofNat 839142219794123, Int.ofNat 556807242535286, Int.negSucc 656783255754474, Int.ofNat 335609537549580, Int.negSucc 91270176187992, Int.ofNat 3156187244514, Int.ofNat 8457544934604,
    Int.negSucc 4172534647897, Int.ofNat 927733742108, Int.ofNat 340001855274, Int.negSucc 482448923493, Int.ofNat 337873779373, Int.negSucc 225904809254, Int.ofNat 30310526378, Int.ofNat 144498895203,
    Int.negSucc 111478636591, Int.negSucc 17967434411, Int.ofNat 54155969943, Int.negSucc 11147140199, Int.negSucc 13623056758, Int.ofNat 6804429830, Int.ofNat 610395770, Int.negSucc 1608763722,
    Int.ofNat 1147511328, Int.negSucc 147089363, Int.negSucc 467415504, Int.ofNat 283410342, Int.negSucc 51952953, Int.negSucc 105059361, Int.ofNat 176429445, Int.ofNat 1373883,
    Int.negSucc 139117794, Int.ofNat 13824045, Int.ofNat 81017602, Int.ofNat 3643488, Int.negSucc 37356325, Int.negSucc 18160839, Int.ofNat 8809637, Int.ofNat 20101718,
    Int.ofNat 7974028, Int.negSucc 12226422, Int.negSucc 14997716, Int.ofNat 67120, Int.ofNat 12823618, Int.ofNat 9653100, Int.negSucc 3571522, Int.negSucc 9645477,
    Int.negSucc 3998290, Int.ofNat 1993405, Int.ofNat 3019327, Int.ofNat 2019315, Int.ofNat 407474, Int.negSucc 585770, Int.negSucc 506471, Int.negSucc 275063,
    Int.negSucc 97819, Int.ofNat 9283, Int.ofNat 18297, Int.ofNat 15681, Int.ofNat 8030, Int.ofNat 2863, Int.ofNat 1169, Int.ofNat 262,
    Int.ofNat 94, Int.ofNat 14, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 13933179151738102, Int.negSucc 27737021793407052, Int.ofNat 26566108467741349, Int.negSucc 22808372600924871, Int.ofNat 15873307268687361, Int.negSucc 7204213307461645, Int.negSucc 374381132180831, Int.ofNat 4568033155032221,
    Int.negSucc 5085594285723409, Int.ofNat 3440505677374088, Int.negSucc 1515309768038857, Int.ofNat 338803673074170, Int.ofNat 61886544504452, Int.negSucc 82837875944733, Int.ofNat 29306860722701, Int.negSucc 445283171742,
    Int.negSucc 5700984615699, Int.ofNat 3710309572242, Int.negSucc 687045226534, Int.negSucc 707284968094, Int.ofNat 613051182932, Int.negSucc 235801716049, Int.ofNat 39480246699, Int.ofNat 81073420071,
    Int.negSucc 109916334360, Int.ofNat 26490761187, Int.ofNat 41454791102, Int.negSucc 26618340125, Int.negSucc 6580237857, Int.ofNat 10095181832, Int.negSucc 1265276184, Int.negSucc 1836479136,
    Int.ofNat 1166727492, Int.negSucc 297121100, Int.negSucc 226019601, Int.ofNat 345246254, Int.negSucc 173432024, Int.negSucc 100058550, Int.ofNat 197591271, Int.negSucc 20184366,
    Int.negSucc 126573625, Int.ofNat 33002216, Int.ofNat 68672216, Int.negSucc 9339530, Int.negSucc 32720404, Int.negSucc 11243667, Int.ofNat 9138567, Int.ofNat 18038883,
    Int.ofNat 6643606, Int.negSucc 13336268, Int.negSucc 15019999, Int.ofNat 2435513, Int.ofNat 14675210, Int.ofNat 7828351, Int.negSucc 5994501, Int.negSucc 9215949,
    Int.negSucc 2729225, Int.ofNat 2347728, Int.ofNat 3068861, Int.ofNat 1816873, Int.ofNat 126713, Int.negSucc 625578, Int.negSucc 476622, Int.negSucc 248035,
    Int.negSucc 70323, Int.ofNat 15632, Int.ofNat 18833, Int.ofNat 14879, Int.ofNat 6962, Int.ofNat 2411, Int.ofNat 982, Int.ofNat 188,
    Int.ofNat 80, Int.ofNat 7, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1508723501748399, Int.negSucc 4361032104636383, Int.ofNat 7868698430409524, Int.negSucc 11981037044518309, Int.ofNat 14513156814148730, Int.negSucc 13822903859008343, Int.ofNat 10019164915829391, Int.negSucc 4968590837881616,
    Int.ofNat 915201802018505, Int.ofNat 1029371540094793, Int.negSucc 1227680023542736, Int.ofNat 707586739711113, Int.negSucc 233984249736265, Int.ofNat 21429056444533, Int.ofNat 22472720300809, Int.negSucc 13077829066080,
    Int.negSucc 10330833686, Int.ofNat 5560355289821, Int.negSucc 3954349697799, Int.ofNat 227467379692, Int.ofNat 1278630095316, Int.negSucc 645967853931, Int.negSucc 61808936949, Int.ofNat 140515943800,
    Int.negSucc 47258360581, Int.ofNat 24484037036, Int.ofNat 475298089, Int.negSucc 25353308350, Int.ofNat 11172181472, Int.ofNat 9151248730, Int.negSucc 6723068244, Int.negSucc 1860413877,
    Int.ofNat 2170477358, Int.ofNat 57364775, Int.negSucc 117619815, Int.ofNat 75554308, Int.negSucc 364787504, Int.ofNat 15701464, Int.ofNat 286888700, Int.negSucc 45360462,
    Int.negSucc 144637770, Int.ofNat 28736874, Int.ofNat 61742168, Int.negSucc 2403174, Int.negSucc 23760654, Int.negSucc 16003831, Int.ofNat 3810293, Int.ofNat 22372368,
    Int.ofNat 9403262, Int.negSucc 18603715, Int.negSucc 17247138, Int.ofNat 8218844, Int.ofNat 17283181, Int.ofNat 3220347, Int.negSucc 8236610, Int.negSucc 7189080,
    Int.negSucc 2007801, Int.ofNat 2371953, Int.ofNat 3503294, Int.ofNat 1392490, Int.negSucc 223213, Int.negSucc 531739, Int.negSucc 493049, Int.negSucc 214484,
    Int.negSucc 29286, Int.ofNat 9243, Int.ofNat 23698, Int.ofNat 12818, Int.ofNat 5591, Int.ofNat 2375, Int.ofNat 574, Int.ofNat 225,
    Int.ofNat 33, Int.ofNat 12, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8519137942384411, Int.ofNat 16207586516758594, Int.negSucc 13521659614164539, Int.ofNat 8841242031455809, Int.negSucc 2887578358584044, Int.negSucc 2610295115478715, Int.ofNat 5835170041726921, Int.negSucc 6121869282019150,
    Int.ofNat 4341870210002027, Int.negSucc 2095220083129113, Int.ofNat 545078228956935, Int.ofNat 80015809197465, Int.negSucc 148524213600900, Int.ofNat 61822119274706, Int.negSucc 110206987699, Int.negSucc 16860691249902,
    Int.ofNat 11024727868923, Int.negSucc 245018729251, Int.negSucc 5033288371962, Int.ofNat 3284759591207, Int.ofNat 185083529941, Int.negSucc 1234875900840, Int.ofNat 454419867027, Int.ofNat 160922934185,
    Int.negSucc 157088414042, Int.ofNat 26005234931, Int.ofNat 11353603477, Int.negSucc 14968274789, Int.ofNat 11729237954, Int.ofNat 1372565115, Int.negSucc 7081976959, Int.ofNat 1443162355,
    Int.ofNat 2285906763, Int.negSucc 829723774, Int.negSucc 239353917, Int.ofNat 109502264, Int.negSucc 256029241, Int.ofNat 145960689, Int.ofNat 223702809, Int.negSucc 141798603,
    Int.negSucc 121109582, Int.ofNat 75844225, Int.ofNat 60212263, Int.negSucc 21305484, Int.negSucc 31372509, Int.negSucc 10054380, Int.ofNat 13771487, Int.ofNat 22446845,
    Int.ofNat 536508, Int.negSucc 21614254, Int.negSucc 11343741, Int.ofNat 12073396, Int.ofNat 15017036, Int.ofNat 594976, Int.negSucc 8684278, Int.negSucc 6811904,
    Int.negSucc 985226, Int.ofNat 3147231, Int.ofNat 3218889, Int.ofNat 978052, Int.negSucc 349738, Int.negSucc 578997, Int.negSucc 452164, Int.negSucc 164098,
    Int.negSucc 14027, Int.ofNat 15334, Int.ofNat 23203, Int.ofNat 11104, Int.ofNat 4710, Int.ofNat 1956, Int.ofNat 389, Int.ofNat 193,
    Int.ofNat 12, Int.ofNat 12, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8155385705493269, Int.ofNat 16803359560996295, Int.negSucc 17623179629416133, Int.ofNat 17251743022744464, Int.negSucc 14448571815219362, Int.ofNat 9349393906969746, Int.negSucc 3599158461026332, Int.negSucc 736529555885506,
    Int.ofNat 2586493575464464, Int.negSucc 2376531313672867, Int.ofNat 1334184670456066, Int.negSucc 452632068025309, Int.ofNat 40392893390225, Int.ofNat 49368180047213, Int.negSucc 27346676897903, Int.negSucc 1710261091510,
    Int.ofNat 13121567129891, Int.negSucc 9211038395936, Int.ofNat 229064454199, Int.ofNat 4118829584413, Int.negSucc 2437680848226, Int.negSucc 369933435501, Int.ofNat 1008656686909, Int.negSucc 273580785378,
    Int.negSucc 191560303504, Int.ofNat 131251350806, Int.ofNat 2942596909, Int.negSucc 27650449388, Int.ofNat 10907699986, Int.negSucc 227785888, Int.negSucc 4324402420, Int.ofNat 3028201771,
    Int.ofNat 806342438, Int.negSucc 1408033063, Int.ofNat 160821879, Int.ofNat 203691566, Int.negSucc 229625547, Int.ofNat 189752831, Int.ofNat 127825522, Int.negSucc 195091201,
    Int.negSucc 60535261, Int.ofNat 112062557, Int.ofNat 37783625, Int.negSucc 42854355, Int.negSucc 30285881, Int.ofNat 1800318, Int.ofNat 21261316, Int.ofNat 17254003,
    Int.negSucc 8484925, Int.negSucc 21048210, Int.negSucc 4436143, Int.ofNat 13989478, Int.ofNat 11950325, Int.negSucc 1303899, Int.negSucc 9038203, Int.negSucc 6519387,
    Int.ofNat 411876, Int.ofNat 3838420, Int.ofNat 2631045, Int.ofNat 633248, Int.negSucc 424771, Int.negSucc 655901, Int.negSucc 374714, Int.negSucc 114624,
    Int.negSucc 9233, Int.ofNat 26055, Int.ofNat 19537, Int.ofNat 9613, Int.ofNat 4202, Int.ofNat 1254, Int.ofNat 408, Int.ofNat 94,
    Int.ofNat 21, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 3478878964775011, Int.negSucc 5815605498273836, Int.ofNat 2444548649196308, Int.ofNat 2588336704887170, Int.negSucc 7690622491818882, Int.ofNat 10729785682651677, Int.negSucc 10447957590743500, Int.ofNat 7444440662469679,
    Int.negSucc 3662008887716685, Int.ofNat 882243733386475, Int.ofNat 325322133617220, Int.negSucc 449425205451306, Int.ofNat 218469626174258, Int.negSucc 38112322638551, Int.negSucc 23005417952270, Int.ofNat 19252439994606,
    Int.ofNat 473907616010, Int.negSucc 11389684936878, Int.ofNat 7995663891649, Int.ofNat 430495219018, Int.negSucc 3711156621263, Int.ofNat 1572078426057, Int.ofNat 676665485982, Int.negSucc 740652271834,
    Int.ofNat 34995326640, Int.ofNat 179502808814, Int.negSucc 54495091700, Int.negSucc 19765990005, Int.ofNat 16195759474, Int.negSucc 5640453575, Int.negSucc 2045433514, Int.ofNat 4786454100,
    Int.negSucc 531987849, Int.negSucc 1820428839, Int.ofNat 400168296, Int.ofNat 228624100, Int.negSucc 87600805, Int.ofNat 247746310, Int.negSucc 25785942, Int.negSucc 251150104,
    Int.ofNat 20739842, Int.ofNat 151389283, Int.ofNat 11068807, Int.negSucc 68483082, Int.negSucc 30263913, Int.ofNat 17834286, Int.ofNat 31226017, Int.ofNat 8242267,
    Int.negSucc 20299482, Int.negSucc 17286346, Int.ofNat 4997028, Int.ofNat 13682890, Int.ofNat 7190517, Int.negSucc 2070615, Int.negSucc 8870623, Int.negSucc 6555116,
    Int.ofNat 2118718, Int.ofNat 4475748, Int.ofNat 1692007, Int.ofNat 399448, Int.negSucc 443059, Int.negSucc 766114, Int.negSucc 254008, Int.negSucc 75354,
    Int.negSucc 11801, Int.ofNat 40628, Int.ofNat 12116, Int.ofNat 9274, Int.ofNat 3513, Int.ofNat 576, Int.ofNat 507, Int.negSucc 28,
    Int.ofNat 45, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p2 : List (List Int) := [
  [
    Int.ofNat 11366598752794356, Int.negSucc 22969185393797819, Int.ofNat 22864403510643760, Int.negSucc 20684017991169309, Int.ofNat 15384092720701394, Int.negSucc 7863079840833172, Int.ofNat 668022343693391, Int.ofNat 3749142747125416,
    Int.negSucc 4699065256638714, Int.ofNat 3380195640857622, Int.negSucc 1588259690043719, Int.ofNat 417572344678492, Int.ofNat 16101288475789, Int.negSucc 59151520466206, Int.ofNat 8504651426347, Int.ofNat 21698652002241,
    Int.negSucc 19333696155609, Int.ofNat 2215685100150, Int.ofNat 9011310232339, Int.negSucc 6850200579064, Int.negSucc 365162872249, Int.ofNat 3031601949910, Int.negSucc 1094457406558, Int.negSucc 670904948958,
    Int.ofNat 545246020561, Int.ofNat 58111453808, Int.negSucc 155104032733, Int.ofNat 13710543797, Int.ofNat 29327382585, Int.negSucc 7295446673, Int.negSucc 1390181171, Int.ofNat 1908113474,
    Int.negSucc 2216864143, Int.negSucc 196864670, Int.ofNat 1365187213, Int.negSucc 182054599, Int.negSucc 428398629, Int.ofNat 177121843, Int.ofNat 7369893, Int.negSucc 111997083,
    Int.ofNat 84734528, Int.ofNat 67842674, Int.negSucc 57752741, Int.negSucc 40170711, Int.ofNat 17123283, Int.ofNat 17746915, Int.ofNat 4719326, Int.ofNat 894957,
    Int.negSucc 7313243, Int.negSucc 12941326, Int.negSucc 1174671, Int.ofNat 15182047, Int.ofNat 11054709, Int.negSucc 7337122, Int.negSucc 11842475, Int.negSucc 1908546,
    Int.ofNat 3344090, Int.ofNat 2926290, Int.ofNat 2074497, Int.ofNat 89732, Int.negSucc 905156, Int.negSucc 469151, Int.negSucc 245533, Int.negSucc 71054,
    Int.ofNat 38216, Int.ofNat 19565, Int.ofNat 16582, Int.ofNat 7009, Int.ofNat 2059, Int.ofNat 861, Int.ofNat 152, Int.ofNat 46,
    Int.ofNat 11, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 3713695425128645, Int.ofNat 6360337195843357, Int.negSucc 2957119488324136, Int.negSucc 2641757384720139, Int.ofNat 8828030268091037, Int.negSucc 12883964034639627, Int.ofNat 12915399756451423, Int.negSucc 9407504575169466,
    Int.ofNat 4739900634748126, Int.negSucc 1227616627399249, Int.negSucc 332054464803646, Int.ofNat 520895919260536, Int.negSucc 253006245286073, Int.ofNat 42891874895404, Int.ofNat 20876709163453, Int.negSucc 8524779136367,
    Int.negSucc 14627477699785, Int.ofNat 18742425716404, Int.negSucc 5422882182437, Int.negSucc 6546737198843, Int.ofNat 6219871639909, Int.negSucc 2265523218, Int.negSucc 2516011205995, Int.ofNat 840855712887,
    Int.ofNat 624296552333, Int.negSucc 403081132502, Int.negSucc 110726893282, Int.ofNat 121343480483, Int.ofNat 16716014044, Int.negSucc 27264689800, Int.negSucc 2496279037, Int.ofNat 3520891434,
    Int.ofNat 89553173, Int.ofNat 1008657513, Int.ofNat 222375046, Int.negSucc 1103647807, Int.negSucc 109375782, Int.ofNat 549422902, Int.ofNat 3716409, Int.negSucc 182804856,
    Int.ofNat 31512519, Int.ofNat 38942457, Int.negSucc 23772768, Int.negSucc 1845095, Int.ofNat 4153489, Int.negSucc 7092904, Int.ofNat 9715258, Int.ofNat 14389462,
    Int.negSucc 12576555, Int.negSucc 21331007, Int.ofNat 5820161, Int.ofNat 22364122, Int.ofNat 4565038, Int.negSucc 13285760, Int.negSucc 8237604, Int.ofNat 815635,
    Int.ofNat 2523388, Int.ofNat 3154799, Int.ofNat 1944932, Int.negSucc 662639, Int.negSucc 835353, Int.negSucc 320578, Int.negSucc 261902, Int.negSucc 9735,
    Int.ofNat 47788, Int.ofNat 8867, Int.ofNat 19619, Int.ofNat 3895, Int.ofNat 1336, Int.ofNat 1026, Int.negSucc 179, Int.ofNat 152,
    Int.negSucc 38, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8789685267552483, Int.ofNat 17945389891254690, Int.negSucc 18512590474199614, Int.ofNat 17961195123225339, Int.negSucc 15046414062313320, Int.ofNat 9733094773146159, Int.negSucc 3609478098788720, Int.negSucc 1087463190927930,
    Int.ofNat 3082866656741520, Int.negSucc 2784910351787784, Int.ofNat 1566973794277619, Int.negSucc 557089663702048, Int.ofNat 93724274068272, Int.ofNat 5298508814617, Int.ofNat 13125809057444, Int.negSucc 28248093315191,
    Int.ofNat 17208017803738, Int.ofNat 3858904575301, Int.negSucc 13467431421064, Int.ofNat 6799963073843, Int.ofNat 3020177596720, Int.negSucc 4677936107274, Int.ofNat 653872779191, Int.ofNat 1629345667975,
    Int.negSucc 718479288161, Int.negSucc 387548520575, Int.ofNat 300410725779, Int.ofNat 77686603893, Int.negSucc 91862469771, Int.negSucc 18385726868, Int.ofNat 23770728714, Int.ofNat 5714617127,
    Int.negSucc 4758193071, Int.negSucc 1589995152, Int.ofNat 1785437, Int.ofNat 143058818, Int.ofNat 736000751, Int.ofNat 200858277, Int.negSucc 508858658, Int.negSucc 187417295,
    Int.ofNat 224703639, Int.ofNat 118543762, Int.negSucc 60543007, Int.negSucc 68137370, Int.negSucc 11141345, Int.ofNat 35808396, Int.ofNat 35163946, Int.negSucc 13046154,
    Int.negSucc 36070717, Int.negSucc 3312413, Int.ofNat 24266551, Int.ofNat 11325598, Int.negSucc 6696598, Int.negSucc 7535944, Int.negSucc 5199996, Int.negSucc 1758287,
    Int.ofNat 4541725, Int.ofNat 4023859, Int.negSucc 81329, Int.negSucc 567021, Int.negSucc 492334, Int.negSucc 581715, Int.negSucc 66732, Int.ofNat 26351,
    Int.ofNat 5902, Int.ofNat 36110, Int.ofNat 6029, Int.ofNat 4252, Int.ofNat 1693, Int.negSucc 30, Int.ofNat 231, Int.negSucc 36,
    Int.ofNat 16, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 4264832191878616, Int.negSucc 7924355606732489, Int.ofNat 5806557818537346, Int.negSucc 1887221306822624, Int.negSucc 3055160547393750, Int.ofNat 7117811002992692, Int.negSucc 8550474483217801, Int.ofNat 7131837124952574,
    Int.negSucc 4240386624314098, Int.ofNat 1629467731660587, Int.negSucc 200873136119311, Int.negSucc 193820124698637, Int.ofNat 130627180408663, Int.negSucc 21101484706314, Int.negSucc 14888278707706, Int.ofNat 2094990847117,
    Int.ofNat 16052568722269, Int.negSucc 16783137000028, Int.ofNat 3024446782908, Int.ofNat 7742404648199, Int.negSucc 6137372450213, Int.negSucc 702169929742, Int.ofNat 3056273504025, Int.negSucc 826008845752,
    Int.negSucc 918627322878, Int.ofNat 523530346057, Int.ofNat 204543430158, Int.negSucc 193573644574, Int.negSucc 44544732819, Int.ofNat 57667315971, Int.ofNat 13721163780, Int.negSucc 15600872127,
    Int.negSucc 5188334704, Int.ofNat 3713061694, Int.ofNat 1546361495, Int.negSucc 505757777, Int.negSucc 126244296, Int.negSucc 180170298, Int.negSucc 224312288, Int.ofNat 184777184,
    Int.ofNat 205295124, Int.negSucc 77183813, Int.negSucc 118280588, Int.ofNat 3946162, Int.ofNat 48333097, Int.ofNat 22485907, Int.negSucc 6588637, Int.negSucc 19814070,
    Int.negSucc 12132934, Int.ofNat 5219659, Int.ofNat 13449361, Int.ofNat 8268814, Int.negSucc 3117633, Int.negSucc 10419302, Int.negSucc 6349277, Int.ofNat 2676945,
    Int.ofNat 5029655, Int.ofNat 2000671, Int.ofNat 17213, Int.negSucc 608501, Int.negSucc 739013, Int.negSucc 330421, Int.negSucc 25513, Int.ofNat 12486,
    Int.ofNat 29908, Int.ofNat 23686, Int.ofNat 5188, Int.ofNat 3463, Int.ofNat 976, Int.negSucc 80, Int.ofNat 220, Int.negSucc 70,
    Int.ofNat 29, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3919412880718435, Int.negSucc 8164975220242373, Int.ofNat 8964603975436447, Int.negSucc 9639129710553645, Int.ofNat 9294029976927826, Int.negSucc 7361421104232731, Int.ofNat 4243095993009352, Int.negSucc 1166203373863797,
    Int.negSucc 742824261718712, Int.ofNat 1241285563161169, Int.negSucc 891968384875635, Int.ofNat 397659234444786, Int.negSucc 107507655520371, Int.ofNat 18929499576516, Int.negSucc 15655964522584, Int.ofNat 20395082854929,
    Int.negSucc 11439442184787, Int.negSucc 3672143794544, Int.ofNat 10554801970884, Int.negSucc 5284831992194, Int.negSucc 2645673894811, Int.ofNat 4127698079180, Int.negSucc 651802565687, Int.negSucc 1542195747121,
    Int.ofNat 780105331324, Int.ofNat 361784551883, Int.negSucc 354445485883, Int.negSucc 59102632634, Int.ofNat 116711268413, Int.ofNat 11408934498, Int.negSucc 33625676840, Int.negSucc 5717741966,
    Int.ofNat 9501140638, Int.ofNat 3166316388, Int.negSucc 2733342926, Int.negSucc 1232893449, Int.ofNat 755724128, Int.ofNat 257802560, Int.negSucc 181576037, Int.ofNat 53780838,
    Int.ofNat 41672658, Int.negSucc 81816040, Int.negSucc 17878593, Int.ofNat 39262969, Int.ofNat 9261203, Int.negSucc 4697562, Int.ofNat 3306151, Int.negSucc 7028478,
    Int.negSucc 14814246, Int.ofNat 1908224, Int.ofNat 17800522, Int.ofNat 8944611, Int.negSucc 9336312, Int.negSucc 12220074, Int.negSucc 1769811, Int.ofNat 4743374,
    Int.ofNat 3604066, Int.ofNat 1428626, Int.negSucc 40262, Int.negSucc 986884, Int.negSucc 637196, Int.negSucc 126292, Int.negSucc 50735, Int.ofNat 34071,
    Int.ofNat 41060, Int.ofNat 7240, Int.ofNat 8687, Int.ofNat 1509, Int.ofNat 209, Int.ofNat 381, Int.negSucc 106, Int.ofNat 52,
    Int.negSucc 14, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2525888254880869, Int.ofNat 4834451695886166, Int.negSucc 4021805331936761, Int.ofNat 2388053020310256, Int.negSucc 123962818043738, Int.negSucc 2024895304066863, Int.ofNat 3204694735864571, Int.negSucc 3094215711617684,
    Int.ofNat 2110190774585148, Int.negSucc 1001547295125364, Int.ofNat 279341988414719, Int.negSucc 2876722243530, Int.negSucc 27648774385175, Int.ofNat 430525053004, Int.ofNat 9535730160379, Int.negSucc 866442952375,
    Int.negSucc 9433922666953, Int.ofNat 10027598020365, Int.negSucc 2029166905676, Int.negSucc 4801042632016, Int.ofNat 4252714097442, Int.ofNat 152711503963, Int.negSucc 2147525780078, Int.ofNat 852566972433,
    Int.ofNat 579523687952, Int.negSucc 517196692192, Int.negSucc 70588605744, Int.ofNat 191144772399, Int.negSucc 10281971820, Int.negSucc 55766911301, Int.ofNat 6271135873, Int.ofNat 15139279556,
    Int.negSucc 335219453, Int.negSucc 4596874637, Int.negSucc 1003870963, Int.ofNat 1737633940, Int.ofNat 737644496, Int.negSucc 741823176, Int.negSucc 351485893, Int.ofNat 305805640,
    Int.ofNat 143972385, Int.negSucc 104873162, Int.negSucc 62285272, Int.ofNat 15445940, Int.ofNat 29069444, Int.ofNat 20148042, Int.negSucc 8335763, Int.negSucc 27499045,
    Int.negSucc 7608120, Int.ofNat 18435899, Int.ofNat 15502056, Int.negSucc 2168395, Int.negSucc 10760739, Int.negSucc 7873466, Int.negSucc 184762, Int.ofNat 4895908,
    Int.ofNat 3733018, Int.ofNat 614702, Int.negSucc 692579, Int.negSucc 830129, Int.negSucc 488184, Int.negSucc 101590, Int.ofNat 12727, Int.ofNat 37092,
    Int.ofNat 29194, Int.ofNat 8930, Int.ofNat 5003, Int.ofNat 1050, Int.ofNat 169, Int.ofNat 195, Int.negSucc 63, Int.ofNat 35,
    Int.negSucc 11, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1250956958603668, Int.ofNat 2653992501556739, Int.negSucc 3051405994099398, Int.ofNat 3472616027006258, Int.negSucc 3544599171783948, Int.ofNat 2979851985832805, Int.negSucc 1867359563425845, Int.ofNat 665641473938710,
    Int.ofNat 148319497863220, Int.negSucc 420525265357378, Int.ofNat 333015423661601, Int.negSucc 157436901303459, Int.ofNat 45500245000070, Int.negSucc 9260260104334, Int.ofNat 7587986661316, Int.negSucc 9634428688250,
    Int.ofNat 5656203679060, Int.ofNat 1570259270994, Int.negSucc 5394417190299, Int.ofNat 3187786982413, Int.ofNat 1068359666333, Int.negSucc 2427687634727, Int.ofNat 758115702974, Int.ofNat 797445398440,
    Int.negSucc 675621488198, Int.negSucc 79009614783, Int.ofNat 289920207491, Int.negSucc 53689076605, Int.negSucc 87313535842, Int.ofNat 35446249204, Int.ofNat 21161013947, Int.negSucc 12826081850,
    Int.negSucc 4921472887, Int.ofNat 3100614552, Int.ofNat 1549857826, Int.negSucc 189214324, Int.negSucc 749337492, Int.negSucc 357793384, Int.ofNat 395679726, Int.ofNat 300416169,
    Int.negSucc 174331249, Int.negSucc 169074755, Int.ofNat 49447454, Int.ofNat 73529959, Int.ofNat 2723091, Int.negSucc 17908699, Int.negSucc 11033609, Int.negSucc 8126416,
    Int.negSucc 161534, Int.ofNat 12619354, Int.ofNat 12875275, Int.negSucc 3033934, Int.negSucc 13874573, Int.negSucc 6480454, Int.ofNat 4006388, Int.ofNat 4929894,
    Int.ofNat 2221271, Int.ofNat 317867, Int.negSucc 996290, Int.negSucc 842273, Int.negSucc 249734, Int.negSucc 75568, Int.ofNat 38452, Int.ofNat 45958,
    Int.ofNat 14168, Int.ofNat 10987, Int.ofNat 1813, Int.ofNat 730, Int.ofNat 288, Int.negSucc 58, Int.ofNat 47, Int.negSucc 14,
    Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 844530075164847, Int.negSucc 1613923843608782, Int.ofNat 1324267229277200, Int.negSucc 731491926705924, Int.negSucc 87014227627791, Int.ofNat 843877024894931, Int.negSucc 1225742304572266, Int.ofNat 1134012752706742,
    Int.negSucc 742944244847091, Int.ofNat 332274338260974, Int.negSucc 78339932848504, Int.negSucc 10659388781728, Int.ofNat 14247758403410, Int.negSucc 1077920593298, Int.negSucc 3503977747063, Int.ofNat 323944946035,
    Int.ofNat 3830603901174, Int.negSucc 4355476824991, Int.ofNat 1228934456033, Int.ofNat 1922722787818, Int.negSucc 2175248563675, Int.ofNat 327077295908, Int.ofNat 973787574151, Int.negSucc 693238947098,
    Int.negSucc 121241825199, Int.ofNat 367124194459, Int.negSucc 95992189721, Int.negSucc 116823289242, Int.ofNat 75606700079, Int.ofNat 23884551591, Int.negSucc 33845759638, Int.negSucc 2084764188,
    Int.ofNat 12041182989, Int.negSucc 651904693, Int.negSucc 3616875322, Int.ofNat 325647795, Int.ofNat 811071612, Int.negSucc 16130550, Int.negSucc 28823096, Int.negSucc 57443369,
    Int.negSucc 101697399, Int.ofNat 39528665, Int.ofNat 67152218, Int.negSucc 19810915, Int.negSucc 21815893, Int.ofNat 18003922, Int.ofNat 590561, Int.negSucc 24195243,
    Int.negSucc 835160, Int.ofNat 25182289, Int.ofNat 10156880, Int.negSucc 14458486, Int.negSucc 12937208, Int.ofNat 254601, Int.ofNat 4633403, Int.ofNat 3710611,
    Int.ofNat 2023124, Int.negSucc 468311, Int.negSucc 1258468, Int.negSucc 532439, Int.negSucc 165389, Int.negSucc 33360, Int.ofNat 64676, Int.ofNat 33166,
    Int.ofNat 10762, Int.ofNat 8271, Int.ofNat 661, Int.ofNat 408, Int.ofNat 255, Int.negSucc 113, Int.ofNat 64, Int.negSucc 23,
    Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p3 : List (List Int) := [
  [
    Int.ofNat 477482629124869, Int.negSucc 1004320813502099, Int.ofNat 1123751039753099, Int.negSucc 1220570142420369, Int.ofNat 1162739831830671, Int.negSucc 875749881424513, Int.ofNat 432642422717277, Int.negSucc 19462861672840,
    Int.negSucc 208541753057709, Int.ofNat 234124759065302, Int.negSucc 151946802267518, Int.ofNat 64974001137735, Int.negSucc 17569113949589, Int.ofNat 3343956817586, Int.negSucc 2612277612174, Int.ofNat 3376026036033,
    Int.negSucc 2115975208729, Int.negSucc 416638924991, Int.ofNat 2023114079048, Int.negSucc 1499205739933, Int.negSucc 138777661688, Int.ofNat 1030907010631, Int.negSucc 606545614799, Int.negSucc 198715600415,
    Int.ofNat 428897291018, Int.negSucc 117172906419, Int.negSucc 152866783443, Int.ofNat 116070401979, Int.ofNat 27063657622, Int.negSucc 58176026364, Int.ofNat 3477637112, Int.ofNat 22818157490,
    Int.negSucc 5135793473, Int.negSucc 8181885848, Int.ofNat 2760539382, Int.ofNat 2864335445, Int.negSucc 1171878395, Int.negSucc 971646456, Int.ofNat 425730859, Int.ofNat 313942502,
    Int.negSucc 119875893, Int.negSucc 103068295, Int.ofNat 5179523, Int.ofNat 37869653, Int.ofNat 33638101, Int.negSucc 10580085, Int.negSucc 40010303, Int.negSucc 7395708,
    Int.ofNat 28649219, Int.ofNat 16878350, Int.negSucc 8619153, Int.negSucc 12451955, Int.negSucc 5543261, Int.ofNat 80111, Int.ofNat 4852954, Int.ofNat 4648823,
    Int.ofNat 374354, Int.negSucc 1320050, Int.negSucc 758285, Int.negSucc 447312, Int.negSucc 137064, Int.ofNat 76051, Int.ofNat 41101, Int.ofNat 21875,
    Int.ofNat 14536, Int.ofNat 1656, Int.ofNat 1212, Int.ofNat 261, Int.negSucc 46, Int.ofNat 45, Int.negSucc 11, Int.ofNat 2,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 189203740483419, Int.ofNat 342833569226459, Int.negSucc 210331318505134, Int.negSucc 45017024263886, Int.ofNat 364419352398041, Int.negSucc 606032198681131, Int.ofNat 650464263799906, Int.negSucc 500453793561247,
    Int.ofNat 270258898151416, Int.negSucc 84610115079599, Int.negSucc 5298214038723, Int.ofNat 22542093148681, Int.negSucc 12445696086961, Int.ofNat 2704480537924, Int.ofNat 533015674841, Int.ofNat 12264211307,
    Int.negSucc 1238500289702, Int.ofNat 1489665898804, Int.negSucc 577440966765, Int.negSucc 544985794654, Int.ofNat 876763330441, Int.negSucc 355340580569, Int.negSucc 284537556257, Int.ofNat 413929509482,
    Int.negSucc 96884683892, Int.negSucc 176702944582, Int.ofNat 141928001973, Int.ofNat 27682067385, Int.negSucc 80009863140, Int.ofNat 12886662659, Int.ofNat 32239681002, Int.negSucc 12502256388,
    Int.negSucc 11464758363, Int.ofNat 6554456684, Int.ofNat 4295192044, Int.negSucc 2889114624, Int.negSucc 1830273373, Int.ofNat 1180795455, Int.ofNat 835209578, Int.negSucc 432024889,
    Int.negSucc 377479790, Int.ofNat 116759299, Int.ofNat 157911791, Int.negSucc 1150349, Int.negSucc 51628899, Int.negSucc 23884326, Int.ofNat 3183883, Int.ofNat 12417538,
    Int.ofNat 11168936, Int.ofNat 6116401, Int.negSucc 4112548, Int.negSucc 12577583, Int.negSucc 6870433, Int.ofNat 4684629, Int.ofNat 6497513, Int.ofNat 1958425,
    Int.negSucc 549600, Int.negSucc 1048803, Int.negSucc 811095, Int.negSucc 277962, Int.ofNat 4263, Int.ofNat 62694, Int.ofNat 38089, Int.ofNat 17764,
    Int.ofNat 8991, Int.ofNat 471, Int.ofNat 870, Int.ofNat 137, Int.negSucc 117, Int.ofNat 91, Int.negSucc 41, Int.ofNat 15,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 230005691750566, Int.ofNat 474463311124706, Int.negSucc 502268415814168, Int.ofNat 499786607541541, Int.negSucc 417413996566566, Int.ofNat 244616567291244, Int.negSucc 36314646316807, Int.negSucc 120456367237249,
    Int.ofNat 174195909520846, Int.negSucc 141801801014052, Int.ofNat 79175468437688, Int.negSucc 30692448230753, Int.ofNat 7778773811843, Int.negSucc 1364074679529, Int.ofNat 787244734690, Int.negSucc 953712784261,
    Int.ofNat 619363852942, Int.ofNat 83823891403, Int.negSucc 618389370227, Int.ofNat 581559633961, Int.negSucc 93455614321, Int.negSucc 341274423109, Int.ofNat 348938592125, Int.negSucc 34919180637,
    Int.negSucc 199365920700, Int.ofNat 143219984152, Int.ofNat 37132391245, Int.negSucc 95555919300, Int.ofNat 20547293029, Int.ofNat 38960486790, Int.negSucc 21404222883, Int.negSucc 11765026819,
    Int.ofNat 11488796063, Int.ofNat 3308402948, Int.negSucc 4949139573, Int.negSucc 1337257014, Int.ofNat 1981225899, Int.ofNat 793529903, Int.negSucc 766001291, Int.negSucc 471683579,
    Int.ofNat 269580210, Int.ofNat 237278050, Int.negSucc 78509229, Int.negSucc 93565993, Int.ofNat 23073797, Int.ofNat 25052701, Int.negSucc 19694672, Int.negSucc 5568826,
    Int.ofNat 24464460, Int.ofNat 10085490, Int.negSucc 17366541, Int.negSucc 14231935, Int.ofNat 2461954, Int.ofNat 6681198, Int.ofNat 3677312, Int.ofNat 1192165,
    Int.negSucc 916603, Int.negSucc 1310643, Int.negSucc 512163, Int.negSucc 98319, Int.ofNat 36960, Int.ofNat 63718, Int.ofNat 29853, Int.ofNat 13305,
    Int.ofNat 3623, Int.ofNat 936, Int.ofNat 312, Int.negSucc 30, Int.ofNat 29, Int.negSucc 2, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 35918858091388, Int.negSucc 53328925870374, Int.negSucc 12786763700735, Int.ofNat 132576359060157, Int.negSucc 268543146864807, Int.ofNat 349036550398785, Int.negSucc 326335180255856, Int.ofNat 219572158173546,
    Int.negSucc 95462054614970, Int.ofNat 11449958468164, Int.ofNat 19389681036846, Int.negSucc 17815359937966, Int.ofNat 8281420797171, Int.negSucc 2194500615188, Int.ofNat 218027462743, Int.negSucc 94999330893,
    Int.ofNat 357487636850, Int.negSucc 434849003881, Int.ofNat 215608258837, Int.ofNat 121564041160, Int.negSucc 307245392719, Int.ofNat 212357275426, Int.ofNat 41475483132, Int.negSucc 192809069621,
    Int.ofNat 115904903697, Int.ofNat 50226430651, Int.negSucc 101685797459, Int.ofNat 24170372663, Int.ofNat 44112883339, Int.negSucc 30620393752, Int.negSucc 10309403294, Int.ofNat 17406996960,
    Int.negSucc 58153849, Int.negSucc 7229363505, Int.ofNat 1113605112, Int.ofNat 2553171751, Int.negSucc 434895998, Int.negSucc 858538867, Int.ofNat 22775527, Int.ofNat 302185149,
    Int.ofNat 63362341, Int.negSucc 123323696, Int.negSucc 38992728, Int.ofNat 69595434, Int.ofNat 14841917, Int.negSucc 53489809, Int.negSucc 11891092, Int.ofNat 39597679,
    Int.ofNat 17872783, Int.negSucc 17605171, Int.negSucc 15304888, Int.negSucc 1845137, Int.ofNat 2582145, Int.ofNat 5324265, Int.ofNat 4320927, Int.negSucc 517943,
    Int.negSucc 1761265, Int.negSucc 672141, Int.negSucc 359246, Int.negSucc 52874, Int.ofNat 119100, Int.ofNat 32014, Int.ofNat 21443, Int.ofNat 12204,
    Int.negSucc 1200, Int.ofNat 1697, Int.negSucc 129, Int.negSucc 80, Int.ofNat 108, Int.negSucc 59, Int.ofNat 24, Int.negSucc 8,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 93552240765259, Int.negSucc 191332727730797, Int.ofNat 196425025109180, Int.negSucc 182920274148049, Int.ofNat 132590509665572, Int.negSucc 48077949472048, Int.negSucc 40506809810132, Int.ofNat 95470220096572,
    Int.negSucc 101061582183634, Int.ofNat 72357671409079, Int.negSucc 37161393685371, Int.ofNat 13461087987098, Int.negSucc 3219011930452, Int.ofNat 516855210007, Int.negSucc 210231294065, Int.ofNat 221556667457,
    Int.negSucc 139614473095, Int.negSucc 25963231640, Int.ofNat 176604539605, Int.negSucc 201320286759, Int.ofNat 73262774288, Int.ofNat 101154221810, Int.negSucc 162394622087, Int.ofNat 63968837721,
    Int.ofNat 70231207004, Int.negSucc 95336757808, Int.ofNat 16352353099, Int.ofNat 48750406419, Int.negSucc 35792562189, Int.negSucc 9467076323, Int.ofNat 23051282815, Int.negSucc 4284377403,
    Int.negSucc 9574627352, Int.ofNat 4965090373, Int.ofNat 2842827859, Int.negSucc 2825171196, Int.negSucc 568955703, Int.ofNat 1245600828, Int.ofNat 57005723, Int.negSucc 492070346,
    Int.negSucc 20654602, Int.ofNat 190970938, Int.ofNat 48997132, Int.negSucc 69837582, Int.negSucc 54976106, Int.ofNat 14471783, Int.ofNat 36407876, Int.ofNat 8280709,
    Int.negSucc 8319041, Int.negSucc 6311066, Int.negSucc 8897863, Int.negSucc 5660651, Int.ofNat 6589745, Int.ofNat 7791355, Int.ofNat 374495, Int.negSucc 1699251,
    Int.negSucc 856010, Int.negSucc 754980, Int.negSucc 199778, Int.ofNat 142636, Int.ofNat 48324, Int.ofNat 31354, Int.ofNat 21053, Int.ofNat 784,
    Int.ofNat 1415, Int.ofNat 443, Int.negSucc 179, Int.ofNat 74, Int.negSucc 4, Int.negSucc 8, Int.ofNat 6, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3021269810560, Int.negSucc 2479173932004, Int.ofNat 31830196063759, Int.negSucc 82163376896561, Int.ofNat 134244296787642, Int.negSucc 156695676140489, Int.ofNat 133111614184972, Int.negSucc 78007807017655,
    Int.ofNat 23361420564814, Int.ofNat 8088508436615, Int.negSucc 15289903743084, Int.ofNat 10385458623818, Int.negSucc 4385259179724, Int.ofNat 1210612522711, Int.negSucc 219948936626, Int.ofNat 69013174284,
    Int.negSucc 100641174738, Int.ofNat 115888619184, Int.negSucc 64557652630, Int.negSucc 32335884113, Int.ofNat 107340266745, Int.negSucc 96361638347, Int.ofNat 5661428906, Int.ofNat 78339666784,
    Int.negSucc 74063370151, Int.ofNat 313284086, Int.ofNat 51909912690, Int.negSucc 35139675907, Int.negSucc 11415948943, Int.ofNat 27666978416, Int.negSucc 7200661053, Int.negSucc 12011916209,
    Int.ofNat 8792145592, Int.ofNat 2956796385, Int.negSucc 5571632197, Int.ofNat 91676791, Int.ofNat 2829646537, Int.negSucc 531763314, Int.negSucc 1305652642, Int.ofNat 313749767,
    Int.ofNat 571431277, Int.negSucc 102480494, Int.negSucc 232115141, Int.ofNat 11028064, Int.ofNat 80252243, Int.ofNat 710161, Int.negSucc 22404576, Int.ofNat 13770386,
    Int.ofNat 12943304, Int.negSucc 18524093, Int.negSucc 16653234, Int.ofNat 7333696, Int.ofNat 10507854, Int.ofNat 1450230, Int.negSucc 758360, Int.negSucc 809458,
    Int.negSucc 1343994, Int.negSucc 451883, Int.ofNat 150947, Int.ofNat 57520, Int.ofNat 41015, Int.ofNat 38109, Int.ofNat 3592, Int.ofNat 712,
    Int.ofNat 1881, Int.negSucc 585, Int.ofNat 110, Int.ofNat 62, Int.negSucc 60, Int.ofNat 31, Int.negSucc 12, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 29908206320581, Int.ofNat 60514983206656, Int.negSucc 59288035753083, Int.ofNat 48673352839484, Int.negSucc 23907033924792, Int.negSucc 10233122406551, Int.ofNat 40022718775153, Int.negSucc 52593589281447,
    Int.ofNat 45978225905511, Int.negSucc 29224726901177, Int.ofNat 13525036649591, Int.negSucc 4336065890939, Int.ofNat 846317615245, Int.negSucc 79390474927, Int.ofNat 27504642279, Int.negSucc 34247082141,
    Int.ofNat 17024914193, Int.ofNat 18203364292, Int.negSucc 55773593569, Int.ofNat 65879663381, Int.negSucc 27772459885, Int.negSucc 35455495651, Int.ofNat 68604244975, Int.negSucc 39744653100,
    Int.negSucc 20567586862, Int.ofNat 49919003154, Int.negSucc 25570261857, Int.negSucc 16673550267, Int.ofNat 29381044637, Int.negSucc 7202638971, Int.negSucc 14405527935, Int.ofNat 11543729113,
    Int.ofNat 3102449549, Int.negSucc 7897454444, Int.ofNat 971929008, Int.ofNat 4163897720, Int.negSucc 1377576976, Int.negSucc 1989674308, Int.ofNat 850106600, Int.ofNat 904775908,
    Int.negSucc 389051813, Int.negSucc 384083974, Int.ofNat 155975078, Int.ofNat 147548337, Int.negSucc 73856521, Int.negSucc 56099896, Int.ofNat 50019800, Int.ofNat 32212912,
    Int.negSucc 30558541, Int.negSucc 24487066, Int.ofNat 7603882, Int.ofNat 9787946, Int.ofNat 2588898, Int.ofNat 1785700, Int.negSucc 622852, Int.negSucc 2127942,
    Int.negSucc 678644, Int.ofNat 53581, Int.ofNat 32601, Int.ofNat 82170, Int.ofNat 47272, Int.ofNat 10493, Int.ofNat 3311, Int.ofNat 985,
    Int.ofNat 336, Int.negSucc 224, Int.ofNat 119, Int.negSucc 22, Int.negSucc 8, Int.ofNat 10, Int.negSucc 5, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1809326136960, Int.ofNat 7019204876337, Int.negSucc 18115619387518, Int.ofNat 35632978429331, Int.negSucc 51226299415046, Int.ofNat 53677923201027, Int.negSucc 39386689466571, Int.ofNat 16543709920493,
    Int.ofNat 2207140498266, Int.negSucc 10102685439576, Int.ofNat 9134541144438, Int.negSucc 5087416279968, Int.ofNat 1947615537077, Int.negSucc 525839629028, Int.ofNat 110421936029, Int.negSucc 32298178386,
    Int.ofNat 27539210888, Int.negSucc 27823967463, Int.ofNat 12526813724, Int.ofNat 17410708693, Int.negSucc 41348255446, Int.ofNat 36881922356, Int.negSucc 3540573182, Int.negSucc 32297110189,
    Int.ofNat 38076451571, Int.negSucc 9741984195, Int.negSucc 22634713467, Int.ofNat 26923175710, Int.negSucc 3375459952, Int.negSucc 16822409014, Int.ofNat 12484871952, Int.ofNat 3821240592,
    Int.negSucc 9567230363, Int.ofNat 1807943541, Int.ofNat 4941252155, Int.negSucc 2363017521, Int.negSucc 2172610005, Int.ofNat 1495636522, Int.ofNat 912585229, Int.negSucc 744140908,
    Int.negSucc 369516352, Int.ofNat 343757880, Int.ofNat 140227044, Int.negSucc 170115904, Int.negSucc 56892818, Int.ofNat 92330942, Int.ofNat 34532773, Int.negSucc 41636044,
    Int.negSucc 21927831, Int.ofNat 6510866, Int.ofNat 3525646, Int.ofNat 3846523, Int.ofNat 6022172, Int.negSucc 279814, Int.negSucc 2924584, Int.negSucc 866188,
    Int.negSucc 180482, Int.negSucc 43191, Int.ofNat 142030, Int.ofNat 58991, Int.ofNat 19522, Int.ofNat 8250, Int.ofNat 139, Int.ofNat 1248,
    Int.negSucc 467, Int.ofNat 150, Int.ofNat 9, Int.negSucc 35, Int.ofNat 23, Int.negSucc 10, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p4 : List (List Int) := [
  [
    Int.ofNat 7206078722649, Int.negSucc 14007328733905, Int.ofNat 11493250485407, Int.negSucc 4636520455286, Int.negSucc 6414061330087, Int.ofNat 17713000311893, Int.negSucc 23938920801455, Int.ofNat 22586743885207,
    Int.negSucc 15778218231333, Int.ofNat 8057704017371, Int.negSucc 2760320601481, Int.ofNat 432249952967, Int.ofNat 111460803917, Int.negSucc 83547598679, Int.ofNat 21343514667, Int.negSucc 4500654116,
    Int.ofNat 5649725001, Int.negSucc 12614067017, Int.ofNat 20378397784, Int.negSucc 19435117719, Int.ofNat 4204646943, Int.ofNat 17402975631, Int.negSucc 28453420703, Int.ofNat 17840101316,
    Int.ofNat 6912232997, Int.negSucc 24362258055, Int.ofNat 18591006544, Int.ofNat 3659438104, Int.negSucc 18021626265, Int.ofNat 10757478167, Int.ofNat 5548023509, Int.negSucc 10639182333,
    Int.ofNat 2136513103, Int.ofNat 5496904434, Int.negSucc 3354197874, Int.negSucc 1893175798, Int.ofNat 2184323504, Int.ofNat 443578172, Int.negSucc 1080709608, Int.negSucc 38934435,
    Int.ofNat 498848830, Int.negSucc 32301093, Int.negSucc 242776355, Int.ofNat 20260517, Int.ofNat 119440590, Int.negSucc 74021, Int.negSucc 43670819, Int.negSucc 1626434,
    Int.ofNat 1583671, Int.negSucc 9893942, Int.ofNat 5982624, Int.ofNat 11780212, Int.negSucc 164279, Int.negSucc 3475703, Int.negSucc 810260, Int.negSucc 637043,
    Int.negSucc 229912, Int.ofNat 247905, Int.ofNat 70844, Int.ofNat 21543, Int.ofNat 23462, Int.negSucc 2026, Int.ofNat 1135, Int.ofNat 578,
    Int.negSucc 446, Int.ofNat 204, Int.negSucc 44, Int.negSucc 9, Int.ofNat 15, Int.negSucc 9, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 951931113295, Int.negSucc 3006947060891, Int.ofNat 6269290336992, Int.negSucc 10610386391091, Int.ofNat 13124090987204, Int.negSucc 11009019651385, Int.ofNat 4586199146751, Int.ofNat 2510093173938,
    Int.negSucc 6520822325822, Int.ofNat 6526647765806, Int.negSucc 4294828864309, Int.ofNat 2016607307111, Int.negSucc 685607763856, Int.ofNat 172726716227, Int.negSucc 37215374403, Int.ofNat 10262119703,
    Int.negSucc 5724407261, Int.ofNat 4213087822, Int.ofNat 1912148370, Int.negSucc 11493257092, Int.ofNat 16570241550, Int.negSucc 11738452697, Int.negSucc 1786140477, Int.ofNat 14966957621,
    Int.negSucc 17778320182, Int.ofNat 6525965134, Int.ofNat 10273386425, Int.negSucc 16180284183, Int.ofNat 5938412824, Int.ofNat 8040001823, Int.negSucc 10605375278, Int.ofNat 1300969764,
    Int.ofNat 6298488129, Int.negSucc 4056779423, Int.negSucc 1668999709, Int.ofNat 2912345230, Int.negSucc 331953742, Int.negSucc 1392597096, Int.ofNat 632665320, Int.ofNat 567710094,
    Int.negSucc 424280204, Int.negSucc 237991578, Int.ofNat 207693696, Int.ofNat 99315250, Int.negSucc 84083354, Int.negSucc 22699624, Int.ofNat 38772293, Int.negSucc 12087150,
    Int.negSucc 29304763, Int.ofNat 10578787, Int.ofNat 17706615, Int.negSucc 763406, Int.negSucc 3185106, Int.negSucc 434560, Int.negSucc 1409505, Int.negSucc 501598,
    Int.ofNat 369788, Int.ofNat 79970, Int.ofNat 28334, Int.ofNat 40672, Int.negSucc 1684, Int.ofNat 522, Int.ofNat 1342, Int.negSucc 533,
    Int.ofNat 99, Int.ofNat 39, Int.negSucc 40, Int.ofNat 18, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1300227241402, Int.ofNat 2100466232371, Int.negSucc 193075755482, Int.negSucc 3453735107661, Int.ofNat 7731862024196, Int.negSucc 10353325631887, Int.ofNat 9755654837875, Int.negSucc 6513848320891,
    Int.ofNat 2725669548735, Int.negSucc 188010114305, Int.negSucc 703724524006, Int.ofNat 609687827299, Int.negSucc 290433044936, Int.ofNat 91845765042, Int.negSucc 22409884238, Int.ofNat 7228722008,
    Int.negSucc 5544959537, Int.ofNat 6576336843, Int.negSucc 7206092391, Int.ofNat 3614862488, Int.ofNat 2998175274, Int.negSucc 9611000566, Int.ofNat 11499590539, Int.negSucc 6015701039,
    Int.negSucc 3936826799, Int.ofNat 12103186645, Int.negSucc 10263084941, Int.negSucc 649513725, Int.ofNat 9641518426, Int.negSucc 8460845487, Int.negSucc 869958561, Int.ofNat 7147538020,
    Int.negSucc 3967008036, Int.negSucc 2091628906, Int.ofNat 3595646690, Int.negSucc 921009619, Int.negSucc 1763761161, Int.ofNat 1464076629, Int.ofNat 581224112, Int.negSucc 1009648593,
    Int.negSucc 133073025, Int.ofNat 510638236, Int.ofNat 3230526, Int.negSucc 218476884, Int.ofNat 37973829, Int.ofNat 95740958, Int.negSucc 41438643, Int.negSucc 50970838,
    Int.ofNat 20061096, Int.ofNat 21709437, Int.negSucc 2820799, Int.negSucc 1361605, Int.ofNat 410556, Int.negSucc 2605942, Int.negSucc 853038, Int.ofNat 507208,
    Int.ofNat 75120, Int.ofNat 39683, Int.ofNat 62531, Int.ofNat 1637, Int.negSucc 1162, Int.ofNat 2187, Int.negSucc 143, Int.negSucc 367,
    Int.ofNat 269, Int.negSucc 94, Int.ofNat 9, Int.ofNat 11, Int.negSucc 9, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 93961942171, Int.ofNat 393263897565, Int.negSucc 818795603408, Int.ofNat 928676163807, Int.negSucc 132864241079, Int.negSucc 1604198592686, Int.ofNat 3481171108915, Int.negSucc 4421218074828,
    Int.ofNat 3994333223254, Int.negSucc 2692839573023, Int.ofNat 1361547317232, Int.negSucc 506812955162, Int.ofNat 134914703592, Int.negSucc 26744103504, Int.ofNat 5052717737, Int.negSucc 1132664050,
    Int.negSucc 397773768, Int.ofNat 1287671243, Int.negSucc 3807996665, Int.ofNat 6230185063, Int.negSucc 5750917894, Int.ofNat 2367751297, Int.ofNat 3334517135, Int.negSucc 7422144166,
    Int.ofNat 7647710678, Int.negSucc 2508053976, Int.negSucc 5523127706, Int.ofNat 8536936547, Int.negSucc 4155087292, Int.negSucc 3500474263, Int.ofNat 7066868553, Int.negSucc 2670848092,
    Int.negSucc 3183639541, Int.ofNat 3917162094, Int.negSucc 809177631, Int.negSucc 2244399810, Int.ofNat 2100356363, Int.ofNat 659312798, Int.negSucc 1660859680, Int.ofNat 23498890,
    Int.ofNat 898531064, Int.negSucc 169628812, Int.negSucc 392621400, Int.ofNat 149021053, Int.ofNat 160801869, Int.negSucc 93152436, Int.negSucc 68914262, Int.ofNat 37024501,
    Int.ofNat 20921677, Int.negSucc 6951851, Int.ofNat 2864710, Int.ofNat 1684045, Int.negSucc 4345047, Int.negSucc 1169612, Int.ofNat 628561, Int.ofNat 16089,
    Int.ofNat 82111, Int.ofNat 85093, Int.ofNat 2402, Int.ofNat 2270, Int.ofNat 677, Int.ofNat 604, Int.negSucc 345, Int.ofNat 26,
    Int.ofNat 81, Int.negSucc 58, Int.ofNat 19, Int.negSucc 1, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 347918116877, Int.negSucc 398904436023, Int.negSucc 553277052434, Int.ofNat 2004972990455, Int.negSucc 3200873708253, Int.ofNat 3223047810159, Int.negSucc 1907492968174, Int.ofNat 85454733805,
    Int.ofNat 1174253497504, Int.negSucc 1444012050365, Int.ofNat 1045638499371, Int.negSucc 526943715525, Int.ofNat 191008420918, Int.negSucc 51491165123, Int.ofNat 11897646307, Int.negSucc 3713339732,
    Int.ofNat 2520750261, Int.negSucc 2352891400, Int.ofNat 1739293922, Int.ofNat 982351551, Int.negSucc 3334241047, Int.ofNat 4776164937, Int.negSucc 4124116148, Int.ofNat 1000888468,
    Int.ofNat 2841608849, Int.negSucc 6052383336, Int.ofNat 4675993453, Int.ofNat 602817474, Int.negSucc 4931912621, Int.ofNat 5220520853, Int.negSucc 437530502, Int.negSucc 4188210406,
    Int.ofNat 3464424545, Int.ofNat 125866897, Int.negSucc 2695410443, Int.ofNat 2176116097, Int.ofNat 913487587, Int.negSucc 2168728720, Int.ofNat 118477595, Int.ofNat 1304294320,
    Int.negSucc 375105610, Int.negSucc 589165475, Int.ofNat 304757471, Int.ofNat 225900874, Int.negSucc 170387948, Int.negSucc 77852935, Int.ofNat 63638111, Int.ofNat 12823721,
    Int.negSucc 13689617, Int.ofNat 10223310, Int.ofNat 3311882, Int.negSucc 6726744, Int.negSucc 1348092, Int.ofNat 732792, Int.negSucc 134035, Int.ofNat 157427,
    Int.ofNat 117870, Int.negSucc 2793, Int.ofNat 9383, Int.negSucc 656, Int.ofNat 586, Int.ofNat 120, Int.negSucc 290, Int.ofNat 191,
    Int.negSucc 61, Int.ofNat 0, Int.ofNat 11, Int.negSucc 8, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 60195644275, Int.ofNat 184331819776, Int.negSucc 491631922551, Int.ofNat 1189331170316, Int.negSucc 2125585921322, Int.ofNat 2819275728004, Int.negSucc 2835719825487, Int.ofNat 2165261529139,
    Int.negSucc 1214833967709, Int.ofNat 443527654863, Int.negSucc 46865905209, Int.negSucc 58202177064, Int.ofNat 43010977963, Int.negSucc 15550345061, Int.ofNat 4016309393, Int.negSucc 1183088908,
    Int.ofNat 1338952189, Int.negSucc 1664235823, Int.ofNat 2479606299, Int.negSucc 2506910941, Int.ofNat 1187651795, Int.ofNat 451894281, Int.negSucc 2677828451, Int.ofNat 3501539954,
    Int.negSucc 2855176479, Int.ofNat 310707394, Int.ofNat 3266053766, Int.negSucc 4110428416, Int.ofNat 2075907771, Int.ofNat 1669220250, Int.negSucc 4150696946, Int.ofNat 2125026923,
    Int.ofNat 1424187632, Int.negSucc 2794229873, Int.ofNat 1550289459, Int.ofNat 1315073493, Int.negSucc 2317930546, Int.ofNat 38316401, Int.ofNat 1632261790, Int.negSucc 529495938,
    Int.negSucc 786584752, Int.ofNat 475467766, Int.ofNat 288013918, Int.negSucc 268363720, Int.negSucc 76288109, Int.ofNat 100335288, Int.negSucc 3646268, Int.negSucc 23192960,
    Int.ofNat 21096999, Int.ofNat 5075971, Int.negSucc 9805462, Int.negSucc 1227062, Int.ofNat 805376, Int.negSucc 426246, Int.ofNat 280755, Int.ofNat 168091,
    Int.negSucc 22050, Int.ofNat 22427, Int.negSucc 76, Int.negSucc 1996, Int.ofNat 1711, Int.negSucc 607, Int.negSucc 17, Int.ofNat 166,
    Int.negSucc 110, Int.ofNat 39, Int.negSucc 5, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 270017688872, Int.ofNat 431291428136, Int.negSucc 140733557666, Int.negSucc 168501003374, Int.ofNat 211106896519, Int.ofNat 184992985833, Int.negSucc 839478606621, Int.ofNat 1329775564009,
    Int.negSucc 1366482822136, Int.ofNat 1017180622518, Int.negSucc 564434778739, Int.ofNat 233659832480, Int.negSucc 71191811318, Int.ofNat 16641883862, Int.negSucc 3551729555, Int.ofNat 1026501159,
    Int.negSucc 634573148, Int.ofNat 321727574, Int.ofNat 169271551, Int.negSucc 1527987862, Int.ofNat 1977744417, Int.negSucc 1924177896, Int.ofNat 1064854692, Int.ofNat 565379366,
    Int.negSucc 1873842472, Int.ofNat 2868913808, Int.negSucc 1725874579, Int.negSucc 761382821, Int.ofNat 2513315721, Int.negSucc 2778837864, Int.ofNat 373406553, Int.ofNat 2302101146,
    Int.negSucc 2281989896, Int.ofNat 447894714, Int.ofNat 1660284194, Int.negSucc 1994423398, Int.negSucc 242174041, Int.ofNat 1778183181, Int.negSucc 546760150, Int.negSucc 956364292,
    Int.ofNat 611773723, Int.ofNat 349218371, Int.negSucc 372367414, Int.negSucc 68450193, Int.ofNat 145013910, Int.negSucc 26909898, Int.negSucc 35364982, Int.ofNat 35181525,
    Int.ofNat 6850079, Int.negSucc 13572045, Int.negSucc 722645, Int.ofNat 867201, Int.negSucc 880339, Int.ofNat 436141, Int.ofNat 244489, Int.negSucc 49654,
    Int.ofNat 33477, Int.ofNat 4840, Int.negSucc 5138, Int.ofNat 2027, Int.ofNat 99, Int.negSucc 494, Int.ofNat 267, Int.negSucc 52,
    Int.negSucc 22, Int.ofNat 23, Int.negSucc 10, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 52520598945, Int.ofNat 12401272494, Int.ofNat 302774925504, Int.negSucc 819340961696, Int.ofNat 1295313718483, Int.negSucc 1389988554261, Int.ofNat 992363233192, Int.negSucc 347454012662,
    Int.negSucc 168548743603, Int.ofNat 362746681653, Int.negSucc 303151868654, Int.ofNat 164745309722, Int.negSucc 63015000219, Int.ofNat 17369155584, Int.negSucc 4032875085, Int.ofNat 1031935450,
    Int.negSucc 893111055, Int.ofNat 959580971, Int.negSucc 1081279335, Int.ofNat 595667379, Int.ofNat 302242050, Int.negSucc 852940532, Int.ofNat 1568702730, Int.negSucc 1433378581,
    Int.ofNat 798572351, Int.ofNat 437416121, Int.negSucc 1866071612, Int.ofNat 1819388981, Int.negSucc 798677515, Int.negSucc 950271926, Int.ofNat 2229820880, Int.negSucc 1241280432,
    Int.negSucc 631613402, Int.ofNat 1691707854, Int.negSucc 1270873892, Int.negSucc 615826946, Int.ofNat 1668136024, Int.negSucc 389995723, Int.negSucc 1061567150, Int.ofNat 662138251,
    Int.ofNat 411563243, Int.negSucc 459331957, Int.negSucc 63279734, Int.ofNat 192264727, Int.negSucc 52359052, Int.negSucc 49593956, Int.ofNat 51215272, Int.ofNat 8584375,
    Int.negSucc 17864768, Int.ofNat 182479, Int.ofNat 923194, Int.negSucc 1493388, Int.ofNat 618978, Int.ofNat 343565, Int.negSucc 82915, Int.ofNat 42515,
    Int.ofNat 12754, Int.negSucc 7920, Int.ofNat 1087, Int.ofNat 1441, Int.negSucc 978, Int.ofNat 192, Int.ofNat 122, Int.negSucc 120,
    Int.ofNat 50, Int.negSucc 8, Int.negSucc 3, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc2_p5 : List (List Int) := [
  [
    Int.ofNat 184829903758, Int.negSucc 360430559240, Int.ofNat 372559118998, Int.negSucc 483987156293, Int.ofNat 715803745496, Int.negSucc 972083016889, Int.ofNat 1090789364294, Int.negSucc 978158606314,
    Int.ofNat 688820483952, Int.negSucc 372179121394, Int.ofNat 147011528112, Int.negSucc 38240036783, Int.ofNat 4340903020, Int.ofNat 572509590, Int.negSucc 312478270, Int.ofNat 95566952,
    Int.negSucc 72261981, Int.ofNat 303082647, Int.negSucc 527586258, Int.ofNat 999448762, Int.negSucc 828919823, Int.ofNat 552224512, Int.ofNat 565633, Int.negSucc 727918038,
    Int.ofNat 1068524115, Int.negSucc 1228051110, Int.ofNat 441669760, Int.ofNat 651538301, Int.negSucc 1283744201, Int.ofNat 1322870480, Int.negSucc 114144705, Int.negSucc 1205620201,
    Int.ofNat 1299472530, Int.negSucc 402469105, Int.negSucc 894236257, Int.ofNat 1302261807, Int.negSucc 102408172, Int.negSucc 1063628495, Int.ofNat 597143880, Int.ofNat 469582130,
    Int.negSucc 504531285, Int.negSucc 69917744, Int.ofNat 233940654, Int.negSucc 73456292, Int.negSucc 64701604, Int.ofNat 67078319, Int.ofNat 10384911, Int.negSucc 22379259,
    Int.ofNat 1362483, Int.ofNat 995363, Int.negSucc 2211617, Int.ofNat 803582, Int.ofNat 453092, Int.negSucc 106782, Int.ofNat 46169, Int.ofNat 18465,
    Int.negSucc 5549, Int.negSucc 2028, Int.ofNat 2126, Int.negSucc 205, Int.negSucc 526, Int.ofNat 353, Int.negSucc 67, Int.negSucc 47,
    Int.ofNat 47, Int.negSucc 20, Int.ofNat 4, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 134531546254, Int.negSucc 210412160547, Int.ofNat 35882746493, Int.ofNat 197154876852, Int.negSucc 335768807903, Int.ofNat 238238450641, Int.ofNat 64719718775, Int.negSucc 374808815836,
    Int.ofNat 505193885406, Int.negSucc 431470312004, Int.ofNat 263808194801, Int.negSucc 118737136187, Int.ofNat 39396338158, Int.negSucc 9755364046, Int.ofNat 2127206060, Int.negSucc 471340233,
    Int.ofNat 390207523, Int.negSucc 368644462, Int.ofNat 301351395, Int.ofNat 105273850, Int.negSucc 512093155, Int.ofNat 604402885, Int.negSucc 744651976, Int.ofNat 465219800,
    Int.negSucc 67860031, Int.negSucc 503747724, Int.ofNat 972383859, Int.negSucc 749218364, Int.ofNat 220461544, Int.ofNat 587126563, Int.negSucc 1110298325, Int.ofNat 630086082,
    Int.ofNat 293265462, Int.negSucc 925129694, Int.ofNat 773724046, Int.ofNat 206410042, Int.negSucc 940212156, Int.ofNat 427576018, Int.ofNat 507801005, Int.negSucc 491203330,
    Int.negSucc 92552796, Int.ofNat 261017682, Int.negSucc 83754100, Int.negSucc 78875564, Int.ofNat 80120289, Int.ofNat 12368916, Int.negSucc 26624149, Int.ofNat 2610870,
    Int.ofNat 1056171, Int.negSucc 2948770, Int.ofNat 990565, Int.ofNat 545071, Int.negSucc 118182, Int.ofNat 54307, Int.ofNat 16379, Int.ofNat 22,
    Int.negSucc 3741, Int.ofNat 844, Int.ofNat 1203, Int.negSucc 957, Int.ofNat 196, Int.ofNat 148, Int.negSucc 143, Int.ofNat 56,
    Int.negSucc 6, Int.negSucc 6, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 72984057817, Int.ofNat 170175041268, Int.negSucc 265927958292, Int.ofNat 450349606760, Int.negSucc 655753001516, Int.ofNat 750120213840, Int.negSucc 652256090154, Int.ofNat 411233897262,
    Int.negSucc 159773416201, Int.ofNat 1995778648, Int.ofNat 48540776591, Int.negSucc 38999834724, Int.ofNat 18035513914, Int.negSucc 5510232752, Int.ofNat 1305102072, Int.negSucc 324357205,
    Int.ofNat 203429347, Int.negSucc 331107405, Int.ofNat 406587947, Int.negSucc 473372228, Int.ofNat 225583042, Int.negSucc 43184804, Int.negSucc 243397668, Int.ofNat 502902620,
    Int.negSucc 547287618, Int.ofNat 458763667, Int.negSucc 5012783, Int.negSucc 433242210, Int.ofNat 659229363, Int.negSucc 575751724, Int.negSucc 7099447, Int.ofNat 603249481,
    Int.negSucc 690894062, Int.ofNat 241405377, Int.ofNat 416347933, Int.negSucc 704545898, Int.ofNat 203240830, Int.ofNat 506288680, Int.negSucc 418160342, Int.negSucc 127155666,
    Int.ofNat 266307187, Int.negSucc 79406255, Int.negSucc 89912361, Int.ofNat 87944376, Int.ofNat 14551108, Int.negSucc 30094174, Int.ofNat 3707937, Int.ofNat 1079613,
    Int.negSucc 3615404, Int.ofNat 1181765, Int.ofNat 593722, Int.negSucc 114370, Int.ofNat 74620, Int.ofNat 1262, Int.ofNat 8210, Int.negSucc 1626,
    Int.negSucc 3659, Int.ofNat 3147, Int.negSucc 584, Int.negSucc 667, Int.ofNat 590, Int.negSucc 187, Int.negSucc 32, Int.ofNat 66,
    Int.negSucc 36, Int.ofNat 10, Int.negSucc 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 139291178443, Int.ofNat 252193094136, Int.negSucc 185453161215, Int.ofNat 124155200681, Int.negSucc 134261687388, Int.ofNat 242081306425, Int.negSucc 386823512351, Int.ofNat 463679349488,
    Int.negSucc 417989254353, Int.ofNat 286883732599, Int.negSucc 149686716710, Int.ofNat 58559957505, Int.negSucc 16838209625, Int.ofNat 3613839490, Int.negSucc 701725857, Int.ofNat 113366342,
    Int.negSucc 111533785, Int.ofNat 75348699, Int.ofNat 261717, Int.negSucc 244163225, Int.ofNat 360320110, Int.negSucc 334236866, Int.ofNat 294337121, Int.negSucc 95175511,
    Int.negSucc 112692454, Int.ofNat 368514443, Int.negSucc 462547606, Int.ofNat 304974336, Int.negSucc 18138790, Int.negSucc 348298200, Int.ofNat 524175639, Int.negSucc 317754713,
    Int.negSucc 140412572, Int.ofNat 460113973, Int.negSucc 409637677, Int.negSucc 7692048, Int.ofNat 451596350, Int.negSucc 301781156, Int.negSucc 162470435, Int.ofNat 247177904,
    Int.negSucc 60628833, Int.negSucc 95820024, Int.ofNat 89019323, Int.ofNat 16825831, Int.negSucc 32367106, Int.ofNat 4479604, Int.ofNat 1032160, Int.negSucc 4149662,
    Int.ofNat 1407430, Int.ofNat 579316, Int.negSucc 114967, Int.ofNat 123105, Int.negSucc 24263, Int.ofNat 9512, Int.ofNat 7859, Int.negSucc 8961,
    Int.ofNat 2624, Int.ofNat 1455, Int.negSucc 1609, Int.ofNat 495, Int.ofNat 148, Int.negSucc 211, Int.ofNat 89, Int.negSucc 6,
    Int.negSucc 14, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 4441377161, Int.negSucc 18325770854, Int.ofNat 109761033795, Int.negSucc 256566912885, Int.ofNat 384849291162, Int.negSucc 395962625392, Int.ofNat 263727954412, Int.negSucc 67739622055,
    Int.negSucc 79662351494, Int.ofNat 126276578383, Int.negSucc 98778307641, Int.ofNat 51910930890, Int.negSucc 19443272285, Int.ofNat 5268980310, Int.negSucc 1168414961, Int.ofNat 252106878,
    Int.negSucc 159282320, Int.ofNat 214295464, Int.negSucc 242310543, Int.ofNat 171475666, Int.negSucc 2891755, Int.negSucc 84490205, Int.ofNat 218266119, Int.negSucc 280049792,
    Int.ofNat 271667727, Int.negSucc 141897927, Int.negSucc 79217286, Int.ofNat 251548028, Int.negSucc 342607273, Int.ofNat 238050452, Int.ofNat 14156096, Int.negSucc 294454907,
    Int.ofNat 352416244, Int.negSucc 131492043, Int.negSucc 148084442, Int.ofNat 346865133, Int.negSucc 170429570, Int.negSucc 184880983, Int.ofNat 206570549, Int.negSucc 31654651,
    Int.negSucc 95293887, Int.ofNat 83079791, Int.ofNat 18967569, Int.negSucc 33253218, Int.ofNat 4838050, Int.ofNat 955459, Int.negSucc 4552661, Int.ofNat 1676847,
    Int.ofNat 520194, Int.negSucc 143243, Int.ofNat 200478, Int.negSucc 51212, Int.negSucc 925, Int.ofNat 23534, Int.negSucc 12810, Int.negSucc 948,
    Int.ofNat 4636, Int.negSucc 2158, Int.negSucc 205, Int.ofNat 735, Int.negSucc 374, Int.ofNat 35, Int.ofNat 70, Int.negSucc 53,
    Int.ofNat 20, Int.negSucc 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 109006647073, Int.negSucc 209340918120, Int.ofNat 195367108618, Int.negSucc 204226768655, Int.ofNat 254503153264, Int.negSucc 328623238606, Int.ofNat 375576881771, Int.negSucc 352665646820,
    Int.ofNat 263783185475, Int.negSucc 153935152229, Int.ofNat 68035906024, Int.negSucc 21724320821, Int.ofNat 4582851466, Int.negSucc 576012512, Int.ofNat 32156352, Int.ofNat 24268283,
    Int.ofNat 1624294, Int.ofNat 19690086, Int.negSucc 73778930, Int.ofNat 201038841, Int.negSucc 198643226, Int.ofNat 172741224, Int.negSucc 94918411, Int.negSucc 3806172,
    Int.ofNat 116292725, Int.negSucc 225342923, Int.ofNat 210502620, Int.negSucc 140816829, Int.negSucc 29708424, Int.ofNat 181407566, Int.negSucc 247824335, Int.ofNat 172517256,
    Int.ofNat 62586806, Int.negSucc 194887879, Int.ofNat 213499544, Int.negSucc 54139908, Int.negSucc 184175248, Int.ofNat 152273187, Int.ofNat 607265, Int.negSucc 88118142,
    Int.ofNat 71085170, Int.ofNat 20764275, Int.negSucc 32756893, Int.ofNat 4703861, Int.ofNat 954202, Int.negSucc 4842418, Int.ofNat 1970522, Int.ofNat 456428,
    Int.negSucc 225740, Int.ofNat 300123, Int.negSucc 61845, Int.negSucc 30803, Int.ofNat 40926, Int.negSucc 8972, Int.negSucc 9099, Int.ofNat 7054,
    Int.negSucc 453, Int.negSucc 1942, Int.ofNat 1138, Int.negSucc 56, Int.negSucc 283, Int.ofNat 181, Int.negSucc 40, Int.negSucc 17,
    Int.ofNat 19, Int.negSucc 9, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 37955676425, Int.negSucc 54368034492, Int.negSucc 13483878490, Int.ofNat 112839983435, Int.negSucc 186459415705, Int.ofNat 170976141191, Int.negSucc 64152668170, Int.negSucc 65086978313,
    Int.ofNat 139567093147, Int.negSucc 137152729227, Int.ofNat 90634454534, Int.negSucc 43197836387, Int.ofNat 15055494459, Int.negSucc 3871101527, Int.ofNat 817861091, Int.negSucc 150485791,
    Int.ofNat 97327016, Int.negSucc 116058919, Int.ofNat 138979685, Int.negSucc 41464300, Int.negSucc 41182743, Int.ofNat 87505246, Int.negSucc 140979862, Int.ofNat 145457501,
    Int.negSucc 142726802, Int.ofNat 32311041, Int.ofNat 52891338, Int.negSucc 140066906, Int.ofNat 175602207, Int.negSucc 104859987, Int.ofNat 12114108, Int.ofNat 143398387,
    Int.negSucc 162936767, Int.ofNat 83570478, Int.ofNat 25333984, Int.negSucc 158095510, Int.ofNat 94713174, Int.ofNat 28810402, Int.negSucc 75111783, Int.ofNat 54866644,
    Int.ofNat 21945164, Int.negSucc 30950955, Int.ofNat 4020120, Int.ofNat 1158736, Int.negSucc 5034210, Int.ofNat 2211197, Int.ofNat 453945, Int.negSucc 364270,
    Int.ofNat 389686, Int.negSucc 40161, Int.negSucc 73958, Int.ofNat 50640, Int.ofNat 4005, Int.negSucc 18570, Int.ofNat 6599, Int.ofNat 3211,
    Int.negSucc 3698, Int.ofNat 883, Int.ofNat 643, Int.negSucc 623, Int.ofNat 194, Int.ofNat 39, Int.negSucc 71, Int.ofNat 36,
    Int.negSucc 8, Int.negSucc 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 78929358678, Int.ofNat 155878556897, Int.negSucc 158990229498, Int.ofNat 183693502398, Int.negSucc 231252842456, Int.ofNat 276536843261, Int.negSucc 283853663477, Int.ofNat 238043340988,
    Int.negSucc 158174519748, Int.ofNat 80421716667, Int.negSucc 29251600914, Int.ofNat 6393355723, Int.negSucc 115976351, Int.negSucc 393454167, Int.ofNat 164785238, Int.negSucc 47722406,
    Int.ofNat 28382318, Int.negSucc 26641941, Int.ofNat 70688091, Int.negSucc 129642229, Int.ofNat 103590794, Int.negSucc 93664917, Int.ofNat 24044739, Int.ofNat 7032607,
    Int.negSucc 83880383, Int.ofNat 119810176, Int.negSucc 102427655, Int.ofNat 79135711, Int.ofNat 24940580, Int.negSucc 72938764, Int.ofNat 126840342, Int.negSucc 91896412,
    Int.negSucc 13155700, Int.ofNat 61048931, Int.negSucc 113183997, Int.ofNat 43978653, Int.ofNat 47141339, Int.negSucc 57990251, Int.ofNat 36874236, Int.ofNat 22163781,
    Int.negSucc 27913568, Int.ofNat 2749070, Int.ofNat 1623981, Int.negSucc 5060964, Int.ofNat 2290450, Int.ofNat 545464, Int.negSucc 529715, Int.ofNat 435885,
    Int.ofNat 22173, Int.negSucc 121631, Int.ofNat 43119, Int.ofNat 28088, Int.negSucc 25952, Int.ofNat 133, Int.ofNat 9222, Int.negSucc 4265,
    Int.negSucc 1016, Int.ofNat 1902, Int.negSucc 722, Int.negSucc 147, Int.ofNat 285, Int.negSucc 133, Int.ofNat 11, Int.ofNat 23,
    Int.negSucc 17, Int.ofNat 6, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p6 : List (List Int) := [
  [
    Int.negSucc 42727169574, Int.ofNat 69796344613, Int.negSucc 21743466825, Int.negSucc 45837977195, Int.ofNat 92046233232, Int.negSucc 75335603680, Int.negSucc 658366827, Int.ofNat 84717037663,
    Int.negSucc 124780196192, Int.ofNat 110654657820, Int.negSucc 69353550954, Int.ofNat 31900425004, Int.negSucc 10789741367, Int.ofNat 2713074690, Int.negSucc 547507734, Int.ofNat 88850186,
    Int.negSucc 52761319, Int.ofNat 62465720, Int.negSucc 86173067, Int.ofNat 1214974, Int.ofNat 26669894, Int.negSucc 64514738, Int.ofNat 73496807, Int.negSucc 80747018,
    Int.ofNat 79936239, Int.negSucc 7128313, Int.negSucc 14206252, Int.ofNat 78191183, Int.negSucc 79524311, Int.ofNat 61424593, Int.negSucc 23483869, Int.negSucc 62006217,
    Int.ofNat 60349043, Int.negSucc 61838013, Int.ofNat 7415875, Int.ofNat 53010068, Int.negSucc 39264660, Int.ofNat 19720924, Int.ofNat 21031318, Int.negSucc 23735219,
    Int.ofNat 1021941, Int.ofNat 2228766, Int.negSucc 4820609, Int.ofNat 2130810, Int.ofNat 719219, Int.negSucc 661207, Int.ofNat 402998, Int.ofNat 115051,
    Int.negSucc 150792, Int.ofNat 11265, Int.ofNat 56269, Int.negSucc 24898, Int.negSucc 12138, Int.ofNat 14680, Int.negSucc 2296, Int.negSucc 4008,
    Int.ofNat 2817, Int.negSucc 243, Int.negSucc 706, Int.ofNat 475, Int.negSucc 94, Int.negSucc 61, Int.ofNat 60, Int.negSucc 24,
    Int.ofNat 3, Int.ofNat 2, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 60885293335, Int.negSucc 120641764857, Int.ofNat 123597130848, Int.negSucc 141556565838, Int.ofNat 174088290498, Int.negSucc 202457091875, Int.ofNat 202384597064, Int.negSucc 165453412940,
    Int.ofNat 107030761512, Int.negSucc 52608549422, Int.ofNat 18102293372, Int.negSucc 3383680472, Int.negSucc 287099693, Int.ofNat 368217328, Int.negSucc 145312072, Int.ofNat 33188129,
    Int.negSucc 29384458, Int.ofNat 7629409, Int.negSucc 50935920, Int.ofNat 71026429, Int.negSucc 60977164, Int.ofNat 52832957, Int.negSucc 8594981, Int.ofNat 7638888,
    Int.ofNat 52029848, Int.negSucc 50889398, Int.ofNat 60817455, Int.negSucc 43732075, Int.negSucc 3588612, Int.ofNat 17347384, Int.negSucc 66255833, Int.ofNat 39501025,
    Int.negSucc 17375706, Int.negSucc 12454801, Int.ofNat 47612201, Int.negSucc 21721498, Int.ofNat 5760483, Int.ofNat 18333190, Int.negSucc 18753404, Int.negSucc 823548,
    Int.ofNat 2744051, Int.negSucc 4231834, Int.ofNat 1742139, Int.ofNat 887219, Int.negSucc 693797, Int.ofNat 295214, Int.ofNat 206803, Int.negSucc 144238,
    Int.negSucc 43448, Int.ofNat 80997, Int.negSucc 10557, Int.negSucc 30603, Int.ofNat 17614, Int.ofNat 3845, Int.negSucc 8311, Int.ofNat 2772,
    Int.ofNat 1337, Int.negSucc 1590, Int.ofNat 472, Int.ofNat 187, Int.negSucc 240, Int.ofNat 97, Int.negSucc 1, Int.negSucc 21,
    Int.ofNat 14, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 32328854256, Int.negSucc 53567366378, Int.ofNat 19271731814, Int.ofNat 29580483024, Int.negSucc 64089171140, Int.ofNat 54231533362, Int.negSucc 1743062739, Int.negSucc 57567395777,
    Int.ofNat 86567653030, Int.negSucc 77448997675, Int.ofNat 48818994821, Int.negSucc 22580555707, Int.ofNat 7665386222, Int.negSucc 1942697540, Int.ofNat 377845288, Int.negSucc 61969849,
    Int.ofNat 23094420, Int.negSucc 39198163, Int.ofNat 55653668, Int.ofNat 916347, Int.negSucc 6371647, Int.ofNat 41010219, Int.negSucc 27159116, Int.ofNat 51996857,
    Int.negSucc 40749156, Int.ofNat 12587581, Int.negSucc 4144676, Int.negSucc 37025615, Int.ofNat 26850910, Int.negSucc 43988000, Int.ofNat 15447765, Int.ofNat 11778336,
    Int.negSucc 17794914, Int.ofNat 34977479, Int.negSucc 7899666, Int.negSucc 3591190, Int.ofNat 14356936, Int.negSucc 13542568, Int.negSucc 2348338, Int.ofNat 2939255,
    Int.negSucc 3350793, Int.ofNat 1250007, Int.ofNat 956824, Int.negSucc 608124, Int.ofNat 149506, Int.ofNat 256138, Int.negSucc 90614, Int.negSucc 106119,
    Int.ofNat 86121, Int.ofNat 19746, Int.negSucc 49230, Int.ofNat 13524, Int.ofNat 13953, Int.negSucc 11966, Int.ofNat 875, Int.ofNat 3674,
    Int.negSucc 2233, Int.ofNat 81, Int.ofNat 612, Int.negSucc 380, Int.ofNat 66, Int.ofNat 52, Int.negSucc 48, Int.ofNat 19,
    Int.negSucc 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 52165176106, Int.ofNat 101652463548, Int.negSucc 97799306523, Int.ofNat 101376296937, Int.negSucc 116560745409, Int.ofNat 135279747290, Int.negSucc 141150611874, Int.ofNat 123297290031,
    Int.negSucc 86828777786, Int.ofNat 47817856942, Int.negSucc 19797974885, Int.ofNat 5733699771, Int.negSucc 974125960, Int.ofNat 36218495, Int.ofNat 45439986, Int.negSucc 15848654,
    Int.ofNat 21145692, Int.ofNat 9192580, Int.ofNat 29748080, Int.negSucc 30164371, Int.ofNat 43663031, Int.negSucc 24649863, Int.ofNat 13302975, Int.negSucc 11303085,
    Int.negSucc 22202907, Int.ofNat 15232331, Int.negSucc 37908384, Int.ofNat 17750965, Int.negSucc 14608308, Int.negSucc 1274991, Int.ofNat 23629780, Int.negSucc 14143701,
    Int.ofNat 20372125, Int.ofNat 902506, Int.negSucc 8251858, Int.ofNat 9764347, Int.negSucc 8820627, Int.negSucc 3215331, Int.ofNat 2775818, Int.negSucc 2359476,
    Int.ofNat 796948, Int.ofNat 878121, Int.negSucc 442380, Int.ofNat 35463, Int.ofNat 236817, Int.negSucc 10724, Int.negSucc 150945, Int.ofNat 64626,
    Int.ofNat 60446, Int.negSucc 61493, Int.negSucc 620, Int.ofNat 27840, Int.negSucc 13279, Int.negSucc 4286, Int.ofNat 7071, Int.negSucc 2195,
    Int.negSucc 1160, Int.ofNat 1329, Int.negSucc 408, Int.negSucc 137, Int.ofNat 191, Int.negSucc 81, Int.ofNat 5, Int.ofNat 15,
    Int.negSucc 10, Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 12464189659, Int.ofNat 17957594672, Int.ofNat 4520076701, Int.negSucc 38569735204, Int.ofNat 65408006413, Int.negSucc 62971505612, Int.ofNat 28937858484, Int.ofNat 14620399379,
    Int.negSucc 41496620203, Int.ofNat 43075994726, Int.negSucc 29237129079, Int.ofNat 14223728338, Int.negSucc 5025287671, Int.ofNat 1321656130, Int.negSucc 255957719, Int.ofNat 48559496,
    Int.negSucc 5149706, Int.ofNat 29297654, Int.negSucc 31500691, Int.ofNat 11511169, Int.negSucc 2530840, Int.negSucc 15742577, Int.ofNat 4664113, Int.negSucc 29885692,
    Int.ofNat 16339826, Int.negSucc 18835523, Int.ofNat 4770148, Int.ofNat 5965468, Int.negSucc 6735360, Int.ofNat 22328389, Int.negSucc 7150582, Int.ofNat 7643857,
    Int.ofNat 4709546, Int.negSucc 9213018, Int.ofNat 5372354, Int.negSucc 5121967, Int.negSucc 3416793, Int.ofNat 2346855, Int.negSucc 1473031, Int.ofNat 480440,
    Int.ofNat 695004, Int.negSucc 278856, Int.negSucc 6343, Int.ofNat 161415, Int.ofNat 62243, Int.negSucc 155831, Int.ofNat 18037, Int.ofNat 96745,
    Int.negSucc 57079, Int.negSucc 24073, Int.ofNat 39789, Int.negSucc 8927, Int.negSucc 12263, Int.ofNat 9886, Int.negSucc 678, Int.negSucc 3111,
    Int.ofNat 1970, Int.negSucc 157, Int.negSucc 491, Int.ofNat 341, Int.negSucc 82, Int.negSucc 32, Int.ofNat 40, Int.negSucc 18,
    Int.ofNat 4, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 46363640440, Int.negSucc 88326090513, Int.ofNat 77320970133, Int.negSucc 66668730220, Int.ofNat 65616730694, Int.negSucc 76517612826, Int.ofNat 89611676514, Int.negSucc 90436059387,
    Int.ofNat 73739137909, Int.negSucc 47310519650, Int.ofNat 23459587102, Int.negSucc 8761707802, Int.ofNat 2400069409, Int.negSucc 471510677, Int.ofNat 60587499, Int.ofNat 4706071,
    Int.negSucc 11150951, Int.negSucc 11612792, Int.negSucc 10170053, Int.ofNat 12087958, Int.negSucc 30370579, Int.ofNat 10387982, Int.negSucc 16021898, Int.ofNat 8257488,
    Int.ofNat 367914, Int.negSucc 3618159, Int.ofNat 16656119, Int.negSucc 6066457, Int.ofNat 15310287, Int.negSucc 1605508, Int.negSucc 465429, Int.ofNat 5103839,
    Int.negSucc 8201484, Int.ofNat 1900701, Int.negSucc 2698148, Int.negSucc 3118693, Int.ofNat 1814007, Int.negSucc 838673, Int.ofNat 273786, Int.ofNat 492601,
    Int.negSucc 171968, Int.ofNat 24637, Int.ofNat 70196, Int.ofNat 90762, Int.negSucc 118485, Int.negSucc 32138, Int.ofNat 112991, Int.negSucc 35933,
    Int.negSucc 50205, Int.ofNat 45002, Int.ofNat 2267, Int.negSucc 21931, Int.ofNat 10401, Int.ofNat 3335, Int.negSucc 5739, Int.ofNat 1984,
    Int.ofNat 804, Int.negSucc 1092, Int.ofNat 404, Int.ofNat 63, Int.negSucc 145, Int.ofNat 74, Int.negSucc 13, Int.negSucc 8,
    Int.ofNat 7, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 8260778574, Int.ofNat 19395041823, Int.negSucc 29489192959, Int.ofNat 46403766161, Int.negSucc 61436816845, Int.ofNat 62163854423, Int.negSucc 44530859627, Int.ofNat 17880519135,
    Int.ofNat 3513846495, Int.negSucc 12234356823, Int.ofNat 10827122225, Int.negSucc 6021908135, Int.ofNat 2324830975, Int.negSucc 653703705, Int.ofNat 131402387, Int.negSucc 29279295,
    Int.negSucc 3190627, Int.negSucc 16638170, Int.ofNat 12444654, Int.negSucc 16121080, Int.ofNat 2837305, Int.negSucc 1191104, Int.ofNat 1649997, Int.ofNat 9391234,
    Int.negSucc 4417365, Int.ofNat 12843678, Int.negSucc 1376731, Int.ofNat 6260764, Int.ofNat 1596480, Int.negSucc 4004405, Int.ofNat 3484444, Int.negSucc 5322062,
    Int.negSucc 325865, Int.negSucc 846922, Int.negSucc 2434988, Int.ofNat 1380028, Int.negSucc 381935, Int.ofNat 139160, Int.ofNat 353191, Int.negSucc 132915,
    Int.ofNat 77888, Int.ofNat 7960, Int.ofNat 70572, Int.negSucc 57824, Int.negSucc 65755, Int.ofNat 100601, Int.negSucc 3931, Int.negSucc 67978,
    Int.ofNat 38746, Int.ofNat 17242, Int.negSucc 28771, Int.ofNat 7214, Int.ofNat 8686, Int.negSucc 7723, Int.ofNat 993, Int.ofNat 2224,
    Int.negSucc 1642, Int.ofNat 269, Int.ofNat 333, Int.negSucc 286, Int.ofNat 92, Int.ofNat 12, Int.negSucc 30, Int.ofNat 17,
    Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 29509698671, Int.ofNat 55284010674, Int.negSucc 44742081612, Int.ofNat 31529183161, Int.negSucc 24164166278, Int.ofNat 28653065219, Int.negSucc 40925400415, Int.ofNat 49394246932,
    Int.negSucc 46035324041, Int.ofNat 32853957824, Int.negSucc 17930147588, Int.ofNat 7398456467, Int.negSucc 2276788638, Int.ofNat 516106851, Int.negSucc 86627342, Int.ofNat 1264353,
    Int.ofNat 4001421, Int.ofNat 6313230, Int.negSucc 884989, Int.negSucc 6719599, Int.ofNat 14903375, Int.negSucc 6263488, Int.ofNat 9492567, Int.negSucc 6069066,
    Int.ofNat 5367441, Int.ofNat 326041, Int.negSucc 3516886, Int.ofNat 2540342, Int.negSucc 6429086, Int.ofNat 2685152, Int.negSucc 3063865, Int.negSucc 637205,
    Int.ofNat 978129, Int.negSucc 1193356, Int.ofNat 1559628, Int.ofNat 130772, Int.ofNat 181001, Int.ofNat 345535, Int.negSucc 93586, Int.ofNat 114795,
    Int.negSucc 7447, Int.ofNat 18999, Int.negSucc 2961, Int.negSucc 67724, Int.ofNat 66525, Int.ofNat 24610, Int.negSucc 70998, Int.ofNat 23542,
    Int.ofNat 31407, Int.negSucc 30492, Int.ofNat 474, Int.ofNat 14167, Int.negSucc 8017, Int.negSucc 1312, Int.ofNat 3804, Int.negSucc 1719,
    Int.negSucc 271, Int.ofNat 704, Int.negSucc 346, Int.ofNat 17, Int.ofNat 79, Int.negSucc 54, Int.ofNat 16, Int.ofNat 1,
    Int.negSucc 3, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_ccc2_p7 : List (List Int) := [
  [
    Int.ofNat 12987976131, Int.negSucc 26268654712, Int.ofNat 27757538072, Int.negSucc 31006322561, Int.ofNat 34380534148, Int.negSucc 34456701043, Int.ofNat 28987037878, Int.negSucc 19336268087,
    Int.ofNat 9463634270, Int.negSucc 2730507900, Int.negSucc 185855759, Int.ofNat 683354503, Int.negSucc 387431012, Int.ofNat 132958331, Int.negSucc 28541175, Int.ofNat 8172944,
    Int.ofNat 5109631, Int.ofNat 3745099, Int.negSucc 2389025, Int.ofNat 8451288, Int.negSucc 2125868, Int.ofNat 3546581, Int.negSucc 3328831, Int.ofNat 277751,
    Int.negSucc 1159005, Int.negSucc 3819735, Int.negSucc 672681, Int.negSucc 4008622, Int.ofNat 255203, Int.negSucc 1307810, Int.negSucc 400056, Int.ofNat 987668,
    Int.ofNat 22609, Int.ofNat 1189902, Int.ofNat 508127, Int.ofNat 219232, Int.ofNat 350414, Int.negSucc 28575, Int.ofNat 105785, Int.ofNat 14026,
    Int.negSucc 25704, Int.ofNat 25898, Int.negSucc 44578, Int.ofNat 24955, Int.ofNat 40172, Int.negSucc 57451, Int.ofNat 4361, Int.ofNat 38898,
    Int.negSucc 25907, Int.negSucc 7148, Int.ofNat 17535, Int.negSucc 6639, Int.negSucc 3903, Int.ofNat 4973, Int.negSucc 1413, Int.negSucc 945,
    Int.ofNat 1042, Int.negSucc 336, Int.negSucc 102, Int.ofNat 158, Int.negSucc 74, Int.ofNat 8, Int.ofNat 11, Int.negSucc 9,
    Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 6096110274, Int.negSucc 11045532546, Int.ofNat 7662067427, Int.negSucc 3151917730, Int.ofNat 395899642, Int.negSucc 1886735528, Int.ofNat 6807475957, Int.negSucc 11344908609,
    Int.ofNat 12267285013, Int.negSucc 9547125285, Int.ofNat 5538746590, Int.negSucc 2405427855, Int.ofNat 775964729, Int.negSucc 185105964, Int.ofNat 32088502, Int.negSucc 1182251,
    Int.negSucc 1754235, Int.negSucc 2375701, Int.ofNat 1196805, Int.ofNat 1343213, Int.negSucc 3657071, Int.ofNat 1436855, Int.negSucc 1902216, Int.ofNat 1989680,
    Int.negSucc 1613813, Int.ofNat 481863, Int.ofNat 502342, Int.negSucc 68843, Int.ofNat 1239924, Int.negSucc 782612, Int.ofNat 881940, Int.negSucc 244677,
    Int.ofNat 55844, Int.ofNat 49566, Int.negSucc 343847, Int.ofNat 57756, Int.negSucc 133038, Int.negSucc 183, Int.ofNat 12073, Int.negSucc 51408,
    Int.ofNat 23244, Int.negSucc 11205, Int.negSucc 6914, Int.ofNat 38412, Int.negSucc 34348, Int.negSucc 11762, Int.ofNat 38203, Int.negSucc 16889,
    Int.negSucc 13770, Int.ofNat 18108, Int.negSucc 3802, Int.negSucc 6279, Int.ofNat 5393, Int.negSucc 691, Int.negSucc 1602, Int.ofNat 1209,
    Int.negSucc 215, Int.negSucc 236, Int.ofNat 208, Int.negSucc 67, Int.negSucc 9, Int.ofNat 21, Int.negSucc 11, Int.ofNat 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4160863354, Int.ofNat 8188405758, Int.negSucc 7845417781, Int.ofNat 7477376602, Int.negSucc 7269236537, Int.ofNat 7143301101, Int.negSucc 6692440181, Int.ofNat 5566712209,
    Int.negSucc 3890720572, Int.ofNat 2198778871, Int.negSucc 974700365, Int.ofNat 328432482, Int.negSucc 83440678, Int.ofNat 15085223, Int.negSucc 2853094, Int.negSucc 96099,
    Int.negSucc 2048689, Int.ofNat 68486, Int.ofNat 248600, Int.negSucc 2088412, Int.ofNat 1104713, Int.negSucc 1354479, Int.ofNat 1766292, Int.negSucc 1040225,
    Int.ofNat 1138445, Int.ofNat 317171, Int.ofNat 434449, Int.ofNat 860752, Int.negSucc 404582, Int.ofNat 684253, Int.negSucc 332186, Int.ofNat 47791,
    Int.negSucc 136969, Int.negSucc 276848, Int.negSucc 23404, Int.negSucc 116124, Int.negSucc 36551, Int.ofNat 6692, Int.negSucc 40829, Int.ofNat 4272,
    Int.ofNat 13902, Int.negSucc 20624, Int.ofNat 24391, Int.negSucc 10257, Int.negSucc 20433, Int.ofNat 29878, Int.negSucc 6259, Int.negSucc 17334,
    Int.ofNat 15832, Int.negSucc 505, Int.negSucc 7825, Int.ofNat 5171, Int.ofNat 138, Int.negSucc 2144, Int.ofNat 1285, Int.negSucc 68,
    Int.negSucc 367, Int.ofNat 251, Int.negSucc 57, Int.negSucc 28, Int.ofNat 32, Int.negSucc 14, Int.ofNat 2, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1622732426, Int.negSucc 3192730821, Int.ofNat 3038019653, Int.negSucc 2795569333, Int.ofNat 2471338310, Int.negSucc 2062419136, Int.ofNat 1572489335, Int.negSucc 1052650659,
    Int.ofNat 593094407, Int.negSucc 270191046, Int.ofNat 95796380, Int.negSucc 25350127, Int.ofNat 5430519, Int.negSucc 749579, Int.ofNat 925844, Int.negSucc 283150,
    Int.ofNat 924946, Int.ofNat 314477, Int.ofNat 214651, Int.ofNat 427649, Int.ofNat 24836, Int.ofNat 477529, Int.negSucc 475321, Int.ofNat 192547,
    Int.negSucc 474485, Int.negSucc 79137, Int.negSucc 357780, Int.negSucc 340075, Int.negSucc 77073, Int.negSucc 205757, Int.ofNat 66408, Int.negSucc 18469,
    Int.ofNat 86006, Int.ofNat 89841, Int.ofNat 87417, Int.ofNat 44318, Int.ofNat 42956, Int.ofNat 7460, Int.negSucc 5323, Int.ofNat 25089,
    Int.negSucc 16465, Int.ofNat 6701, Int.ofNat 6701, Int.negSucc 20443, Int.ofNat 17627, Int.ofNat 2942, Int.negSucc 17397, Int.ofNat 11481,
    Int.ofNat 2621, Int.negSucc 8329, Int.ofNat 4328, Int.ofNat 985, Int.negSucc 2494, Int.ofNat 1242, Int.ofNat 98, Int.negSucc 483,
    Int.ofNat 282, Int.negSucc 42, Int.negSucc 49, Int.ofNat 42, Int.negSucc 16, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 351380342, Int.ofNat 684965245, Int.negSucc 632772295, Int.ofNat 551695272, Int.negSucc 448756966, Int.ofNat 334559085, Int.negSucc 222082666, Int.ofNat 126883430,
    Int.negSucc 59815067, Int.ofNat 22291865, Int.negSucc 6296106, Int.ofNat 1286705, Int.negSucc 331196, Int.ofNat 83399, Int.negSucc 277526, Int.ofNat 68669,
    Int.negSucc 227290, Int.negSucc 24071, Int.negSucc 212231, Int.ofNat 6707, Int.negSucc 90506, Int.negSucc 61787, Int.ofNat 39913, Int.negSucc 30558,
    Int.ofNat 153554, Int.negSucc 13924, Int.ofNat 137300, Int.ofNat 38763, Int.ofNat 79390, Int.ofNat 44120, Int.negSucc 19328, Int.ofNat 20758,
    Int.negSucc 48308, Int.ofNat 323, Int.negSucc 33076, Int.negSucc 18913, Int.negSucc 145, Int.negSucc 21902, Int.ofNat 14819, Int.negSucc 5804,
    Int.negSucc 7084, Int.ofNat 13169, Int.negSucc 14009, Int.ofNat 5609, Int.ofNat 8562, Int.negSucc 14407, Int.ofNat 6263, Int.ofNat 4956,
    Int.negSucc 7773, Int.ofNat 3027, Int.ofNat 1732, Int.negSucc 2607, Int.ofNat 1076, Int.ofNat 272, Int.negSucc 569, Int.ofNat 294,
    Int.negSucc 22, Int.negSucc 69, Int.ofNat 52, Int.negSucc 17, Int.negSucc 0, Int.ofNat 3, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 51979133, Int.negSucc 100373109, Int.ofNat 90065379, Int.negSucc 74687846, Int.ofNat 56464376, Int.negSucc 38204795, Int.ofNat 22449912, Int.negSucc 11071416,
    Int.ofNat 4365759, Int.negSucc 1316442, Int.ofNat 295524, Int.negSucc 54885, Int.ofNat 39106, Int.negSucc 22496, Int.ofNat 50356, Int.negSucc 14438,
    Int.ofNat 51203, Int.negSucc 20924, Int.ofNat 56507, Int.negSucc 7734, Int.ofNat 18663, Int.ofNat 7130, Int.negSucc 9484, Int.ofNat 20165,
    Int.negSucc 37969, Int.ofNat 9634, Int.negSucc 29627, Int.negSucc 3182, Int.negSucc 6999, Int.negSucc 21538, Int.ofNat 13852, Int.negSucc 12034,
    Int.ofNat 11574, Int.ofNat 6240, Int.negSucc 7252, Int.ofNat 15786, Int.negSucc 8775, Int.ofNat 5296, Int.ofNat 5877, Int.negSucc 11813,
    Int.ofNat 11011, Int.negSucc 5195, Int.negSucc 2968, Int.ofNat 9959, Int.negSucc 9559, Int.ofNat 1446, Int.ofNat 6082, Int.negSucc 6349,
    Int.ofNat 1532, Int.ofNat 2262, Int.negSucc 2472, Int.ofNat 807, Int.ofNat 434, Int.negSucc 616, Int.ofNat 282, Int.ofNat 1,
    Int.negSucc 86, Int.ofNat 59, Int.negSucc 18, Int.negSucc 1, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5826549, Int.ofNat 11147278, Int.negSucc 9724237, Int.ofNat 7683532, Int.negSucc 5414970, Int.ofNat 3334853, Int.negSucc 1735819, Int.ofNat 735732,
    Int.negSucc 240473, Int.ofNat 59184, Int.negSucc 11876, Int.ofNat 2510, Int.negSucc 2023, Int.negSucc 1233, Int.negSucc 41, Int.negSucc 3586,
    Int.negSucc 764, Int.negSucc 3434, Int.ofNat 1798, Int.negSucc 6820, Int.ofNat 3076, Int.negSucc 3593, Int.ofNat 2250, Int.ofNat 179,
    Int.negSucc 2925, Int.ofNat 7694, Int.negSucc 5735, Int.ofNat 9113, Int.negSucc 6157, Int.ofNat 3742, Int.ofNat 2779, Int.negSucc 6494,
    Int.ofNat 9253, Int.negSucc 10750, Int.ofNat 5992, Int.negSucc 680, Int.negSucc 5446, Int.ofNat 9338, Int.negSucc 9508, Int.ofNat 4485,
    Int.ofNat 2027, Int.negSucc 6793, Int.ofNat 7964, Int.negSucc 4376, Int.negSucc 2013, Int.ofNat 5928, Int.negSucc 4414, Int.ofNat 132,
    Int.ofNat 2495, Int.negSucc 2122, Int.ofNat 479, Int.ofNat 563, Int.negSucc 617, Int.ofNat 249, Int.ofNat 28, Int.negSucc 99,
    Int.ofNat 62, Int.negSucc 17, Int.negSucc 3, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 518502, Int.negSucc 982236, Int.ofNat 831436, Int.negSucc 623339, Int.ofNat 405925, Int.negSucc 222887, Int.ofNat 97321, Int.negSucc 29342,
    Int.ofNat 1200, Int.ofNat 7290, Int.negSucc 9262, Int.ofNat 9795, Int.negSucc 9520, Int.ofNat 9129, Int.negSucc 7652, Int.ofNat 6157,
    Int.negSucc 3666, Int.ofNat 1752, Int.ofNat 1228, Int.negSucc 3938, Int.ofNat 6946, Int.negSucc 8605, Int.ofNat 9544, Int.negSucc 9625,
    Int.ofNat 7812, Int.negSucc 4809, Int.ofNat 741, Int.ofNat 2826, Int.negSucc 6667, Int.ofNat 8954, Int.negSucc 8875, Int.ofNat 6615,
    Int.negSucc 2864, Int.negSucc 1952, Int.ofNat 6249, Int.negSucc 7907, Int.ofNat 6988, Int.negSucc 3472, Int.negSucc 1566, Int.ofNat 5548,
    Int.negSucc 6451, Int.ofNat 4287, Int.negSucc 185, Int.negSucc 3704, Int.ofNat 4756, Int.negSucc 2391, Int.negSucc 934, Int.ofNat 2410,
    Int.negSucc 1625, Int.ofNat 145, Int.ofNat 641, Int.negSucc 575, Int.ofNat 197, Int.ofNat 55, Int.negSucc 107, Int.ofNat 63,
    Int.negSucc 15, Int.negSucc 5, Int.ofNat 7, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc2_p8 : List (List Int) := [
  [
    Int.negSucc 35189, Int.ofNat 65641, Int.negSucc 52827, Int.ofNat 35899, Int.negSucc 19328, Int.ofNat 6715, Int.ofNat 822, Int.negSucc 3999,
    Int.ofNat 4756, Int.negSucc 4365, Int.ofNat 3660, Int.negSucc 2597, Int.ofNat 1416, Int.ofNat 63, Int.negSucc 1568, Int.ofNat 3179,
    Int.negSucc 4585, Int.ofNat 5809, Int.negSucc 6615, Int.ofNat 6808, Int.negSucc 6215, Int.ofNat 4751, Int.negSucc 2690, Int.ofNat 5,
    Int.ofNat 2816, Int.negSucc 5260, Int.ofNat 6713, Int.negSucc 6942, Int.ofNat 5739, Int.negSucc 3069, Int.negSucc 400, Int.ofNat 3650,
    Int.negSucc 5936, Int.ofNat 6517, Int.negSucc 4903, Int.ofNat 1764, Int.ofNat 1773, Int.negSucc 4560, Int.ofNat 5363, Int.negSucc 3752,
    Int.ofNat 694, Int.ofNat 2272, Int.negSucc 3779, Int.ofNat 3052, Int.negSucc 664, Int.negSucc 1537, Int.ofNat 2056, Int.negSucc 1069,
    Int.negSucc 143, Int.ofNat 660, Int.negSucc 495, Int.ofNat 135, Int.ofNat 79, Int.negSucc 109, Int.ofNat 59, Int.negSucc 12,
    Int.negSucc 6, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3721, Int.negSucc 7100, Int.ofNat 6389, Int.negSucc 5440, Int.ofNat 4751, Int.negSucc 4397, Int.ofNat 4478, Int.negSucc 4823,
    Int.ofNat 5251, Int.negSucc 5738, Int.ofNat 6045, Int.negSucc 6363, Int.ofNat 6290, Int.negSucc 6188, Int.ofNat 5502, Int.negSucc 4756,
    Int.ofNat 3351, Int.negSucc 1928, Int.negSucc 9, Int.ofNat 1822, Int.negSucc 3710, Int.ofNat 5170, Int.negSucc 6069, Int.ofNat 6295,
    Int.negSucc 5481, Int.ofNat 3985, Int.negSucc 1627, Int.negSucc 826, Int.ofNat 3279, Int.negSucc 4955, Int.ofNat 5514, Int.negSucc 4762,
    Int.ofNat 2829, Int.negSucc 216, Int.negSucc 2392, Int.ofNat 4031, Int.negSucc 4287, Int.ofNat 3012, Int.negSucc 692, Int.negSucc 1645,
    Int.ofNat 2960, Int.negSucc 2786, Int.ofNat 1339, Int.ofNat 525, Int.negSucc 1674, Int.ofNat 1531, Int.negSucc 544, Int.negSucc 350,
    Int.ofNat 619, Int.negSucc 391, Int.ofNat 70, Int.ofNat 96, Int.negSucc 105, Int.ofNat 52, Int.negSucc 8, Int.negSucc 8,
    Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2346, Int.ofNat 4646, Int.negSucc 4640, Int.ofNat 4563, Int.negSucc 4553, Int.ofNat 4478, Int.negSucc 4444, Int.ofNat 4294,
    Int.negSucc 4122, Int.ofNat 3776, Int.negSucc 3348, Int.ofNat 2710, Int.negSucc 1950, Int.ofNat 992, Int.ofNat 73, Int.negSucc 1232,
    Int.ofNat 2387, Int.negSucc 3418, Int.ofNat 4234, Int.negSucc 4641, Int.ofNat 4600, Int.negSucc 3956, Int.ofNat 2810, Int.negSucc 1185,
    Int.negSucc 644, Int.ofNat 2410, Int.negSucc 3759, Int.ofNat 4378, Int.negSucc 4113, Int.ofNat 2927, Int.negSucc 1097, Int.negSucc 937,
    Int.ofNat 2642, Int.negSucc 3539, Int.ofNat 3340, Int.negSucc 2138, Int.ofNat 366, Int.ofNat 1366, Int.negSucc 2406, Int.ofNat 2378,
    Int.negSucc 1404, Int.ofNat 15, Int.ofNat 1109, Int.negSucc 1448, Int.ofNat 956, Int.negSucc 118, Int.negSucc 458, Int.ofNat 529,
    Int.negSucc 278, Int.ofNat 12, Int.ofNat 105, Int.negSucc 96, Int.ofNat 43, Int.negSucc 4, Int.negSucc 9, Int.ofNat 8,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 598, Int.ofNat 1195, Int.negSucc 1318, Int.ofNat 1443, Int.negSucc 1669, Int.ofNat 1912, Int.negSucc 2212, Int.ofNat 2550,
    Int.negSucc 2870, Int.ofNat 3246, Int.negSucc 3495, Int.ofNat 3805, Int.negSucc 3851, Int.ofNat 3944, Int.negSucc 3643, Int.ofNat 3363,
    Int.negSucc 2621, Int.ofNat 1890, Int.negSucc 769, Int.negSucc 295, Int.ofNat 1494, Int.negSucc 2515, Int.ofNat 3277, Int.negSucc 3715,
    Int.ofNat 3554, Int.negSucc 3027, Int.ofNat 1884, Int.negSucc 588, Int.negSucc 899, Int.ofNat 2098, Int.negSucc 2856, Int.ofNat 2962,
    Int.negSucc 2352, Int.ofNat 1238, Int.ofNat 154, Int.negSucc 1339, Int.ofNat 2021, Int.negSucc 1963, Int.ofNat 1246, Int.negSucc 193,
    Int.negSucc 735, Int.ofNat 1179, Int.negSucc 1018, Int.ofNat 439, Int.ofNat 168, Int.negSucc 471, Int.ofNat 410, Int.negSucc 169,
    Int.negSucc 33, Int.ofNat 106, Int.negSucc 82, Int.ofNat 33, Int.negSucc 0, Int.negSucc 10, Int.ofNat 8, Int.negSucc 4,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1661, Int.negSucc 3304, Int.ofNat 3372, Int.negSucc 3398, Int.ofNat 3496, Int.negSucc 3539, Int.ofNat 3618, Int.negSucc 3623,
    Int.ofNat 3608, Int.negSucc 3494, Int.ofNat 3292, Int.negSucc 2969, Int.ofNat 2491, Int.negSucc 1899, Int.ofNat 1121, Int.negSucc 291,
    Int.negSucc 674, Int.ofNat 1554, Int.negSucc 2415, Int.ofNat 2998, Int.negSucc 3345, Int.ofNat 3264, Int.negSucc 2800, Int.ofNat 1951,
    Int.negSucc 808, Int.negSucc 402, Int.ofNat 1551, Int.negSucc 2319, Int.ofNat 2643, Int.negSucc 2370, Int.ofNat 1625, Int.negSucc 571,
    Int.negSucc 520, Int.ofNat 1350, Int.negSucc 1736, Int.ofNat 1579, Int.negSucc 993, Int.ofNat 185, Int.ofNat 543, Int.negSucc 945,
    Int.ofNat 919, Int.negSucc 548, Int.ofNat 54, Int.ofNat 312, Int.negSucc 412, Int.ofNat 282, Int.negSucc 77, Int.negSucc 62,
    Int.ofNat 98, Int.negSucc 66, Int.ofNat 23, Int.ofNat 3, Int.negSucc 10, Int.ofNat 7, Int.negSucc 3, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 103, Int.ofNat 208, Int.negSucc 150, Int.ofNat 88, Int.ofNat 21, Int.negSucc 152, Int.ofNat 309, Int.negSucc 511,
    Int.ofNat 702, Int.negSucc 963, Int.ofNat 1159, Int.negSucc 1442, Int.ofNat 1590, Int.negSucc 1825, Int.ofNat 1850, Int.negSucc 1938,
    Int.ofNat 1761, Int.negSucc 1605, Int.ofNat 1188, Int.negSucc 757, Int.ofNat 165, Int.ofNat 434, Int.negSucc 998, Int.ofNat 1504,
    Int.negSucc 1748, Int.ofNat 1848, Int.negSucc 1573, Int.ofNat 1142, Int.negSucc 454, Int.negSucc 244, Int.ofNat 882, Int.negSucc 1302,
    Int.ofNat 1385, Int.negSucc 1166, Int.ofNat 657, Int.negSucc 63, Int.negSucc 475, Int.ofNat 777, Int.negSucc 785, Int.ofNat 532,
    Int.negSucc 158, Int.negSucc 173, Int.ofNat 339, Int.negSucc 312, Int.ofNat 164, Int.negSucc 9, Int.negSucc 76, Int.ofNat 84,
    Int.negSucc 49, Int.ofNat 13, Int.ofNat 5, Int.negSucc 9, Int.ofNat 6, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1065, Int.ofNat 2115, Int.negSucc 2187, Int.ofNat 2229, Int.negSucc 2342, Int.ofNat 2424, Int.negSucc 2543, Int.ofNat 2631,
    Int.negSucc 2701, Int.ofNat 2736, Int.negSucc 2682, Int.ofNat 2592, Int.negSucc 2336, Int.ofNat 2053, Int.negSucc 1550, Int.ofNat 1057,
    Int.negSucc 353, Int.negSucc 267, Int.ofNat 996, Int.negSucc 1538, Int.ofNat 2007, Int.negSucc 2205, Int.ofNat 2156, Int.negSucc 1855,
    Int.ofNat 1270, Int.negSucc 607, Int.negSucc 176, Int.ofNat 780, Int.negSucc 1249, Int.ofNat 1385, Int.negSucc 1258, Int.ofNat 895,
    Int.negSucc 389, Int.negSucc 94, Int.ofNat 491, Int.negSucc 676, Int.ofNat 664, Int.negSucc 465, Int.ofNat 179, Int.ofNat 92,
    Int.negSucc 259, Int.ofNat 287, Int.negSucc 201, Int.ofNat 70, Int.ofNat 33, Int.negSucc 76, Int.ofNat 66, Int.negSucc 34,
    Int.ofNat 6, Int.ofNat 7, Int.negSucc 8, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 558, Int.negSucc 1112, Int.ofNat 1112, Int.negSucc 1099, Int.ofNat 1090, Int.negSucc 1058, Int.ofNat 1027, Int.negSucc 957,
    Int.ofNat 887, Int.negSucc 759, Int.ofNat 631, Int.negSucc 431, Int.ofNat 237, Int.ofNat 27, Int.negSucc 266, Int.ofNat 551,
    Int.negSucc 775, Int.ofNat 988, Int.negSucc 1098, Int.ofNat 1128, Int.negSucc 1031, Int.ofNat 812, Int.negSucc 500, Int.ofNat 99,
    Int.ofNat 287, Int.negSucc 649, Int.ofNat 866, Int.negSucc 940, Int.ofNat 819, Int.negSucc 553, Int.ofNat 198, Int.ofNat 161,
    Int.negSucc 430, Int.ofNat 563, Int.negSucc 531, Int.ofNat 376, Int.negSucc 153, Int.negSucc 58, Int.ofNat 201, Int.negSucc 245,
    Int.ofNat 198, Int.negSucc 102, Int.ofNat 6, Int.ofNat 53, Int.negSucc 67, Int.ofNat 48, Int.negSucc 20, Int.ofNat 0,
    Int.ofNat 7, Int.negSucc 7, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_ccc2_p9 : List (List Int) := [
  [
    Int.ofNat 390, Int.negSucc 770, Int.ofNat 817, Int.negSucc 845, Int.ofNat 920, Int.negSucc 983, Int.ofNat 1070, Int.negSucc 1154,
    Int.ofNat 1227, Int.negSucc 1309, Int.ofNat 1329, Int.negSucc 1373, Int.ofNat 1298, Int.negSucc 1260, Int.ofNat 1058, Int.negSucc 908,
    Int.ofNat 582, Int.negSucc 329, Int.negSucc 56, Int.ofNat 345, Int.negSucc 662, Int.ofNat 869, Int.negSucc 980, Int.ofNat 998,
    Int.negSucc 843, Int.ofNat 660, Int.negSucc 332, Int.ofNat 65, Int.ofNat 232, Int.negSucc 410, Int.ofNat 510, Int.negSucc 505,
    Int.ofNat 399, Int.negSucc 259, Int.ofNat 76, Int.ofNat 67, Int.negSucc 174, Int.ofNat 207, Int.negSucc 179, Int.ofNat 109,
    Int.negSucc 29, Int.negSucc 30, Int.ofNat 56, Int.negSucc 52, Int.ofNat 31, Int.negSucc 10, Int.negSucc 3, Int.ofNat 7,
    Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 608, Int.ofNat 1205, Int.negSucc 1239, Int.ofNat 1249, Int.negSucc 1296, Int.ofNat 1318, Int.negSucc 1360, Int.ofNat 1375,
    Int.negSucc 1382, Int.ofNat 1362, Int.negSucc 1297, Int.ofNat 1208, Int.negSucc 1039, Int.ofNat 857, Int.negSucc 574, Int.ofNat 307,
    Int.ofNat 48, Int.negSucc 340, Int.ofNat 666, Int.negSucc 873, Int.ofNat 1030, Int.negSucc 1039, Int.ofNat 935, Int.negSucc 722,
    Int.ofNat 404, Int.negSucc 92, Int.negSucc 235, Int.ofNat 436, Int.negSucc 558, Int.ofNat 528, Int.negSucc 413, Int.ofNat 238,
    Int.negSucc 54, Int.negSucc 81, Int.ofNat 169, Int.negSucc 185, Int.ofNat 161, Int.negSucc 102, Int.ofNat 39, Int.ofNat 13,
    Int.negSucc 43, Int.ofNat 48, Int.negSucc 36, Int.ofNat 18, Int.negSucc 2, Int.negSucc 5, Int.ofNat 6, Int.negSucc 5,
    Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 199, Int.negSucc 398, Int.ofNat 395, Int.negSucc 390, Int.ofNat 383, Int.negSucc 368, Int.ofNat 353, Int.negSucc 323,
    Int.ofNat 293, Int.negSucc 241, Int.ofNat 192, Int.negSucc 114, Int.ofNat 46, Int.ofNat 53, Int.negSucc 131, Int.ofNat 233,
    Int.negSucc 299, Int.ofNat 367, Int.negSucc 388, Int.ofNat 387, Int.negSucc 337, Int.ofNat 250, Int.negSucc 137, Int.negSucc 1,
    Int.ofNat 123, Int.negSucc 235, Int.ofNat 285, Int.negSucc 295, Int.ofNat 240, Int.negSucc 150, Int.ofNat 42, Int.ofNat 57,
    Int.negSucc 121, Int.ofNat 147, Int.negSucc 129, Int.ofNat 89, Int.negSucc 38, Int.negSucc 5, Int.ofNat 32, Int.negSucc 41,
    Int.ofNat 35, Int.negSucc 22, Int.ofNat 8, Int.ofNat 1, Int.negSucc 5, Int.ofNat 5, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 202, Int.negSucc 398, Int.ofNat 419, Int.negSucc 427, Int.ofNat 458, Int.negSucc 479, Int.ofNat 512, Int.negSucc 540,
    Int.ofNat 561, Int.negSucc 585, Int.ofNat 579, Int.negSucc 584, Int.ofNat 532, Int.negSucc 502, Int.ofNat 395, Int.negSucc 323,
    Int.ofNat 169, Int.negSucc 64, Int.negSucc 99, Int.ofNat 203, Int.negSucc 319, Int.ofNat 376, Int.negSucc 392, Int.ofNat 372,
    Int.negSucc 282, Int.ofNat 200, Int.negSucc 66, Int.negSucc 18, Int.ofNat 111, Int.negSucc 145, Int.ofNat 156, Int.negSucc 137,
    Int.ofNat 95, Int.negSucc 60, Int.ofNat 16, Int.ofNat 9, Int.negSucc 30, Int.ofNat 35, Int.negSucc 33, Int.ofNat 22,
    Int.negSucc 11, Int.ofNat 1, Int.ofNat 3, Int.negSucc 5, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 293, Int.ofNat 578, Int.negSucc 596, Int.ofNat 599, Int.negSucc 624, Int.ofNat 633, Int.negSucc 654, Int.ofNat 661,
    Int.negSucc 663, Int.ofNat 655, Int.negSucc 621, Int.ofNat 583, Int.negSucc 497, Int.ofNat 417, Int.negSucc 276, Int.ofNat 159,
    Int.ofNat 14, Int.negSucc 140, Int.ofNat 297, Int.negSucc 384, Int.ofNat 458, Int.negSucc 459, Int.ofNat 410, Int.negSucc 319,
    Int.ofNat 176, Int.negSucc 51, Int.negSucc 88, Int.ofNat 158, Int.negSucc 207, Int.ofNat 186, Int.negSucc 142, Int.ofNat 81,
    Int.negSucc 20, Int.negSucc 13, Int.ofNat 37, Int.negSucc 37, Int.ofNat 33, Int.negSucc 22, Int.ofNat 12, Int.negSucc 3,
    Int.negSucc 1, Int.ofNat 4, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 169, Int.negSucc 334, Int.ofNat 341, Int.negSucc 340, Int.ofNat 348, Int.negSucc 348, Int.ofNat 352, Int.negSucc 346,
    Int.ofNat 339, Int.negSucc 322, Int.ofNat 295, Int.negSucc 260, Int.ofNat 207, Int.negSucc 151, Int.ofNat 74, Int.negSucc 4,
    Int.negSucc 81, Int.ofNat 146, Int.negSucc 212, Int.ofNat 243, Int.negSucc 258, Int.ofNat 235, Int.negSucc 188, Int.ofNat 119,
    Int.negSucc 35, Int.negSucc 35, Int.ofNat 98, Int.negSucc 122, Int.ofNat 125, Int.negSucc 95, Int.ofNat 55, Int.negSucc 13,
    Int.negSucc 17, Int.ofNat 30, Int.negSucc 32, Int.ofNat 23, Int.negSucc 14, Int.ofNat 5, Int.ofNat 0, Int.negSucc 3,
    Int.ofNat 3, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 23, Int.ofNat 46, Int.negSucc 45, Int.ofNat 43, Int.negSucc 40, Int.ofNat 37, Int.negSucc 32, Int.ofNat 25,
    Int.negSucc 19, Int.ofNat 8, Int.negSucc 0, Int.negSucc 12, Int.ofNat 21, Int.negSucc 36, Int.ofNat 43, Int.negSucc 55,
    Int.ofNat 57, Int.negSucc 62, Int.ofNat 55, Int.negSucc 48, Int.ofNat 33, Int.negSucc 15, Int.negSucc 3, Int.ofNat 23,
    Int.negSucc 35, Int.ofNat 45, Int.negSucc 42, Int.ofNat 37, Int.negSucc 22, Int.ofNat 7, Int.ofNat 6, Int.negSucc 16,
    Int.ofNat 18, Int.negSucc 17, Int.ofNat 11, Int.negSucc 5, Int.ofNat 0, Int.ofNat 2, Int.negSucc 3, Int.ofNat 3,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 51, Int.ofNat 101, Int.negSucc 106, Int.ofNat 106, Int.negSucc 112, Int.ofNat 115, Int.negSucc 121, Int.ofNat 124,
    Int.negSucc 127, Int.ofNat 129, Int.negSucc 124, Int.ofNat 121, Int.negSucc 106, Int.ofNat 95, Int.negSucc 68, Int.ofNat 50,
    Int.negSucc 15, Int.negSucc 7, Int.ofNat 41, Int.negSucc 59, Int.ofNat 79, Int.negSucc 84, Int.ofNat 80, Int.negSucc 68,
    Int.ofNat 44, Int.negSucc 24, Int.negSucc 3, Int.ofNat 17, Int.negSucc 30, Int.ofNat 30, Int.negSucc 26, Int.ofNat 18,
    Int.negSucc 8, Int.ofNat 3, Int.ofNat 2, Int.negSucc 2, Int.ofNat 3, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LL_ccc2_M : List (List Int) := st_LL_ccc2_p0 ++ st_LL_ccc2_p1 ++ st_LL_ccc2_p2 ++ st_LL_ccc2_p3 ++ st_LL_ccc2_p4 ++ st_LL_ccc2_p5 ++ st_LL_ccc2_p6 ++ st_LL_ccc2_p7 ++ st_LL_ccc2_p8 ++ st_LL_ccc2_p9
def st_LL_ccc2 : List (List Int) × Nat := (st_LL_ccc2_M, 1783589027105230)
private def c2_LL_2_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 17490040582732777355, Int.ofNat 27359072562393794797, Int.negSucc 9239988097893131340, Int.negSucc 8655997712252044911, Int.ofNat 17264603594266374566, Int.negSucc 14789562560490259105, Int.ofNat 6269169495649085423, Int.ofNat 1521873692686781144,
    Int.negSucc 4920634928985336114, Int.ofNat 4413835352661210377, Int.negSucc 2424903489192039647, Int.ofNat 819541677074133320, Int.negSucc 91176802069021821, Int.negSucc 70183058468853939, Int.ofNat 45164004403919501, Int.negSucc 11940476970477665,
    Int.ofNat 1949752913590737, Int.negSucc 1979715955731833, Int.ofNat 1382832723079702, Int.ofNat 392903684369425, Int.negSucc 807136679995976, Int.ofNat 20044145359671, Int.ofNat 330234437901228, Int.negSucc 47201380675231,
    Int.negSucc 115933295332400, Int.ofNat 18128614603626, Int.ofNat 39847622627591, Int.negSucc 3671376972952, Int.negSucc 10539068684561, Int.negSucc 1823170792487, Int.negSucc 290974437051, Int.ofNat 3123939662106,
    Int.ofNat 560191112301, Int.negSucc 1808476047290, Int.ofNat 2137841139119, Int.ofNat 225838962984, Int.negSucc 3160038663111, Int.ofNat 439291318612, Int.ofNat 2421928847192, Int.negSucc 428770046242,
    Int.negSucc 1332679232075, Int.ofNat 222754371030, Int.ofNat 612215828236, Int.negSucc 43239970710, Int.negSucc 261515809606, Int.negSucc 62687421089, Int.ofNat 103126617830, Int.ofNat 104974416315,
    Int.negSucc 21737111749, Int.negSucc 104670512096, Int.negSucc 30133114435, Int.ofNat 76784052255, Int.ofNat 65041585695, Int.negSucc 27394648859, Int.negSucc 74670748745, Int.negSucc 31333392479,
    Int.ofNat 40892699522, Int.ofNat 59588910662, Int.ofNat 22489126469, Int.negSucc 16261498915, Int.negSucc 30051419038, Int.negSucc 22802402730, Int.negSucc 7775932480, Int.ofNat 2412992728,
    Int.ofNat 5795252696, Int.ofNat 5252407016, Int.ofNat 3334515612, Int.ofNat 1741802586, Int.ofNat 774252889, Int.ofNat 299581870, Int.ofNat 104333417, Int.ofNat 32029332,
    Int.ofNat 9096065, Int.ofNat 2278556, Int.ofNat 533503, Int.ofNat 108375, Int.ofNat 20079, Int.ofNat 2883, Int.ofNat 268, Int.negSucc 35
],
  [
    Int.ofNat 11994493884473514056, Int.negSucc 13490911907518124571, Int.negSucc 10617735789839036697, Int.ofNat 31962717216343980325, Int.negSucc 37580199839165257239, Int.ofNat 26562990670965092174, Int.negSucc 8491381673544445859, Int.negSucc 5493056370232179474,
    Int.ofNat 10429486070420886899, Int.negSucc 8430360316957076040, Int.ofNat 4311249334591608877, Int.negSucc 1316308245133315182, Int.ofNat 67806514685281831, Int.ofNat 157401988704125078, Int.negSucc 84333377660651952, Int.ofNat 19523158851130299,
    Int.negSucc 2923247452125580, Int.ofNat 3894537244984491, Int.negSucc 2566148169844023, Int.negSucc 961655917772256, Int.ofNat 1581307970171329, Int.ofNat 47634411729699, Int.negSucc 674939463020495, Int.ofNat 72343994646095,
    Int.ofNat 236472887769286, Int.negSucc 28937379415125, Int.negSucc 70699589593269, Int.negSucc 2488476258712, Int.ofNat 23079911822521, Int.ofNat 5697087153748, Int.negSucc 10471458062788, Int.negSucc 854945040574,
    Int.ofNat 1174159927916, Int.negSucc 678902012848, Int.ofNat 5836446926250, Int.negSucc 90627345414, Int.negSucc 7297989585438, Int.ofNat 619118562945, Int.ofNat 5137829614638, Int.negSucc 548074750179,
    Int.negSucc 2621952242698, Int.ofNat 278341786866, Int.ofNat 1096362843883, Int.negSucc 35094114364, Int.negSucc 412520903909, Int.negSucc 121539088826, Int.ofNat 130779468262, Int.ofNat 191061689380,
    Int.ofNat 6791931521, Int.negSucc 194568546948, Int.negSucc 95392312086, Int.ofNat 149091016381, Int.ofNat 154931723688, Int.negSucc 60517743751, Int.negSucc 163921377853, Int.negSucc 51926034392,
    Int.ofNat 85441122942, Int.ofNat 112123623864, Int.ofNat 47524733567, Int.negSucc 32099969264, Int.negSucc 62129530779, Int.negSucc 44264724398, Int.negSucc 15543710286, Int.ofNat 4711677825,
    Int.ofNat 11844023656, Int.ofNat 10363388612, Int.ofNat 6681855828, Int.ofNat 3460665173, Int.ofNat 1533389535, Int.ofNat 598152613, Int.ofNat 204838707, Int.ofNat 64144478,
    Int.ofNat 17738705, Int.ofNat 4569821, Int.ofNat 1034303, Int.ofNat 217569, Int.ofNat 38554, Int.ofNat 5833, Int.ofNat 476, Int.negSucc 63
],
  [
    Int.ofNat 33099293391142436988, Int.negSucc 65975488127929386771, Int.ofNat 62988723202721681925, Int.negSucc 52956699252161240788, Int.ofNat 34896126339962412155, Int.negSucc 13545424215285278000, Int.negSucc 3584155440159933119, Int.ofNat 11646796576402063516,
    Int.negSucc 11298586259645503677, Int.ofNat 6913455555184070869, Int.negSucc 2708137828901911712, Int.ofNat 443234352870203937, Int.ofNat 211552224092027611, Int.negSucc 184747762909842511, Int.ofNat 62310664329071710, Int.negSucc 7264369714441312,
    Int.ofNat 700832999570020, Int.negSucc 3850723738193950, Int.ofNat 1962464023619627, Int.ofNat 1452904794327380, Int.negSucc 1476058373140783, Int.negSucc 283113476051039, Int.ofNat 668828431161665, Int.ofNat 23647680738530,
    Int.negSucc 245750871443140, Int.negSucc 779042418549, Int.ofNat 83406698696182, Int.ofNat 3336223293202, Int.negSucc 20625468995409, Int.negSucc 6666994283789, Int.negSucc 1348558384031, Int.ofNat 6944295610751,
    Int.ofNat 1439660895673, Int.negSucc 3430004399337, Int.ofNat 4190621081601, Int.ofNat 3874685429, Int.negSucc 6292505462182, Int.ofNat 1249061106943, Int.ofNat 4828113907633, Int.negSucc 1062933619565,
    Int.negSucc 2656613858162, Int.ofNat 532017036026, Int.ofNat 1222172534592, Int.negSucc 116021900023, Int.negSucc 526076961217, Int.negSucc 117434489078, Int.ofNat 212554928740, Int.ofNat 209986117433,
    Int.negSucc 50806944662, Int.negSucc 213169115658, Int.negSucc 53778028912, Int.ofNat 159652392182, Int.ofNat 126028169121, Int.negSucc 61549326666, Int.negSucc 148877406639, Int.negSucc 57801364867,
    Int.ofNat 84397090299, Int.ofNat 118493161104, Int.ofNat 42620556954, Int.negSucc 34459056095, Int.negSucc 60290299786, Int.negSucc 44807745331, Int.negSucc 14785380872, Int.ofNat 5264606053,
    Int.ofNat 11678389658, Int.ofNat 10421693086, Int.ofNat 6566239740, Int.ofNat 3406345365, Int.ofNat 1506732489, Int.ofNat 580072977, Int.ofNat 201053817, Int.ofNat 61470984,
    Int.ofNat 17363689, Int.ofNat 4334048, Int.ofNat 1008033, Int.ofNat 203890, Int.ofNat 37363, Int.ofNat 5293, Int.ofNat 460, Int.negSucc 77
],
  [
    Int.negSucc 53430255267320061118, Int.ofNat 97573130606509275640, Int.negSucc 72558251874694762329, Int.ofNat 39514824181241861521, Int.negSucc 8388662712937948170, Int.negSucc 12558879302803555199, Int.ofNat 20227223153757328866, Int.negSucc 17402290198183068084,
    Int.ofNat 10111799589138971106, Int.negSucc 3652662356570862165, Int.ofNat 228513824415281214, Int.ofNat 675819861506730974, Int.negSucc 483094842489801034, Int.ofNat 167343274730962194, Int.negSucc 18283877497155831, Int.negSucc 9415391641284056,
    Int.ofNat 915483996032255, Int.ofNat 4008469840664705, Int.negSucc 879008658550689, Int.negSucc 2171677932322956, Int.ofNat 1182690242763394, Int.ofNat 677248579114719, Int.negSucc 641467951544762, Int.negSucc 164999399956566,
    Int.ofNat 247303828152992, Int.ofNat 47597800627397, Int.negSucc 73936204682913, Int.negSucc 24726583241329, Int.ofNat 21555470136987, Int.ofNat 10711903019258, Int.negSucc 8343719563406, Int.negSucc 1281533654883,
    Int.negSucc 117709369099, Int.negSucc 615762418461, Int.ofNat 6224497453896, Int.negSucc 541377808626, Int.negSucc 7221795914353, Int.ofNat 1150311934024, Int.ofNat 4971047501928, Int.negSucc 918429512775,
    Int.negSucc 2511075549518, Int.ofNat 475647131396, Int.ofNat 1052333470332, Int.negSucc 127523050818, Int.negSucc 409571874795, Int.negSucc 80237315927, Int.ofNat 145831293000, Int.ofNat 174214072234,
    Int.negSucc 12322549383, Int.negSucc 190922358599, Int.negSucc 79511221574, Int.ofNat 153583563887, Int.ofNat 146225088333, Int.negSucc 69318407771, Int.negSucc 164177248604, Int.negSucc 44067391014,
    Int.ofNat 92273781294, Int.ofNat 110609519173, Int.ofNat 41971107972, Int.negSucc 35396666426, Int.negSucc 62459503530, Int.negSucc 42823837694, Int.negSucc 13887338663, Int.ofNat 5533236779,
    Int.ofNat 11997877845, Int.ofNat 10210564177, Int.ofNat 6465767872, Int.ofNat 3311379881, Int.ofNat 1450474337, Int.ofNat 560474740, Int.ofNat 190225924, Int.ofNat 58970603,
    Int.ofNat 16186441, Int.ofNat 4120735, Int.ofNat 925839, Int.ofNat 191605, Int.ofNat 33510, Int.ofNat 4870, Int.ofNat 346, Int.negSucc 76
],
  [
    Int.ofNat 27062003248764492262, Int.negSucc 43040359581738539408, Int.ofNat 15322020874926652312, Int.ofNat 15686447044363540303, Int.negSucc 36516295511091322939, Int.ofNat 40773098095815121947, Int.negSucc 31332997399100159514, Int.ofNat 16673726821787380469,
    Int.negSucc 4697753485209734006, Int.negSucc 1302319586107828294, Int.ofNat 2458968448274066512, Int.negSucc 1542234173281332188, Int.ofNat 540629542693517013, Int.negSucc 63150410459170019, Int.negSucc 41563926712537540, Int.ofNat 22686688420856420,
    Int.ofNat 431419795414836, Int.negSucc 4312676310008410, Int.negSucc 803395629864224, Int.ofNat 2915993819851550, Int.negSucc 594456256964234, Int.negSucc 1158048880242258, Int.ofNat 496164612436134, Int.ofNat 375795763001463,
    Int.negSucc 222166725194396, Int.negSucc 115546324909244, Int.ofNat 75674764948781, Int.ofNat 35868201816115, Int.negSucc 14395644186112, Int.negSucc 15141115259305, Int.negSucc 4621712110147, Int.ofNat 8522247452703,
    Int.ofNat 2490554721927, Int.negSucc 2641029221666, Int.ofNat 3912318128192, Int.negSucc 1381611994694, Int.negSucc 6146145094597, Int.ofNat 2336570250323, Int.ofNat 4716291796298, Int.negSucc 1651892189573,
    Int.negSucc 2588209120536, Int.ofNat 776965898134, Int.ofNat 1193327630408, Int.negSucc 200241123484, Int.negSucc 524759391455, Int.negSucc 92953049506, Int.ofNat 226747150941, Int.ofNat 207770388985,
    Int.negSucc 70936233683, Int.negSucc 222360727945, Int.negSucc 34642215468, Int.ofNat 176390265023, Int.ofNat 113334619756, Int.negSucc 81362151769, Int.negSucc 146681683502, Int.negSucc 42767669762,
    Int.ofNat 91760899210, Int.ofNat 115744331994, Int.ofNat 35467683245, Int.negSucc 39986652201, Int.negSucc 60627949940, Int.negSucc 42317589765, Int.negSucc 12514322668, Int.ofNat 6506612759,
    Int.ofNat 11897447916, Int.ofNat 10155431524, Int.ofNat 6257902168, Int.ofNat 3180695115, Int.ofNat 1386266908, Int.ofNat 525770093, Int.ofNat 179600621, Int.ofNat 54252632,
    Int.ofNat 15075170, Int.ofNat 3722887, Int.ofNat 848298, Int.ofNat 169322, Int.ofNat 29965, Int.ofNat 4054, Int.ofNat 268, Int.negSucc 90
],
  [
    Int.ofNat 22361028350868727378, Int.negSucc 50767408732802512977, Int.ofNat 63867160593088052448, Int.negSucc 72745789984141668884, Int.ofNat 68345221210407555617, Int.negSucc 50247749155234680909, Int.ofNat 26278785419214599734, Int.negSucc 6294167237823326176,
    Int.negSucc 4286655229828252562, Int.ofNat 6342783688940106198, Int.negSucc 4192853302731930330, Int.ofNat 1659932763866184191, Int.negSucc 280633357711350994, Int.negSucc 106665263646247402, Int.ofNat 90995582234141968, Int.negSucc 22808086074839252,
    Int.negSucc 5574421592964224, Int.ofNat 3896124622152035, Int.ofNat 3208131834006744, Int.negSucc 3362761975366698, Int.negSucc 432529897292838, Int.ofNat 1638126267038581, Int.negSucc 196771075633957, Int.negSucc 596021966078505,
    Int.ofNat 139073180304847, Int.ofNat 196234178519854, Int.negSucc 42649506862844, Int.negSucc 66864809765528, Int.ofNat 8748159154263, Int.ofNat 18809171614741, Int.negSucc 1926234496898, Int.negSucc 1181635350094,
    Int.negSucc 2871254473447, Int.negSucc 804942727123, Int.ofNat 6692384388320, Int.negSucc 1361174067086, Int.negSucc 6757759317760, Int.ofNat 2189772284889, Int.ofNat 4449190795024, Int.negSucc 1649644037307,
    Int.negSucc 2206169193972, Int.ofNat 865686117932, Int.ofNat 936121815647, Int.negSucc 311076985488, Int.negSucc 396548266382, Int.ofNat 3466556668, Int.ofNat 175389504904, Int.ofNat 138031404770,
    Int.negSucc 52212602994, Int.negSucc 180769669847, Int.negSucc 44991698822, Int.ofNat 160205628222, Int.ofNat 125561598712, Int.negSucc 85748718332, Int.negSucc 161864185750, Int.negSucc 28098995695,
    Int.ofNat 104587005046, Int.ofNat 106655340800, Int.ofNat 30664200781, Int.negSucc 41552788777, Int.negSucc 62563670548, Int.negSucc 39777723324, Int.negSucc 10661055551, Int.ofNat 7050425087,
    Int.ofNat 12210050034, Int.ofNat 9872795759, Int.ofNat 6036650131, Int.ofNat 3023765007, Int.ofNat 1294815867, Int.ofNat 490809099, Int.ofNat 163670612, Int.ofNat 49700136,
    Int.ofNat 13442342, Int.ofNat 3339354, Int.ofNat 739275, Int.ofNat 147822, Int.ofNat 25121, Int.ofNat 3319, Int.ofNat 146, Int.negSucc 93
],
  [
    Int.negSucc 52247098057187572913, Int.ofNat 103764846237869838712, Int.negSucc 98948325407720510617, Int.ofNat 85064866058368101798, Int.negSucc 60688129902487658531, Int.ofNat 31092223866009398652, Int.negSucc 5480663384159946389, Int.negSucc 9218240731798909617,
    Int.ofNat 12437397125869360657, Int.negSucc 8849657035726648331, Int.ofNat 3998650644224873684, Int.negSucc 915592261696982905, Int.negSucc 175360015135608280, Int.ofNat 248026838029946818, Int.negSucc 96510932010369039, Int.ofNat 5850450625159614,
    Int.ofNat 11873023508745893, Int.negSucc 1318514957025821, Int.negSucc 6105386633284575, Int.ofNat 2990385638205949, Int.ofNat 1909923950799511, Int.negSucc 1895763923492102, Int.negSucc 348684784791551, Int.ofNat 800734482286064,
    Int.ofNat 22710197814500, Int.negSucc 272055168904767, Int.ofNat 1143822915781, Int.ofNat 79420308662460, Int.ofNat 11305093120016, Int.negSucc 24435782671308, Int.negSucc 12671022298422, Int.ofNat 8927725942654,
    Int.ofNat 4268172504859, Int.negSucc 583754264840, Int.ofNat 3457397771449, Int.negSucc 3729708647801, Int.negSucc 5708508778776, Int.ofNat 3995191287279, Int.ofNat 4317046259706, Int.negSucc 2506463887721,
    Int.negSucc 2333651596217, Int.ofNat 1123472187464, Int.ofNat 1071629768774, Int.negSucc 322507690158, Int.negSucc 487575602713, Int.negSucc 50298116438, Int.ofNat 234353273909, Int.ofNat 195896401104,
    Int.negSucc 97779509207, Int.negSucc 229407141601, Int.negSucc 4319642873, Int.ofNat 198537814234, Int.ofNat 90748429960, Int.negSucc 112188513219, Int.negSucc 140445083731, Int.negSucc 16662703392,
    Int.ofNat 102377354462, Int.ofNat 108954361709, Int.ofNat 23387664056, Int.negSucc 48197548960, Int.negSucc 60462823255, Int.negSucc 37892284925, Int.negSucc 8846388069, Int.ofNat 8330090248,
    Int.ofNat 12120911357, Int.ofNat 9663060916, Int.ofNat 5747347276, Int.ofNat 2825535193, Int.ofNat 1201300223, Int.ofNat 444611526, Int.ofNat 148138702, Int.ofNat 43875974,
    Int.ofNat 11850464, Int.ofNat 2875513, Int.ofNat 632026, Int.ofNat 123239, Int.ofNat 20423, Int.ofNat 2502, Int.ofNat 46, Int.negSucc 99
],
  [
    Int.ofNat 43281692996231682734, Int.negSucc 82171104040426053871, Int.ofNat 68730813744800824363, Int.negSucc 46879671996176904619, Int.ofNat 20562972594083148679, Int.ofNat 3070429567275474677, Int.negSucc 17300036014894403216, Int.ofNat 20049894740624926787,
    Int.negSucc 14780819643462402413, Int.ofNat 7368341398211579583, Int.negSucc 2051830526891540507, Int.negSucc 200272314576442947, Int.ofNat 525267999121006105, Int.negSucc 261037947392391428, Int.ofNat 48813587421410765, Int.ofNat 18855329942549536,
    Int.negSucc 13476395074253587, Int.negSucc 4434428335908753, Int.ofNat 8572720491679732, Int.negSucc 1250599732490030, Int.negSucc 3646884803169845, Int.ofNat 1667878173978810, Int.ofNat 1099846317410947, Int.negSucc 849519733102343,
    Int.negSucc 286658033534980, Int.ofNat 317628807596905, Int.ofNat 86032680932811, Int.negSucc 100168044186017, Int.negSucc 30677460788126, Int.ofNat 20844170663512, Int.ofNat 11242453439322, Int.ofNat 2115927570173,
    Int.negSucc 6682421973897, Int.negSucc 1874971250215, Int.ofNat 6434169273281, Int.negSucc 2383418004719, Int.negSucc 5298782162650, Int.ofNat 3639440051189, Int.ofNat 3246613923359, Int.negSucc 2671388363453,
    Int.negSucc 1573954889609, Int.ofNat 1407134306490, Int.ofNat 704750354493, Int.negSucc 566603859012, Int.negSucc 361831119111, Int.ofNat 123950584078, Int.ofNat 216949056179, Int.ofNat 81068415770,
    Int.negSucc 113959517000, Int.negSucc 159782385151, Int.ofNat 11876046244, Int.ofNat 164483367245, Int.ofNat 87399679308, Int.negSucc 107149861292, Int.negSucc 151447460348, Int.negSucc 3921019691,
    Int.ofNat 119297992681, Int.ofNat 98557257578, Int.ofNat 13556359747, Int.negSucc 49610788568, Int.negSucc 61408178733, Int.negSucc 34876380520, Int.negSucc 6089164023, Int.ofNat 9008781222,
    Int.ofNat 12308778427, Int.ofNat 9298881011, Int.ofNat 5406920128, Int.ofNat 2620870206, Int.ofNat 1085690063, Int.ofNat 399551555, Int.ofNat 129852750, Int.ofNat 38176360,
    Int.ofNat 10105293, Int.ofNat 2414928, Int.ofNat 522682, Int.ofNat 98734, Int.ofNat 15937, Int.ofNat 1721, Int.negSucc 39, Int.negSucc 101
]
]

private def c2_LL_2_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 12071438955044453752, Int.ofNat 20237317097466226799, Int.negSucc 9396200831191027810, Int.negSucc 5481835822789044148, Int.ofNat 19528519100293128068, Int.negSucc 27599302112537127827, Int.ofNat 27145391116241402483, Int.negSucc 19884583635732513773,
    Int.ofNat 10480373007135326607, Int.negSucc 3248750242293181672, Int.negSucc 230230714831101449, Int.ofNat 921588717772731786, Int.negSucc 536930502292376984, Int.ofNat 139523377316816496, Int.ofNat 19118511492047285, Int.negSucc 32906304216878518,
    Int.ofNat 5889816106373162, Int.ofNat 12100324696171098, Int.negSucc 8858023524095972, Int.negSucc 2157581311953676, Int.ofNat 5070132628839542, Int.negSucc 655001292970853, Int.negSucc 1947879051825473, Int.ofNat 652707906069155,
    Int.ofNat 613993081222654, Int.negSucc 278502044331867, Int.negSucc 188499804357845, Int.ofNat 80024477055309, Int.ofNat 66759900995528, Int.negSucc 19040480453617, Int.negSucc 25273323623873, Int.ofNat 3736516916277,
    Int.ofNat 5595446517791, Int.ofNat 3543209297960, Int.ofNat 3133338005581, Int.negSucc 6698697402700, Int.negSucc 4756170263810, Int.ofNat 5747981463695, Int.ofNat 3335546731578, Int.negSucc 3326207761148,
    Int.negSucc 1696419357193, Int.ofNat 1441927627634, Int.ofNat 754910641544, Int.negSucc 446717529338, Int.negSucc 365804490590, Int.ofNat 12326429161, Int.ofNat 212096227877, Int.ofNat 161201251784,
    Int.negSucc 120476847721, Int.negSucc 220313123489, Int.ofNat 33489628025, Int.ofNat 215427318910, Int.ofNat 57243090410, Int.negSucc 148650477536, Int.negSucc 126723665021, Int.ofNat 20615244516,
    Int.ofNat 113521930107, Int.ofNat 95282593782, Int.ofNat 6510954702, Int.negSucc 57410205854, Int.negSucc 58794955327, Int.negSucc 31307819638, Int.negSucc 4028067180, Int.ofNat 10372052157,
    Int.ofNat 12162583772, Int.ofNat 8897242021, Int.ofNat 5049627052, Int.ofNat 2373204982, Int.ofNat 974026504, Int.ofNat 348731300, Int.ofNat 112032574, Int.ofNat 32309315,
    Int.ofNat 8366767, Int.ofNat 1981404, Int.ofNat 412255, Int.ofNat 77500, Int.ofNat 11451, Int.ofNat 1116, Int.negSucc 120, Int.negSucc 97
],
  [
    Int.negSucc 12799476518469091829, Int.ofNat 27081085324083228651, Int.negSucc 30683202840129929949, Int.ofNat 34105507377997357595, Int.negSucc 34492823215452257253, Int.ofNat 30036714843755832828, Int.negSucc 21374547626739378898, Int.ofNat 11449114108363862648,
    Int.negSucc 3619647963919130153, Int.negSucc 457176372807740528, Int.ofNat 1389187668550943221, Int.negSucc 882699378689448560, Int.ofNat 269906664527864101, Int.ofNat 12520486694757844, Int.negSucc 57709246780549083, Int.ofNat 24758874554917454,
    Int.ofNat 9089381737287695, Int.negSucc 17878907005495220, Int.ofNat 5257680579568316, Int.ofNat 6636092144370761, Int.negSucc 5255389100726954, Int.negSucc 1224394856661503, Int.ofNat 2547449463939104, Int.negSucc 60718239852495,
    Int.negSucc 935357513168707, Int.ofNat 124624015687296, Int.ofNat 303366984429016, Int.negSucc 41621231176839, Int.negSucc 92043387538036, Int.negSucc 4440081078658, Int.ofNat 26932205357074, Int.ofNat 12799706880280,
    Int.negSucc 8812357283304, Int.negSucc 4288584180495, Int.ofNat 3957410191122, Int.negSucc 3454523050967, Int.negSucc 2135641285032, Int.ofNat 5240645265978, Int.ofNat 1082516780133, Int.negSucc 3754493404814,
    Int.negSucc 526578265665, Int.ofNat 1960244755425, Int.ofNat 334797210158, Int.negSucc 825787625201, Int.negSucc 295540361118, Int.ofNat 254076872210, Int.ofNat 262740458596, Int.ofNat 9835711484,
    Int.negSucc 192902473965, Int.negSucc 125188410177, Int.ofNat 91411945265, Int.ofNat 160670783350, Int.ofNat 26549258487, Int.negSucc 128966833518, Int.negSucc 125488054093, Int.ofNat 27649815569,
    Int.ofNat 131133342163, Int.ofNat 84201857502, Int.negSucc 8588370099, Int.negSucc 57983562542, Int.negSucc 57687247923, Int.negSucc 27939270699, Int.negSucc 610229804, Int.ofNat 11031954445,
    Int.ofNat 12086907693, Int.ofNat 8442734362, Int.ofNat 4607907047, Int.ofNat 2138755859, Int.ofNat 849020031, Int.ofNat 299881501, Int.ofNat 94301034, Int.ofNat 26482781,
    Int.ofNat 6817883, Int.ofNat 1540732, Int.ofNat 323097, Int.ofNat 55835, Int.ofNat 8205, Int.ofNat 509, Int.negSucc 153, Int.negSucc 94
],
  [
    Int.ofNat 18507100399013312591, Int.negSucc 36630630746675360780, Int.ofNat 35122890802416922909, Int.negSucc 31674736607908033658, Int.ofNat 25706767567165575643, Int.negSucc 17665415389264145087, Int.ofNat 9241073058705144261, Int.negSucc 2584678737120027303,
    Int.negSucc 1007307554613034035, Int.ofNat 1811670892163442589, Int.negSucc 1177534644109153789, Int.ofNat 391315004389399223, Int.ofNat 8242604854986439, Int.negSucc 86636288815960621, Int.ofNat 48168210541559348, Int.negSucc 450820997336508,
    Int.negSucc 23634174030966834, Int.ofNat 17218221660435346, Int.ofNat 2531719134781354, Int.negSucc 10446041806309421, Int.ofNat 3274296432524506, Int.ofNat 3613571922526864, Int.negSucc 2450448991018623, Int.negSucc 870657275865093,
    Int.ofNat 1068315598464328, Int.ofNat 185294538654290, Int.negSucc 373248216274478, Int.negSucc 58792179738940, Int.ofNat 116638570546128, Int.ofNat 25054921516666, Int.negSucc 29901846835670, Int.negSucc 11507399020027,
    Int.ofNat 2343004829199, Int.ofNat 9304183293658, Int.ofNat 3746781334525, Int.negSucc 8946365860660, Int.negSucc 3083799051589, Int.ofNat 6547414076457, Int.ofNat 1460940946335, Int.negSucc 3558864593617,
    Int.negSucc 480687748040, Int.ofNat 1517428514050, Int.ofNat 146748550044, Int.negSucc 516565894259, Int.negSucc 113641778501, Int.ofNat 96158212727, Int.ofNat 135863785267, Int.ofNat 85956491074,
    Int.negSucc 125301429162, Int.negSucc 174888536778, Int.ofNat 72129229646, Int.ofNat 209782008078, Int.ofNat 13383496926, Int.negSucc 179817286703, Int.negSucc 101738135254, Int.ofNat 66279557045,
    Int.ofNat 121118578201, Int.ofNat 71983714027, Int.negSucc 14287484379, Int.negSucc 65107434396, Int.negSucc 54463225771, Int.negSucc 22603316373, Int.ofNat 1484472052, Int.ofNat 12163258802,
    Int.ofNat 11818581509, Int.ofNat 7836762462, Int.ofNat 4201548552, Int.ofNat 1868482402, Int.ofNat 731872135, Int.ofNat 251573129, Int.ofNat 76885131, Int.ofNat 21460751,
    Int.ofNat 5241457, Int.ofNat 1203142, Int.ofNat 231079, Int.ofNat 41004, Int.ofNat 4868, Int.ofNat 191, Int.negSucc 193, Int.negSucc 81
],
  [
    Int.negSucc 11673810864048457860, Int.ofNat 22470624790984120892, Int.negSucc 19847188494861065720, Int.ofNat 15613635299668534322, Int.negSucc 10283023399537060795, Int.ofNat 4867541143810506416, Int.negSucc 605680020794864978, Int.negSucc 1664074996525476866,
    Int.ofNat 2006722856922398414, Int.negSucc 1273354498897334822, Int.ofNat 433681716572181432, Int.ofNat 19329035277603052, Int.negSucc 116575217801608241, Int.ofNat 70853566064842387, Int.negSucc 12048428052479567, Int.negSucc 24725755474964140,
    Int.ofNat 29441947921639503, Int.negSucc 7869085407319758, Int.negSucc 12142445686823709, Int.ofNat 10927910156242955, Int.ofNat 1129039846035132, Int.negSucc 5519134316999506, Int.ofNat 1231059937321369, Int.ofNat 1934123231970883,
    Int.negSucc 843921363575733, Int.negSucc 577068806552665, Int.ofNat 333695554913395, Int.ofNat 179620302628160, Int.negSucc 98358938710167, Int.negSucc 71298926084766, Int.ofNat 22751821161133, Int.ofNat 30260941113054,
    Int.negSucc 2678006939576, Int.negSucc 6485931468496, Int.negSucc 2364372892565, Int.negSucc 4746305908907, Int.ofNat 2858457665075, Int.ofNat 6488169531554, Int.negSucc 1862092559285, Int.negSucc 4399546213487,
    Int.ofNat 796618361838, Int.ofNat 2221153700363, Int.negSucc 120426353970, Int.negSucc 939822845959, Int.negSucc 198183046931, Int.ofNat 330485261070, Int.ofNat 294056635467, Int.negSucc 53599545235,
    Int.negSucc 270358898350, Int.negSucc 79873147892, Int.ofNat 183137334477, Int.ofNat 143470906846, Int.negSucc 56566016828, Int.negSucc 144642221609, Int.negSucc 77140278788, Int.ofNat 63883594277,
    Int.ofNat 132736016608, Int.ofNat 61759677844, Int.negSucc 33401758482, Int.negSucc 64434201421, Int.negSucc 50220650263, Int.negSucc 19069334276, Int.ofNat 5074039478, Int.ofNat 12657451039,
    Int.ofNat 11363640885, Int.ofNat 7293685188, Int.ofNat 3697153597, Int.ofNat 1625007741, Int.ofNat 613277388, Int.ofNat 205117803, Int.ofNat 62042393, Int.ofNat 16374363,
    Int.ofNat 4076941, Int.ofNat 852248, Int.ofNat 170994, Int.ofNat 25566, Int.ofNat 3056, Int.negSucc 156, Int.negSucc 181, Int.negSucc 74
],
  [
    Int.ofNat 3801883194850304612, Int.negSucc 7036761375233373486, Int.ofNat 5446463133707511306, Int.negSucc 3174573854037232477, Int.ofNat 779658025625044749, Int.ofNat 1091132304433674797, Int.negSucc 1969921849695159545, Int.ofNat 1830425941018391644,
    Int.negSucc 1101704296068445908, Int.ofNat 360233741623294488, Int.ofNat 50871249882894420, Int.negSucc 140812316105671848, Int.ofNat 87785548067678233, Int.negSucc 20842296788452834, Int.negSucc 24012797337228833, Int.ofNat 39144679068324634,
    Int.negSucc 21405401169588688, Int.negSucc 8292757867729813, Int.ofNat 18631044043509472, Int.negSucc 6004121814287168, Int.negSucc 6651533020206729, Int.ofNat 5513146253509946, Int.ofNat 1096896344786249, Int.negSucc 2571189804445805,
    Int.ofNat 117265360054349, Int.ofNat 933280508463064, Int.negSucc 138827215811517, Int.negSucc 308762337325321, Int.ofNat 42368163387735, Int.ofNat 96550503144135, Int.ofNat 3933788078390, Int.negSucc 29451029131017,
    Int.negSucc 11718165206886, Int.ofNat 11998427463842, Int.ofNat 5851522192513, Int.negSucc 7620333196530, Int.negSucc 459627870597, Int.ofNat 4874377845718, Int.negSucc 1426268055592, Int.negSucc 2543815046377,
    Int.ofNat 1324491547836, Int.ofNat 1125846156748, Int.negSucc 737019986556, Int.negSucc 478730517046, Int.ofNat 260778503840, Int.ofNat 200914851927, Int.ofNat 2355582949, Int.negSucc 44724706156,
    Int.negSucc 103321848164, Int.negSucc 72880723078, Int.ofNat 103247111646, Int.ofNat 160214202030, Int.negSucc 37419519959, Int.negSucc 188349178483, Int.negSucc 62730699737, Int.ofNat 112304432262,
    Int.ofNat 119977518320, Int.ofNat 38069615361, Int.negSucc 36855938876, Int.negSucc 68206089989, Int.negSucc 46481232299, Int.negSucc 12341030546, Int.ofNat 6987631806, Int.ofNat 13212082875,
    Int.ofNat 10927728671, Int.ofNat 6515794035, Int.ofNat 3267777004, Int.ofNat 1363818546, Int.ofNat 503043267, Int.ofNat 165036784, Int.ofNat 47201877, Int.ofNat 12690598,
    Int.ofNat 2863178, Int.ofNat 631834, Int.ofNat 107785, Int.ofNat 17260, Int.ofNat 1122, Int.negSucc 238, Int.negSucc 185, Int.negSucc 58
],
  [
    Int.negSucc 11262169296585425, Int.negSucc 163854576009639348, Int.ofNat 648510605045329583, Int.negSucc 1228799271479605518, Int.ofNat 1642395767388848977, Int.negSucc 1683227468235453001, Int.ofNat 1321090866312353195, Int.negSucc 734771535475337072,
    Int.ofNat 200457896395954962, Int.ofNat 95090506516730441, Int.negSucc 153400518292585138, Int.ofNat 94848767833064381, Int.negSucc 23213531097946658, Int.negSucc 26333548483627332, Int.ofNat 47563827736311601, Int.negSucc 34401261545924443,
    Int.negSucc 794323658005141, Int.ofNat 23796591278824456, Int.negSucc 16146091466086187, Int.negSucc 3827622809448887, Int.ofNat 10317571306213262, Int.negSucc 2573480902374441, Int.negSucc 3705548728652634, Int.ofNat 2178785507921780,
    Int.ofNat 959053611608404, Int.negSucc 987176148416038, Int.negSucc 230712595681902, Int.ofNat 356812497005455, Int.ofNat 74478419840141, Int.negSucc 118261379447008, Int.negSucc 31831188672885, Int.ofNat 33437678523538,
    Int.ofNat 16738607156436, Int.negSucc 2163743012551, Int.negSucc 11458750014934, Int.negSucc 6924242722866, Int.ofNat 7866953093912, Int.ofNat 6545751042061, Int.negSucc 4377874742823, Int.negSucc 3815955143910,
    Int.ofNat 1839253935439, Int.ofNat 1735416616075, Int.negSucc 485925965525, Int.negSucc 694081166299, Int.negSucc 83092627751, Int.ofNat 260459707479, Int.ofNat 274648265652, Int.negSucc 72236687210,
    Int.negSucc 305437734485, Int.negSucc 34526700249, Int.ofNat 257292943954, Int.ofNat 110181855562, Int.negSucc 148310215926, Int.negSucc 146200668635, Int.negSucc 5152249516, Int.ofNat 99203624310,
    Int.ofNat 116264723203, Int.ofNat 30757764326, Int.negSucc 56411286094, Int.negSucc 66307032817, Int.negSucc 38537736331, Int.negSucc 8871913041, Int.ofNat 10046014041, Int.ofNat 13420012257,
    Int.ofNat 10056221639, Int.ofNat 5903203698, Int.ofNat 2757251572, Int.ofNat 1132950692, Int.ofNat 404120045, Int.ofNat 125881857, Int.ofNat 36469435, Int.ofNat 8862015,
    Int.ofNat 2122094, Int.ofNat 397808, Int.ofNat 74608, Int.ofNat 8432, Int.ofNat 425, Int.negSucc 367, Int.negSucc 148, Int.negSucc 49
],
  [
    Int.negSucc 626833456703404158, Int.ofNat 1261871386775315714, Int.negSucc 1261817467909871639, Int.ofNat 1194372745078287162, Int.negSucc 1005567894151336209, Int.ofNat 693171467760996575, Int.negSucc 328257226623459660, Int.ofNat 24198410120291099,
    Int.ofNat 135304963775857101, Int.negSucc 149954241587972753, Int.ofNat 86464387088665537, Int.negSucc 13725221319536753, Int.negSucc 36982989964672919, Int.ofNat 57967988854296724, Int.negSucc 44560142300849102, Int.ofNat 5598001027525416,
    Int.ofNat 27140753738173812, Int.negSucc 26695131728524315, Int.ofNat 2547800897885410, Int.ofNat 13613670683579099, Int.negSucc 8627667708144332, Int.negSucc 2722552755077013, Int.ofNat 5015506515607246, Int.negSucc 445048083370456,
    Int.negSucc 1926305021243618, Int.ofNat 564438040862883, Int.ofNat 623787462946421, Int.negSucc 253886998795194, Int.negSucc 208776088918661, Int.ofNat 77612520382751, Int.ofNat 83109129797777, Int.negSucc 16246938945614,
    Int.negSucc 32462150520455, Int.ofNat 1570286310752, Int.ofNat 6638447455807, Int.ofNat 304380555419, Int.ofNat 3588035983168, Int.negSucc 103761279632, Int.negSucc 4875328198809, Int.negSucc 119761061251,
    Int.ofNat 3233992921089, Int.ofNat 264530911966, Int.negSucc 1601599240834, Int.negSucc 338066379887, Int.ofNat 619316977651, Int.ofNat 319067525026, Int.negSucc 138231366030, Int.negSucc 223612154483,
    Int.negSucc 63696686377, Int.ofNat 88925646749, Int.ofNat 120890781321, Int.ofNat 51821347707, Int.negSucc 88435946329, Int.negSucc 154228683303, Int.negSucc 9851139760, Int.ofNat 144432184352,
    Int.ofNat 104755507695, Int.negSucc 3606228300, Int.negSucc 57431582280, Int.negSucc 63886623526, Int.negSucc 34520690718, Int.negSucc 1746156528, Int.ofNat 11582934692, Int.ofNat 13139743433,
    Int.ofNat 9439921402, Int.ofNat 5037890151, Int.ofNat 2337144597, Int.ofNat 910264962, Int.ofNat 310942329, Int.ofNat 97006588, Int.ofNat 25430752, Int.ofNat 6560856,
    Int.ofNat 1329897, Int.ofNat 278409, Int.ofNat 39149, Int.ofNat 4903, Int.negSucc 398, Int.negSucc 318, Int.negSucc 134, Int.negSucc 34
],
  [
    Int.ofNat 277779567639414061, Int.negSucc 532326331902273214, Int.ofNat 460883221115201371, Int.negSucc 340957352428370424, Int.ofNat 184832306957847787, Int.negSucc 24466391562735014, Int.negSucc 96094535340878519, Int.ofNat 143718454993188136,
    Int.negSucc 118294522413241500, Int.ofNat 52066308997958274, Int.ofNat 15059788483898472, Int.negSucc 58553491449835722, Int.ofNat 69989203335004627, Int.negSucc 48553755590341785, Int.ofNat 5085288832136516, Int.ofNat 32159791418444294,
    Int.negSucc 35966900906002591, Int.ofNat 9662758886601394, Int.ofNat 15111677630775157, Int.negSucc 15554261403254773, Int.ofNat 794023559403449, Int.ofNat 7394131103254563, Int.negSucc 3479169490421221, Int.negSucc 2040919037920111,
    Int.ofNat 2050571992383300, Int.ofNat 340634030198818, Int.negSucc 845135422509581, Int.negSucc 24957696773254, Int.ofNat 299608610369382, Int.ofNat 7661533610590, Int.negSucc 97256636868236, Int.negSucc 16886787623851,
    Int.ofNat 32483883732893, Int.ofNat 15783812794706, Int.negSucc 14484339479811, Int.negSucc 9530320325770, Int.ofNat 8139228063850, Int.ofNat 4121501065507, Int.negSucc 4207248045815, Int.negSucc 1208076797301,
    Int.ofNat 1739273580139, Int.ofNat 147072318407, Int.negSucc 530702253302, Int.ofNat 52411518183, Int.ofNat 42721149779, Int.negSucc 14811508605, Int.ofNat 151484085742, Int.negSucc 17668639029,
    Int.negSucc 237967336647, Int.negSucc 2015107694, Int.ofNat 263248037961, Int.ofNat 61571987663, Int.negSucc 215896496393, Int.negSucc 125667056353, Int.ofNat 79463829953, Int.ofNat 124823206484,
    Int.ofNat 77166617585, Int.negSucc 6600049225, Int.negSucc 71507771899, Int.negSucc 61166398084, Int.negSucc 23476137207, Int.ofNat 1427629099, Int.ofNat 13366704752, Int.ofNat 12984054743,
    Int.ofNat 8235755442, Int.ofNat 4394503077, Int.ofNat 1882468616, Int.ofNat 711420510, Int.ofNat 239107724, Int.ofNat 67905084, Int.ofNat 18798788, Int.ofNat 4094843,
    Int.ofNat 935831, Int.ofNat 149438, Int.ofNat 24661, Int.ofNat 1009, Int.negSucc 472, Int.negSucc 325, Int.negSucc 96, Int.negSucc 27
]
]

private def c2_LL_2_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 9795997304563186, Int.ofNat 9571307510098348, Int.ofNat 18020580780793305, Int.negSucc 55325896525180181, Int.ofNat 89055258461012216, Int.negSucc 103547768695166569, Int.ofNat 87979474290705256, Int.negSucc 44133197200618364,
    Int.negSucc 12244968431334918, Int.ofNat 59596786755327106, Int.negSucc 81889874055321668, Int.ofNat 73682013956481399, Int.negSucc 39185098896646022, Int.negSucc 7270697301771910, Int.ofNat 41533175917079573, Int.negSucc 42611277757038510,
    Int.ofNat 13578128090037955, Int.ofNat 16706281232210201, Int.negSucc 22013184492328952, Int.ofNat 5636964171051617, Int.ofNat 8636048808746476, Int.negSucc 7500156374440503, Int.negSucc 726929155651873, Int.ofNat 3697800538376265,
    Int.negSucc 883316372646168, Int.negSucc 1290576791504596, Int.ofNat 604068245654554, Int.ofNat 405386096902676, Int.negSucc 261356228181658, Int.negSucc 136425431036509, Int.ofNat 94769707625799, Int.ofNat 52575000926970,
    Int.negSucc 24633879127234, Int.negSucc 23746475487773, Int.negSucc 2732519101284, Int.ofNat 12119650488445, Int.ofNat 9235852635586, Int.negSucc 5992142441467, Int.negSucc 7295461289659, Int.ofNat 2415066247882,
    Int.ofNat 4000927813969, Int.negSucc 566205557196, Int.negSucc 1779402419668, Int.negSucc 199752429726, Int.ofNat 663211662286, Int.ofNat 414162707946, Int.negSucc 169426966999, Int.negSucc 390143435062,
    Int.negSucc 41303585936, Int.ofNat 269048402639, Int.ofNat 125636440077, Int.negSucc 103246431632, Int.negSucc 129974187159, Int.negSucc 66321395453, Int.ofNat 51651956416, Int.ofNat 145233166161,
    Int.ofNat 71938051601, Int.negSucc 44971614774, Int.negSucc 70899005435, Int.negSucc 50953567660, Int.negSucc 19426781411, Int.ofNat 7443360375, Int.ofNat 14365784462, Int.ofNat 11830393617,
    Int.ofNat 7467310735, Int.ofNat 3562149424, Int.ofNat 1506041970, Int.ofNat 546207027, Int.ofNat 169063390, Int.ofNat 50105195, Int.ofNat 11719136, Int.ofNat 2889740,
    Int.ofNat 505072, Int.ofNat 97212, Int.ofNat 8954, Int.ofNat 107, Int.negSucc 675, Int.negSucc 237, Int.negSucc 79, Int.negSucc 17
],
  [
    Int.negSucc 17275788487798691, Int.ofNat 33924730700804155, Int.negSucc 30998205558011548, Int.ofNat 23033529962020689, Int.negSucc 7015439347218853, Int.negSucc 17999979722049191, Int.ofNat 48441358276663827, Int.negSucc 75752129869868788,
    Int.ofNat 89290370208682387, Int.negSucc 81596168572876598, Int.ofNat 52491215242936381, Int.negSucc 10052273488310952, Int.negSucc 30825336846138200, Int.ofNat 52343074319048510, Int.negSucc 43208044358401236, Int.ofNat 10371305576764553,
    Int.ofNat 20935727702847485, Int.negSucc 27265254920330118, Int.ofNat 9605070015562725, Int.ofNat 9295592957645254, Int.negSucc 11572370666599127, Int.ofNat 1743385765841037, Int.ofNat 4912110069085154, Int.negSucc 2933428613129429,
    Int.negSucc 1136611308477052, Int.ofNat 1585474250670777, Int.ofNat 86625522679001, Int.negSucc 635556703393723, Int.ofNat 39541365718367, Int.ofNat 238872845285028, Int.negSucc 13272853159693, Int.negSucc 92595620605655,
    Int.negSucc 1596784322540, Int.ofNat 32457180516361, Int.ofNat 2396223486371, Int.negSucc 6482954111995, Int.negSucc 752338042194, Int.negSucc 2257225941968, Int.ofNat 10476035550, Int.ofNat 3315811727539,
    Int.ofNat 179600360599, Int.negSucc 2194027203650, Int.negSucc 236126408662, Int.ofNat 1066478196776, Int.ofNat 214631805268, Int.negSucc 390621704732, Int.negSucc 115433449312, Int.ofNat 79198334414,
    Int.negSucc 22331047929, Int.ofNat 18984497369, Int.ofNat 149726522253, Int.negSucc 93647585, Int.negSucc 212697120971, Int.negSucc 77297193077, Int.ofNat 149503163910, Int.ofNat 129707727311,
    Int.ofNat 19387522682, Int.negSucc 44351705250, Int.negSucc 72964867417, Int.negSucc 47871137101, Int.negSucc 7418977228, Int.ofNat 10111446741, Int.ofNat 14396266662, Int.ofNat 11291700690,
    Int.ofNat 6133149317, Int.ofNat 2942742503, Int.ofNat 1155477658, Int.ofNat 392856230, Int.ofNat 124472734, Int.ofNat 31340136, Int.ofNat 8281744, Int.ofNat 1558627,
    Int.ofNat 334147, Int.ofNat 40356, Int.ofNat 4467, Int.negSucc 1069, Int.negSucc 519, Int.negSucc 206, Int.negSucc 49, Int.negSucc 13
],
  [
    Int.negSucc 35145354048782069, Int.ofNat 71469561272361135, Int.negSucc 74847829459633945, Int.ofNat 79753206750279439, Int.negSucc 84579809449684563, Int.ofNat 86402938399204378, Int.negSucc 81276441033925368, Int.ofNat 65611041083257336,
    Int.negSucc 38485228217628622, Int.ofNat 3586111688025385, Int.ofNat 30585551139590026, Int.negSucc 52921595843516804, Int.ofNat 54031573922719360, Int.negSucc 32176343596919952, Int.negSucc 2002101191676260, Int.ofNat 28194686731098078,
    Int.negSucc 30055419525622960, Int.ofNat 10233028738751756, Int.ofNat 10829840116560033, Int.negSucc 15078965598415879, Int.ofNat 4352616153006166, Int.ofNat 5592302476132157, Int.negSucc 5309722584668107, Int.negSucc 245463497328943,
    Int.ofNat 2575308244888799, Int.negSucc 762255722563763, Int.negSucc 886889385959101, Int.ofNat 503804291195936, Int.ofNat 270588122081132, Int.negSucc 216214911769334, Int.negSucc 93594939635413, Int.ofNat 77287557707910,
    Int.ofNat 44013297489923, Int.negSucc 28286675301863, Int.negSucc 24405156587089, Int.ofNat 12582326232923, Int.ofNat 12693702439181, Int.negSucc 5944200717215, Int.negSucc 5554690413357, Int.ofNat 2314000143689,
    Int.ofNat 1963196587569, Int.negSucc 522375190048, Int.negSucc 545742690030, Int.negSucc 173054943667, Int.ofNat 104503934931, Int.ofNat 380400592480, Int.ofNat 19059449784, Int.negSucc 410463728914,
    Int.negSucc 73522614265, Int.ofNat 362357708871, Int.ofNat 120601373320, Int.negSucc 244674619650, Int.negSucc 149246414047, Int.ofNat 59723784317, Int.ofNat 109379418593, Int.ofNat 103297915981,
    Int.ofNat 22821762574, Int.negSucc 73972570632, Int.negSucc 72081204168, Int.negSucc 31165618748, Int.negSucc 3489934227, Int.ofNat 13506475161, Int.ofNat 14740255935, Int.ofNat 9519363255,
    Int.ofNat 5283902636, Int.ofNat 2259800439, Int.ofNat 852167945, Int.ofNat 288461348, Int.ofNat 78568715, Int.ofNat 22154176, Int.ofNat 4460480, Int.ofNat 1041902,
    Int.ofNat 145411, Int.ofNat 23061, Int.negSucc 611, Int.negSucc 935, Int.negSucc 492, Int.negSucc 131, Int.negSucc 38, Int.negSucc 7
],
  [
    Int.ofNat 29533194835617107, Int.negSucc 57704886259411639, Int.ofNat 53435230812371854, Int.negSucc 45773360126198463, Int.ofNat 34071815159591865, Int.negSucc 17936134440110625, Int.negSucc 2149468293390106, Int.ofNat 24020379620817672,
    Int.negSucc 43466654724715412, Int.ofNat 54809876309449369, Int.negSucc 52878622126600441, Int.ofNat 35861299898438529, Int.negSucc 8001563198579284, Int.negSucc 19886906106551553, Int.ofNat 34291609632911690, Int.negSucc 27548838602372551,
    Int.ofNat 5603245955502471, Int.ofNat 14239139349888367, Int.negSucc 17457639391025099, Int.ofNat 5700664504896272, Int.ofNat 6307000906518443, Int.negSucc 7531584715439370, Int.ofNat 1051876972679188, Int.ofNat 3315750366949080,
    Int.negSucc 1991761195122781, Int.negSucc 791245445774587, Int.ofNat 1135992577231207, Int.ofNat 52644589031323, Int.negSucc 481313415882999, Int.ofNat 50920751029462, Int.ofNat 184193509628744, Int.negSucc 26941286845438,
    Int.negSucc 70402261228243, Int.negSucc 459059139871, Int.ofNat 28582651416506, Int.ofNat 11754408344728, Int.negSucc 12109975660573, Int.negSucc 11346098448770, Int.ofNat 4745347766335, Int.ofNat 7148822503998,
    Int.negSucc 1333882269002, Int.negSucc 3562771585008, Int.negSucc 69663017156, Int.ofNat 1494822973441, Int.ofNat 482477186318, Int.negSucc 510292684624, Int.negSucc 467165550447, Int.ofNat 93786270929,
    Int.ofNat 295725187174, Int.ofNat 57129821485, Int.negSucc 82015702213, Int.negSucc 72898523324, Int.negSucc 105957337400, Int.negSucc 1283969485, Int.ofNat 168442131878, Int.ofNat 103889418872,
    Int.negSucc 41372798409, Int.negSucc 72908549561, Int.negSucc 58730579440, Int.negSucc 27795215303, Int.ofNat 6252361017, Int.ofNat 15448619092, Int.ofNat 13104519979, Int.ofNat 8652245494,
    Int.ofNat 4074135158, Int.ofNat 1724388323, Int.ofNat 623690726, Int.ofNat 185012893, Int.ofNat 55495442, Int.ofNat 11941702, Int.ofNat 3002725, Int.ofNat 460720,
    Int.ofNat 87553, Int.ofNat 4243, Int.negSucc 1085, Int.negSucc 1060, Int.negSucc 319, Int.negSucc 103, Int.negSucc 20, Int.negSucc 5
],
  [
    Int.ofNat 12896868284797085, Int.negSucc 26995062099857027, Int.ofNat 30444982064419985, Int.negSucc 35677227456988168, Int.ofNat 41780423981874903, Int.negSucc 47314588081080816, Int.ofNat 50259056677372936, Int.negSucc 48289055657352186,
    Int.ofNat 39442563472480525, Int.negSucc 23268388634854310, Int.ofNat 1995132883483443, Int.ofNat 18994245849153878, Int.negSucc 32316769050477486, Int.ofNat 31845250650610414, Int.negSucc 17139693350140146, Int.negSucc 3930081438116700,
    Int.ofNat 18427773045180235, Int.negSucc 17516559238139702, Int.ofNat 4499582821387206, Int.ofNat 7735962779093899, Int.negSucc 9188426777081215, Int.ofNat 2040499756591243, Int.ofNat 3900723243507418, Int.negSucc 3313218097127975,
    Int.negSucc 358099538609857, Int.ofNat 1762372602788219, Int.negSucc 459301789356187, Int.negSucc 653619305880967, Int.ofNat 353057074737969, Int.ofNat 217220853557044, Int.negSucc 176651261636679, Int.negSucc 77159530439693,
    Int.ofNat 73283855425163, Int.ofNat 29374550220605, Int.negSucc 22972691111830, Int.negSucc 10888520169371, Int.ofNat 2469087445828, Int.ofNat 3871260709722, Int.ofNat 3139065058245, Int.negSucc 1359536829975,
    Int.negSucc 3084577344170, Int.ofNat 422769613692, Int.ofNat 1837563807927, Int.negSucc 87516076289, Int.negSucc 860922560819, Int.ofNat 45729106086, Int.ofNat 341158630209, Int.negSucc 133904438544,
    Int.negSucc 133144777420, Int.ofNat 237381568453, Int.ofNat 93941268166, Int.negSucc 271207882911, Int.negSucc 128927275613, Int.ofNat 170212986018, Int.ofNat 143111339615, Int.ofNat 26065701546,
    Int.negSucc 33374302783, Int.negSucc 79810569395, Int.negSucc 58212304780, Int.negSucc 9449838883, Int.ofNat 9910432265, Int.ofNat 15496457106, Int.ofNat 12746383677, Int.ofNat 6740315238,
    Int.ofNat 3249640056, Int.ofNat 1257410335, Int.ofNat 409708313, Int.ofNat 130407780, Int.ofNat 30065922, Int.ofNat 8078780, Int.ofNat 1331953, Int.ofNat 285449,
    Int.ofNat 24646, Int.ofNat 884, Int.negSucc 2004, Int.negSucc 713, Int.negSucc 260, Int.negSucc 55, Int.negSucc 15, Int.negSucc 2
],
  [
    Int.negSucc 18755923498000758, Int.ofNat 37075033044626112, Int.negSucc 35636581762640474, Int.ofNat 32824673586573637, Int.negSucc 28117045961058731, Int.ofNat 20995028930531206, Int.negSucc 11226060338853314, Int.negSucc 773196933800822,
    Int.ofNat 13561172068653683, Int.negSucc 24536896212434183, Int.ofNat 30355891006103825, Int.negSucc 28123894513213855, Int.ofNat 17213729169681375, Int.negSucc 831907994549482, Int.negSucc 14084852407770665, Int.ofNat 19944346107399699,
    Int.negSucc 13700723531537380, Int.ofNat 365907859888657, Int.ofNat 9795418745928166, Int.negSucc 9729246831142617, Int.ofNat 1958783364675959, Int.ofNat 4604976081399387, Int.negSucc 4393843557546857, Int.ofNat 113036903926448,
    Int.ofNat 2302541591259795, Int.negSucc 1148900945658614, Int.negSucc 658741536892727, Int.ofNat 763698862771990, Int.ofNat 88239569466047, Int.negSucc 353023648940236, Int.ofNat 14466340107352, Int.ofNat 148986884620646,
    Int.negSucc 14863575645780, Int.negSucc 65382680106926, Int.ofNat 8747772309873, Int.ofNat 29562685099121, Int.negSucc 4825741884497, Int.negSucc 12581415239352, Int.ofNat 1921640421474, Int.ofNat 4665368936975,
    Int.negSucc 170614794390, Int.negSucc 1431796614912, Int.negSucc 540571835055, Int.ofNat 322547127432, Int.ofNat 691223386266, Int.ofNat 5492929542, Int.negSucc 634892627334, Int.negSucc 102524897803,
    Int.ofNat 504038809850, Int.ofNat 140666593502, Int.negSucc 315773370763, Int.negSucc 146584649332, Int.ofNat 76779297561, Int.ofNat 89207986679, Int.ofNat 113710729682, Int.ofNat 45069501751,
    Int.negSucc 81708253080, Int.negSucc 81702798176, Int.negSucc 33123351976, Int.negSucc 5438615402, Int.ofNat 14556348439, Int.ofNat 16456896835, Int.ofNat 10159461528, Int.ofNat 5685602356,
    Int.ofNat 2360859737, Int.ofNat 853754329, Int.ofNat 287728973, Int.ofNat 71424590, Int.ofNat 20407198, Int.ofNat 3578224, Int.ofNat 841000, Int.ofNat 91448,
    Int.ofNat 11200, Int.negSucc 3103, Int.negSucc 1434, Int.negSucc 610, Int.negSucc 142, Int.negSucc 41, Int.negSucc 7, Int.negSucc 2
],
  [
    Int.negSucc 3610603245625879, Int.ofNat 7854518131738654, Int.negSucc 9717730291890747, Int.ofNat 12659133519053660, Int.negSucc 16371223470147946, Int.ofNat 20293389528873706, Int.negSucc 23566993437907304, Int.ofNat 25048198336151761,
    Int.negSucc 23511352158697856, Int.ofNat 18076454490691303, Int.negSucc 8831770991320541, Int.negSucc 2570895843425696, Int.ofNat 12850671467786052, Int.negSucc 17994697953509767, Int.ofNat 15332931587475553, Int.negSucc 5807753028674316,
    Int.negSucc 5322552445634910, Int.ofNat 11196643772576154, Int.negSucc 8436557808635481, Int.ofNat 403865654161809, Int.ofNat 5516746097179951, Int.negSucc 4908629702043606, Int.ofNat 230839177139382, Int.ofNat 2776575383873705,
    Int.negSucc 1791002716345088, Int.negSucc 562814760669183, Int.ofNat 1188253460181545, Int.negSucc 184362366374151, Int.negSucc 502993490194890, Int.ofNat 218149066043652, Int.ofNat 174776055964758, Int.negSucc 120716441337840,
    Int.negSucc 66379295515453, Int.ofNat 54618633939827, Int.ofNat 35797473204316, Int.negSucc 23417468914640, Int.negSucc 22779989962014, Int.ofNat 9462577104827, Int.ofNat 13332353945869, Int.negSucc 3088360708975,
    Int.negSucc 6754690311579, Int.ofNat 374273350797, Int.ofNat 2996571059682, Int.ofNat 522626138624, Int.negSucc 1170658167322, Int.negSucc 610834500740, Int.ofNat 383028542975, Int.ofNat 403783897700,
    Int.negSucc 83028255478, Int.negSucc 126180369020, Int.ofNat 8044398350, Int.negSucc 111214769230, Int.negSucc 50617093231, Int.ofNat 192574335438, Int.ofNat 129141907119, Int.negSucc 54249741811,
    Int.negSucc 78764557867, Int.negSucc 60543587687, Int.negSucc 31842533954, Int.ofNat 7910263131, Int.ofNat 17534459727, Int.ofNat 13785745999, Int.ofNat 9186036095, Int.ofNat 4119539833,
    Int.ofNat 1674230325, Int.ofNat 596235408, Int.ofNat 160453357, Int.ofNat 48559002, Int.ofNat 9023710, Int.ofNat 2291507, Int.ofNat 282501, Int.ofNat 47759,
    Int.negSucc 2985, Int.negSucc 2513, Int.negSucc 1323, Int.negSucc 342, Int.negSucc 107, Int.negSucc 18, Int.negSucc 5, Int.negSucc 1
],
  [
    Int.ofNat 8904594157831909, Int.negSucc 17689289934445453, Int.ofNat 17275612967268071, Int.negSucc 16391563078895102, Int.ofNat 14783350267217230, Int.negSucc 12149548042294694, Int.ofNat 8266003989886037, Int.negSucc 3106965559882302,
    Int.negSucc 2937924052450151, Int.ofNat 8954343506318096, Int.negSucc 13480107489120634, Int.ofNat 14882423527638690, Int.negSucc 12029354528469343, Int.ofNat 5248067625248984, Int.ofNat 3144295176770706, Int.negSucc 9337552651167682,
    Int.ofNat 10020374551686515, Int.negSucc 4917840903750858, Int.negSucc 2276051209835556, Int.ofNat 6244601988984777, Int.negSucc 4521536256679430, Int.negSucc 285341964984305, Int.ofNat 3226992028213877, Int.negSucc 2175654862901744,
    Int.negSucc 516418994179462, Int.ofNat 1548175597681273, Int.negSucc 500281354222851, Int.negSucc 592930585308252, Int.ofNat 477265588376227, Int.ofNat 132711413555845, Int.negSucc 262084177445975, Int.negSucc 5300443162094,
    Int.ofNat 116840682695927, Int.negSucc 5102744442276, Int.negSucc 46961305580738, Int.negSucc 4158421490268, Int.ofNat 18016642514408, Int.ofNat 7922715825023, Int.negSucc 6791013892225, Int.negSucc 6524964164501,
    Int.ofNat 2441929981444, Int.ofNat 3906452592511, Int.negSucc 782936492359, Int.negSucc 1943650152473, Int.ofNat 264352659516, Int.ofNat 866778182255, Int.negSucc 216417613639, Int.negSucc 383631906829,
    Int.ofNat 301310864815, Int.ofNat 212359702931, Int.negSucc 337892822178, Int.negSucc 179090722619, Int.ofNat 223526848402, Int.ofNat 158791649532, Int.ofNat 6203801523, Int.negSucc 32619206707,
    Int.negSucc 84178791812, Int.negSucc 64988997919, Int.negSucc 6049636175, Int.ofNat 12612551447, Int.ofNat 16483093489, Int.ofNat 13578239389, Int.ofNat 6659347313, Int.ofNat 3088225879,
    Int.ofNat 1160129433, Int.ofNat 341398710, Int.ofNat 109057382, Int.ofNat 21492512, Int.ofNat 5845298, Int.ofNat 780399, Int.ofNat 156998, Int.ofNat 2911,
    Int.negSucc 3490, Int.negSucc 2643, Int.negSucc 767, Int.negSucc 263, Int.negSucc 47, Int.negSucc 12, Int.negSucc 1, Int.negSucc 0
]
]

private def c2_LL_2_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 1176513853685058, Int.negSucc 2613967064106521, Int.ofNat 3391258811612470, Int.negSucc 4637183663684720, Int.ofNat 6260314572733784, Int.negSucc 8067529494079422, Int.ofNat 9753102988476104, Int.negSucc 10864576773862489,
    Int.ofNat 10870843566673475, Int.negSucc 9274918335301865, Int.ofNat 5872183853427641, Int.negSucc 1018180911835563, Int.negSucc 4166610331489765, Int.ofNat 7948022998941050, Int.negSucc 8619719083669785, Int.ofNat 5558195083403710,
    Int.negSucc 95812106092326, Int.negSucc 4725979869639725, Int.ofNat 5926594865959020, Int.negSucc 2984312592393422, Int.negSucc 1416987150243245, Int.ofNat 3551242321320442, Int.negSucc 2116278351610214, Int.negSucc 686930427585668,
    Int.ofNat 1829821953202157, Int.negSucc 741823981368352, Int.negSucc 640939342163444, Int.ofNat 725783402612488, Int.ofNat 31842921377509, Int.negSucc 388663027844852, Int.ofNat 103711232976687, Int.ofNat 163568765874617,
    Int.negSucc 82871636666328, Int.negSucc 59768440377089, Int.ofNat 43974362592115, Int.ofNat 19713467040193, Int.negSucc 18388255972703, Int.negSucc 6636811572890, Int.ofNat 5984113158557, Int.ofNat 2967683253056,
    Int.negSucc 1290502151825, Int.negSucc 1857154065768, Int.negSucc 29803743377, Int.ofNat 1338198438947, Int.ofNat 248203618673, Int.negSucc 1003476767663, Int.negSucc 224638987475, Int.ofNat 741024751734,
    Int.ofNat 185836127747, Int.negSucc 471921697988, Int.negSucc 151446802586, Int.ofNat 161334064266, Int.ofNat 81265127652, Int.ofNat 95805500551, Int.ofNat 55590202463, Int.negSucc 95383178894,
    Int.negSucc 92526979001, Int.negSucc 27073839919, Int.negSucc 2020248859, Int.ofNat 16599814573, Int.ofNat 18050408858, Int.ofNat 9925275502, Int.ofNat 5351462347, Int.ofNat 2118040909,
    Int.ofNat 688816177, Int.ofNat 231436480, Int.ofNat 48534748, Int.ofNat 14056564, Int.ofNat 1986961, Int.ofNat 450426, Int.ofNat 26811, Int.negSucc 2393,
    Int.negSucc 4807, Int.negSucc 1600, Int.negSucc 603, Int.negSucc 119, Int.negSucc 34, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 3518071823124823, Int.ofNat 6996315202752091, Int.negSucc 6848588219908770, Int.ofNat 6536958979481391, Int.negSucc 5956766514329139, Int.ofNat 4998989439112784, Int.negSucc 3552320333414716, Int.ofNat 1585394910637396,
    Int.ofNat 816162774731565, Int.negSucc 3349231271899453, Int.ofNat 5499557271702243, Int.negSucc 6584226812006602, Int.ofNat 6004532930543291, Int.negSucc 3579839887911020, Int.negSucc 90864435626826, Int.ofNat 3587927282593242,
    Int.negSucc 5198285499288303, Int.ofNat 3948242005982556, Int.negSucc 577235797133305, Int.negSucc 2629862997913774, Int.ofNat 3398702283520105, Int.negSucc 1460197691516042, Int.negSucc 1132308737438180, Int.ofNat 1996436388890493,
    Int.negSucc 780913193382571, Int.negSucc 729375353823341, Int.ofNat 928367162497195, Int.negSucc 83610082972537, Int.negSucc 482464994139864, Int.ofNat 240592919233695, Int.ofNat 167965112048496, Int.negSucc 171141289663376,
    Int.negSucc 41013250667468, Int.ofNat 96178458340533, Int.ofNat 3915416513117, Int.negSucc 50990803331596, Int.ofNat 2709021180911, Int.ofNat 25739423079377, Int.negSucc 1488472818620, Int.negSucc 12035895755734,
    Int.negSucc 300502286218, Int.ofNat 5176182394138, Int.ofNat 1081094316134, Int.negSucc 2061767908783, Int.negSucc 1079792235599, Int.ofNat 761686867774, Int.ofNat 741326352140, Int.negSucc 260193943703,
    Int.negSucc 326133639834, Int.ofNat 99028493690, Int.negSucc 34011927355, Int.negSucc 95384046140, Int.ofNat 203090744720, Int.ofNat 153240104020, Int.negSucc 86739972031, Int.negSucc 94964798533,
    Int.negSucc 52637833754, Int.negSucc 28607698712, Int.ofNat 12388000253, Int.ofNat 20829550776, Int.ofNat 13540171990, Int.ofNat 8691233186, Int.ofNat 3623579738, Int.ofNat 1319106588,
    Int.ofNat 464366886, Int.ofNat 104188086, Int.ofNat 31999715, Int.ofNat 4735838, Int.ofNat 1178812, Int.ofNat 97621, Int.ofNat 6614, Int.negSucc 7798,
    Int.negSucc 3089, Int.negSucc 1296, Int.negSucc 280, Int.negSucc 86, Int.negSucc 11, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 681015899123487, Int.ofNat 1456184281132832, Int.negSucc 1723161798879067, Int.ofNat 2159509894892319, Int.negSucc 2720859182885330, Int.ofNat 3353879877682776, Int.negSucc 3942830217451584, Int.ofNat 4341433342809650,
    Int.negSucc 4350510342891206, Int.ofNat 3784110166980513, Int.negSucc 2527973237701329, Int.ofNat 651842234788538, Int.ofNat 1494231374026538, Int.negSucc 3293441243326907, Int.ofNat 4000862269852889, Int.negSucc 3150157328418338,
    Int.ofNat 924857875390188, Int.ofNat 1623387374345150, Int.negSucc 3048464031445432, Int.ofNat 2441310485259684, Int.negSucc 300772641354786, Int.negSucc 1649615484355235, Int.ofNat 1897318453393178, Int.negSucc 515691629111366,
    Int.negSucc 911252891243126, Int.ofNat 1040278148514866, Int.negSucc 125554517588095, Int.negSucc 569005396431433, Int.ofNat 377181009495144, Int.ofNat 143598705362763, Int.negSucc 259796662376985, Int.ofNat 15704985524142,
    Int.ofNat 131655974956830, Int.negSucc 37243481655673, Int.negSucc 65676386939323, Int.ofNat 24668520149287, Int.ofNat 35500739765915, Int.negSucc 12252717583159, Int.negSucc 19351451828630, Int.ofNat 4980437452075,
    Int.ofNat 9865499454929, Int.negSucc 1543528378237, Int.negSucc 4624634558239, Int.ofNat 298435241352, Int.ofNat 2036696114662, Int.negSucc 87858712298, Int.negSucc 887717000043, Int.ofNat 227947806880,
    Int.ofNat 426655945492, Int.negSucc 361903608609, Int.negSucc 265124567484, Int.ofNat 303451777386, Int.ofNat 197029518619, Int.negSucc 51966008934, Int.negSucc 52404303493, Int.negSucc 78856488494,
    Int.negSucc 65203662205, Int.ofNat 2726027145, Int.ofNat 19022503333, Int.ofNat 16714706645, Int.ofNat 13174819423, Int.ofNat 5797410093, Int.ofNat 2399460774, Int.ofNat 881122168,
    Int.ofNat 213019615, Int.ofNat 69139114, Int.ofNat 10660649, Int.ofNat 2873796, Int.ofNat 277935, Int.ofNat 38123, Int.negSucc 10743, Int.negSucc 5480,
    Int.negSucc 2607, Int.negSucc 621, Int.negSucc 205, Int.negSucc 28, Int.negSucc 7, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1172490863684934, Int.negSucc 2323015927372743, Int.ofNat 2248453497087445, Int.negSucc 2104437390514971, Int.ofNat 1858587382913911, Int.negSucc 1479721850917950, Int.ofNat 933225351682351, Int.negSucc 215439319086033,
    Int.negSucc 647327581737635, Int.ofNat 1548403533309606, Int.negSucc 2321398350344275, Int.ofNat 2720199162172713, Int.negSucc 2524422752541601, Int.ofNat 1614662615836065, Int.negSucc 147511660961379, Int.negSucc 1412401917475934,
    Int.ofNat 2376873290226539, Int.negSucc 2187860451698896, Int.ofNat 853901094781175, Int.ofNat 871365580650449, Int.negSucc 1836663916671219, Int.ofNat 1388478926311835, Int.ofNat 16601822164849, Int.negSucc 1105147333403183,
    Int.ofNat 984815908178389, Int.negSucc 22014098514551, Int.negSucc 662105708737030, Int.ofNat 459841215032793, Int.ofNat 137239160649389, Int.negSucc 346430006802433, Int.ofNat 86981292429753, Int.ofNat 155875410133223,
    Int.negSucc 99726320470664, Int.negSucc 55124856710037, Int.ofNat 58847394532875, Int.ofNat 21277827361267, Int.negSucc 27717418583059, Int.negSucc 11394644668231, Int.ofNat 12233606218794, Int.ofNat 6909528953805,
    Int.negSucc 5532933938511, Int.negSucc 3870987193371, Int.ofNat 2724072999064, Int.ofNat 1954615077805, Int.negSucc 1565262506843, Int.negSucc 937315809619, Int.ofNat 1056613854759, Int.ofNat 462862356940,
    Int.negSucc 719133660095, Int.negSucc 249094753869, Int.ofNat 345639726860, Int.ofNat 118745779065, Int.ofNat 17532110931, Int.ofNat 42697455034, Int.negSucc 102503995879, Int.negSucc 102893877416,
    Int.negSucc 12187966301, Int.ofNat 8868337482, Int.ofNat 18314012444, Int.ofNat 18507279995, Int.ofNat 8647650940, Int.ofNat 4148067487, Int.ofNat 1580890790, Int.ofNat 415469460,
    Int.ofNat 142013659, Int.ofNat 22785388, Int.ofNat 6600821, Int.ofNat 694204, Int.ofNat 124892, Int.negSucc 10758, Int.negSucc 8792, Int.negSucc 4897,
    Int.negSucc 1300, Int.negSucc 462, Int.negSucc 69, Int.negSucc 20, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 464476183658955, Int.negSucc 955525052452474, Int.ofNat 1031466172127117, Int.negSucc 1151989000783167, Int.ofNat 1301608089491121, Int.negSucc 1459291380014488, Int.ofNat 1586415350695596, Int.negSucc 1635944609145520,
    Int.ofNat 1544795072496685, Int.negSucc 1259141737255103, Int.ofNat 743340314681950, Int.negSucc 27999009238816, Int.negSucc 775738797081259, Int.ofNat 1452001095995620, Int.negSucc 1740755437671253, Int.ofNat 1435683123097119,
    Int.negSucc 548689750946886, Int.negSucc 592055411700498, Int.ofNat 1415199447675923, Int.negSucc 1409577860062481, Int.ofNat 544894780743827, Int.ofNat 589503995726841, Int.negSucc 1136748419433661, Int.ofNat 711792562420200,
    Int.ofNat 207475299593309, Int.negSucc 725936944084162, Int.ofNat 436451436556444, Int.ofNat 181989398892892, Int.negSucc 412540704813089, Int.ofNat 132978110469474, Int.ofNat 183427446516185, Int.negSucc 164263237752016,
    Int.negSucc 35622178712057, Int.ofNat 99113014385662, Int.negSucc 12164976749653, Int.negSucc 44582584818296, Int.ofNat 14875508414965, Int.ofNat 18052266504673, Int.negSucc 8248643042416, Int.negSucc 7991637060427,
    Int.ofNat 3474091160254, Int.ofNat 4307125207390, Int.negSucc 1287471477295, Int.negSucc 2638136753209, Int.ofNat 462361529334, Int.ofNat 1617859748589, Int.negSucc 179088162594, Int.negSucc 853866084774,
    Int.ofNat 97133372214, Int.ofNat 241712333039, Int.negSucc 106107830259, Int.ofNat 135730558190, Int.ofNat 170765119120, Int.negSucc 122496124919, Int.negSucc 124581377750, Int.negSucc 30766230332,
    Int.negSucc 13351656298, Int.ofNat 17174719781, Int.ofNat 23779376968, Int.ofNat 11971719463, Int.ofNat 6817501072, Int.ofNat 2680686440, Int.ofNat 774086127, Int.ofNat 277622968,
    Int.ofNat 46392680, Int.ofNat 14379757, Int.ofNat 1587027, Int.ofNat 334925, Int.negSucc 949, Int.negSucc 12339, Int.negSucc 8564, Int.negSucc 2561,
    Int.negSucc 984, Int.negSucc 160, Int.negSucc 48, Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 283168071521580, Int.ofNat 551859758336572, Int.negSucc 513380745562753, Int.ofNat 439593716841914, Int.negSucc 331171131508977, Int.ofNat 173448959361169, Int.ofNat 28713480673486, Int.negSucc 281113415229165,
    Int.ofNat 555766683763066, Int.negSucc 827014335832549, Int.ofNat 1024270643563753, Int.negSucc 1084680384551167, Int.ofNat 926885155820015, Int.negSucc 529686969334465, Int.negSucc 61386744877846, Int.ofNat 682018540734776,
    Int.negSucc 1084975295869380, Int.ofNat 1048494668375105, Int.negSucc 507999837752098, Int.negSucc 287931633963859, Int.ofNat 888584701484487, Int.negSucc 878390248789735, Int.ofNat 264854407787912, Int.ofNat 456762131071082,
    Int.negSucc 697774431888133, Int.ofNat 297014831369678, Int.ofNat 270430725524798, Int.negSucc 433294524575590, Int.ofNat 127518763100658, Int.ofNat 215099961016317, Int.negSucc 208244758399956, Int.negSucc 25667239720616,
    Int.ofNat 134798844887845, Int.negSucc 45930581630107, Int.negSucc 58802327158586, Int.ofNat 48628616007699, Int.ofNat 19766879867866, Int.negSucc 31750270578115, Int.negSucc 6220904915181, Int.ofNat 16754148281371,
    Int.ofNat 2767741504667, Int.negSucc 7853424586608, Int.negSucc 1802302886804, Int.ofNat 3477755305825, Int.ofNat 1105292430283, Int.negSucc 1541551063046, Int.negSucc 418871870450, Int.ofNat 732782400152,
    Int.negSucc 113342561076, Int.negSucc 408014507984, Int.ofNat 316430637349, Int.ofNat 276634008415, Int.negSucc 138238686398, Int.negSucc 107262753251, Int.negSucc 51164101264, Int.negSucc 49640886649,
    Int.ofNat 12676191019, Int.ofNat 27224055585, Int.ofNat 15276543915, Int.ofNat 10653321413, Int.ofNat 4291977909, Int.ofNat 1379630527, Int.ofNat 516968833, Int.ofNat 90176353,
    Int.ofNat 29830610, Int.ofNat 3389395, Int.ofNat 800641, Int.ofNat 32694, Int.negSucc 13866, Int.negSucc 13870, Int.negSucc 4743, Int.negSucc 1976,
    Int.negSucc 355, Int.negSucc 112, Int.negSucc 8, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 262707548051741, Int.ofNat 526133916098998, Int.negSucc 542953510106916, Int.ofNat 557353288673733, Int.negSucc 579010137002989, Int.ofNat 584804693305348, Int.negSucc 576824182336857, Int.ofNat 527993570042867,
    Int.negSucc 433717952636546, Int.ofNat 273591724445138, Int.negSucc 51241459737958, Int.negSucc 217364976143922, Int.ofNat 490437069376360, Int.negSucc 688542112438898, Int.ofNat 738161077232194, Int.negSucc 560196200992799,
    Int.ofNat 178492797003670, Int.ofNat 308899592127517, Int.negSucc 676560462898719, Int.ofNat 718104100337669, Int.negSucc 367281254335106, Int.negSucc 196782791823463, Int.ofNat 585742753877150, Int.negSucc 527717979295509,
    Int.ofNat 72935820215668, Int.ofNat 364174542847312, Int.negSucc 395903052242983, Int.ofNat 67341927771588, Int.ofNat 244627184890104, Int.negSucc 221026531801967, Int.negSucc 29630916790380, Int.ofNat 158471935246065,
    Int.negSucc 66920514369550, Int.negSucc 66890070039964, Int.ofNat 74808119960258, Int.ofNat 16271463970651, Int.negSucc 52615057031911, Int.ofNat 462334770212, Int.ofNat 29993951500162, Int.negSucc 2806173924722,
    Int.negSucc 14980599403133, Int.ofNat 1809964479701, Int.ofNat 6867793071354, Int.negSucc 1033989755842, Int.negSucc 3018813533192, Int.ofNat 821115653037, Int.ofNat 1328862919032, Int.negSucc 770086963708,
    Int.negSucc 605392934370, Int.ofNat 551768484828, Int.ofNat 276660210673, Int.negSucc 143030417809, Int.negSucc 29022223818, Int.negSucc 73707951757, Int.negSucc 98044176959, Int.ofNat 5406437949,
    Int.ofNat 26076220668, Int.ofNat 17775992645, Int.ofNat 15823689743, Int.ofNat 6478091108, Int.ofNat 2355363800, Int.ofNat 917607402, Int.ofNat 167583261, Int.ofNat 59076873,
    Int.ofNat 6838614, Int.ofNat 1765724, Int.ofNat 115821, Int.negSucc 8201, Int.negSucc 20619, Int.negSucc 8242, Int.negSucc 3744, Int.negSucc 745,
    Int.negSucc 252, Int.negSucc 21, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1371994565292, Int.ofNat 9261085130047, Int.negSucc 26785369345531, Int.ofNat 58289347294159, Int.negSucc 100817821485061, Int.ofNat 158259633193151, Int.negSucc 222862204571775, Int.ofNat 296917378042145,
    Int.negSucc 362180664906744, Int.ofNat 415239108497816, Int.negSucc 424578290254558, Int.ofNat 383343831964774, Int.negSucc 261513677227323, Int.ofNat 72997087099341, Int.ofNat 167302278559267, Int.negSucc 389448542831783,
    Int.ofNat 513048478721253, Int.negSucc 461362584258218, Int.ofNat 209615811101637, Int.ofNat 147124435325273, Int.negSucc 443956007042561, Int.ofNat 483101111668946, Int.negSucc 224669682592465, Int.negSucc 166797868710392,
    Int.ofNat 402421038939013, Int.negSucc 290067081108040, Int.negSucc 37617594668657, Int.ofNat 268571554073485, Int.negSucc 200519721252777, Int.negSucc 48253319267835, Int.ofNat 172245966835104, Int.negSucc 75846175070175,
    Int.negSucc 69952686246308, Int.ofNat 88943861793215, Int.ofNat 7920608137023, Int.negSucc 62230595353151, Int.ofNat 11127116714287, Int.ofNat 35386182523073, Int.negSucc 11389816338743, Int.negSucc 17726929681163,
    Int.ofNat 7574638323897, Int.ofNat 8042246476395, Int.negSucc 4502556585780, Int.negSucc 3360627409274, Int.ofNat 2699369523419, Int.ofNat 1301890134692, Int.negSucc 1614778259676, Int.negSucc 444765035657,
    Int.ofNat 777417192941, Int.ofNat 85547647415, Int.negSucc 113709554034, Int.ofNat 119965640607, Int.negSucc 103838129594, Int.negSucc 150420589878, Int.negSucc 2405777134, Int.ofNat 16645727075,
    Int.ofNat 18528217232, Int.ofNat 22324211185, Int.ofNat 9194032786, Int.ofNat 3857357356, Int.ofNat 1553476187, Int.ofNat 298095617, Int.ofNat 111872291, Int.ofNat 13119998,
    Int.ofNat 3655294, Int.ofNat 291956, Int.ofNat 14585, Int.negSucc 27698, Int.negSucc 13389, Int.negSucc 6684, Int.negSucc 1486, Int.negSucc 537,
    Int.negSucc 50, Int.negSucc 14, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 105820714755874, Int.negSucc 209205583672329, Int.ofNat 207584210635320, Int.negSucc 199569224595551, Int.ofNat 189421523744238, Int.negSucc 168411495218034, Int.ofNat 139672379667716, Int.negSucc 94052947429867,
    Int.ofNat 35309627564180, Int.ofNat 41904311551328, Int.negSucc 128231842533661, Int.ofNat 217042167448023, Int.negSucc 287433496596980, Int.ofNat 316935893664991, Int.negSucc 281687140909142, Int.ofNat 166837434477520,
    Int.ofNat 11877064590743, Int.negSucc 211030796474279, Int.ofNat 346852519623439, Int.negSucc 345646765386705, Int.ofNat 176236142708174, Int.ofNat 91957210601594, Int.negSucc 306273510689204, Int.ofNat 321733412347894,
    Int.negSucc 113915136219099, Int.negSucc 155846087744823, Int.ofNat 268617979050966, Int.negSucc 139616416574979, Int.negSucc 88087233419150, Int.ofNat 179396302622811, Int.negSucc 72705503401505, Int.negSucc 76244459352800,
    Int.ofNat 98386736337529, Int.negSucc 1701609953255, Int.negSucc 63264760699347, Int.ofNat 24483136522917, Int.ofNat 30060043489069, Int.negSucc 21400621311161, Int.negSucc 12058356620716, Int.ofNat 13792867448298,
    Int.ofNat 4174545046891, Int.negSucc 8058068908900, Int.negSucc 1083539829008, Int.ofNat 4496254446758, Int.ofNat 714334226, Int.negSucc 2288328032358, Int.ofNat 306555366151, Int.ofNat 842712274975,
    Int.negSucc 343989899515, Int.negSucc 1722541939, Int.ofNat 325844554171, Int.negSucc 153987638593, Int.negSucc 191153701008, Int.negSucc 7074669136, Int.negSucc 5312881755, Int.ofNat 16744903332,
    Int.ofNat 29874704770, Int.ofNat 12219393202, Int.ofNat 6068641094, Int.ofNat 2509999851, Int.ofNat 508025470, Int.ofNat 202798701, Int.ofNat 24024882, Int.ofNat 7172297,
    Int.ofNat 630793, Int.ofNat 71414, Int.negSucc 32559, Int.negSucc 20224, Int.negSucc 11225, Int.negSucc 2815, Int.negSucc 1086, Int.negSucc 110,
    Int.negSucc 33, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 54805062312971, Int.negSucc 110529044469104, Int.ofNat 117100767140735, Int.negSucc 124902216633767, Int.ofNat 137578929374673, Int.negSucc 149134827708792, Int.ofNat 162901970503538, Int.negSucc 170111051551656,
    Int.ofNat 173321937398727, Int.negSucc 160717620126505, Int.ofNat 134681187401109, Int.negSucc 83946601924672, Int.ofNat 15197773679098, Int.ofNat 71681266479787, Int.negSucc 157607935522275, Int.ofNat 220851474121620,
    Int.negSucc 234527842878470, Int.ofNat 173344862431254, Int.negSucc 46448081787484, Int.negSucc 117413908557177, Int.ofNat 238538170810359, Int.negSucc 250602168308998, Int.ofNat 125785002257877, Int.ofNat 77687609361761,
    Int.negSucc 221486332750765, Int.ofNat 206850901311377, Int.negSucc 36956387345274, Int.negSucc 141445501914667, Int.ofNat 168718751816745, Int.negSucc 45553128409209, Int.negSucc 93477140529283, Int.ofNat 106614874978554,
    Int.negSucc 3896963950679, Int.negSucc 67102191345522, Int.ofNat 38018868776708, Int.ofNat 20298126252744, Int.negSucc 32260780257745, Int.ofNat 1427106301370, Int.ofNat 19293853964636, Int.negSucc 6002396825715,
    Int.negSucc 10280646502647, Int.ofNat 4841190884632, Int.ofNat 5167977604264, Int.negSucc 3034169968555, Int.negSucc 2229605968814, Int.ofNat 1759518721437, Int.ofNat 514587446063, Int.negSucc 987396831543,
    Int.ofNat 266910648378, Int.ofNat 544563869333, Int.negSucc 242738065408, Int.negSucc 197798701111, Int.negSucc 4465477838, Int.negSucc 43927125157, Int.ofNat 12233953590, Int.ofNat 37838355990,
    Int.ofNat 15104959719, Int.ofNat 9185624054, Int.ofNat 3872950480, Int.ofNat 830244993, Int.ofNat 352223015, Int.ofNat 42082411, Int.ofNat 13415510, Int.ofNat 1238626,
    Int.ofNat 188577, Int.negSucc 30840, Int.negSucc 28150, Int.negSucc 17693, Int.negSucc 5063, Int.negSucc 2087, Int.negSucc 235, Int.negSucc 75,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 18399780533273, Int.ofNat 39492606260479, Int.negSucc 31282286960174, Int.ofNat 28027080109163, Int.negSucc 13480018577446, Int.ofNat 2734952085753, Int.ofNat 19228766388369, Int.negSucc 38591152232236,
    Int.ofNat 66563487367732, Int.negSucc 91424634596805, Int.ofNat 116457494976659, Int.negSucc 133638975254464, Int.ofNat 134859472369733, Int.negSucc 119998830832663, Int.ofNat 73132703530305, Int.negSucc 11115014450160,
    Int.negSucc 73617861120671, Int.ofNat 141258873489606, Int.negSucc 178133212481432, Int.ofNat 150492889230140, Int.negSucc 54391913940979, Int.negSucc 69168413520610, Int.ofNat 174404290594141, Int.negSucc 176844056233852,
    Int.ofNat 76100044779540, Int.ofNat 72537718522107, Int.negSucc 168156993788583, Int.ofNat 119848533670028, Int.ofNat 12307686165508, Int.negSucc 114263429932985, Int.ofNat 101312553760881, Int.ofNat 10635956262425,
    Int.negSucc 80029983571622, Int.ofNat 45676016051786, Int.ofNat 17911623928687, Int.negSucc 43658131863849, Int.ofNat 16114296816569, Int.ofNat 24644594374260, Int.negSucc 20678999418245, Int.negSucc 10811487565914,
    Int.ofNat 14312403750402, Int.ofNat 3978415670231, Int.negSucc 7863079851979, Int.negSucc 897783515458, Int.ofNat 3853857067531, Int.negSucc 461875550313, Int.negSucc 1743090323804, Int.ofNat 777090573905,
    Int.ofNat 706291322245, Int.negSucc 390599747622, Int.negSucc 144337842283, Int.ofNat 8371253456, Int.negSucc 102335282848, Int.ofNat 5844056054, Int.ofNat 45203556141, Int.ofNat 17160081520,
    Int.ofNat 13396467643, Int.ofNat 5711027909, Int.ofNat 1302239228, Int.ofNat 586539025, Int.ofNat 70599252, Int.ofNat 24000867, Int.ofNat 2270254, Int.ofNat 403948,
    Int.negSucc 16383, Int.negSucc 35522, Int.negSucc 26092, Int.negSucc 8643, Int.negSucc 3811, Int.negSucc 477, Int.negSucc 162, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 37074219696224, Int.ofNat 73577919794427, Int.negSucc 74650197546421, Int.ofNat 73628340288694, Int.negSucc 74686537108676, Int.ofNat 70747682972864, Int.negSucc 69596551900664, Int.ofNat 58734892525533,
    Int.negSucc 51504682049210, Int.ofNat 29254244509257, Int.negSucc 12091084165150, Int.negSucc 22301825617341, Int.ofNat 47696208354528, Int.negSucc 82939363162859, Int.ofNat 100742235604435, Int.negSucc 107709863496195,
    Int.ofNat 89271739320453, Int.negSucc 40090980633519, Int.negSucc 20411800833229, Int.ofNat 94367780617917, Int.negSucc 128342267957215, Int.ofNat 120036111291767, Int.negSucc 48682554002701, Int.negSucc 56488457873344,
    Int.ofNat 124397963702522, Int.negSucc 127294428831900, Int.ofNat 34833724992114, Int.ofNat 76788371972840, Int.negSucc 114724838265443, Int.ofNat 66206666586765, Int.ofNat 40533289816589, Int.negSucc 92537255350295,
    Int.ofNat 39127755029008, Int.ofNat 30043301127836, Int.negSucc 52860016260229, Int.ofNat 22386388410180, Int.ofNat 31316154745029, Int.negSucc 34834787035465, Int.negSucc 10998844500278, Int.ofNat 25738242700024,
    Int.ofNat 1197530293747, Int.negSucc 14068121856992, Int.ofNat 1883743370065, Int.ofNat 6391731199344, Int.negSucc 2249684682577, Int.negSucc 2468688636623, Int.ofNat 1596026976286, Int.ofNat 733601467097,
    Int.negSucc 613504298910, Int.negSucc 6982998447, Int.ofNat 31611986715, Int.negSucc 181827938603, Int.negSucc 294693661, Int.ofNat 50668133998, Int.ofNat 17505595101, Int.ofNat 18852706868,
    Int.ofNat 8054548661, Int.ofNat 1962019344, Int.ofNat 937124054, Int.ofNat 113524835, Int.ofNat 41148598, Int.ofNat 3939998, Int.ofNat 768632, Int.ofNat 18178,
    Int.negSucc 39314, Int.negSucc 35828, Int.negSucc 13988, Int.negSucc 6608, Int.negSucc 931, Int.negSucc 334, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12523670504414, Int.ofNat 19392393964204, Int.negSucc 27804934872925, Int.ofNat 24885400649656, Int.negSucc 35800524129695, Int.ofNat 35378315676167, Int.negSucc 47643027640357, Int.ofNat 48756204686472,
    Int.negSucc 59210924011418, Int.ofNat 59202586869738, Int.negSucc 61679410083112, Int.ofNat 55589683409104, Int.negSucc 42041177782299, Int.ofNat 24827461063487, Int.ofNat 7741670162344, Int.negSucc 32934110146051,
    Int.ofNat 68996186997197, Int.negSucc 80459050530192, Int.ofNat 81677057924833, Int.negSucc 50869534925404, Int.negSucc 3749629499213, Int.ofNat 56289709355837, Int.negSucc 101500003121689, Int.ofNat 87195425153698,
    Int.negSucc 33093267822136, Int.negSucc 44708745987529, Int.ofNat 102677421906798, Int.negSucc 77228815728108, Int.ofNat 6228555076335, Int.ofNat 67992404091747, Int.negSucc 85801258094513, Int.ofNat 15113796774321,
    Int.ofNat 50983485144367, Int.negSucc 53878164873160, Int.ofNat 13976516640576, Int.ofNat 39140187735556, Int.negSucc 42072981246915, Int.negSucc 13080505493768, Int.ofNat 36207866584876, Int.negSucc 1685824600620,
    Int.negSucc 20789830977487, Int.ofNat 5641696994023, Int.ofNat 9126871927465, Int.negSucc 4792161231063, Int.negSucc 3048567656092, Int.ofNat 2738473047857, Int.ofNat 570433751041, Int.negSucc 916536056383,
    Int.ofNat 228480824326, Int.ofNat 62037402874, Int.negSucc 281255390608, Int.negSucc 2943744977, Int.ofNat 52848954116, Int.ofNat 15203364487, Int.ofNat 25636978774, Int.ofNat 10875338055,
    Int.ofNat 2841815842, Int.ofNat 1437495364, Int.ofNat 175066767, Int.ofNat 67678918, Int.ofNat 6526781, Int.ofNat 1347613, Int.ofNat 80296, Int.negSucc 35051,
    Int.negSucc 45472, Int.negSucc 21437, Int.negSucc 10877, Int.negSucc 1737, Int.negSucc 659, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12776545468628, Int.negSucc 25412618115949, Int.ofNat 24350222449733, Int.negSucc 22254096124179, Int.ofNat 20207845254249, Int.negSucc 14918307181971, Int.ofNat 11699745156735, Int.negSucc 1882263076010,
    Int.negSucc 2708507141626, Int.ofNat 17374616754422, Int.negSucc 22612560340161, Int.ofNat 39322473973559, Int.negSucc 42059683438060, Int.ofNat 52659752667808, Int.negSucc 46679241462343, Int.ofNat 39203915481972,
    Int.negSucc 19553607352551, Int.negSucc 10140594313878, Int.ofNat 34578482089727, Int.negSucc 63765759274183, Int.ofNat 62896211666860, Int.negSucc 48675990136019, Int.ofNat 6388836663449, Int.ofNat 45375835002629,
    Int.negSucc 70069446396479, Int.ofNat 69085291830402, Int.negSucc 15401742743279, Int.negSucc 46637953572877, Int.ofNat 70404548188306, Int.negSucc 51439744421837, Int.negSucc 17479625548176, Int.ofNat 64702559526866,
    Int.negSucc 41415828083864, Int.negSucc 6670459113106, Int.ofNat 44644032619709, Int.negSucc 37893119979467, Int.negSucc 18210056486955, Int.ofNat 42287107303802, Int.negSucc 2593968291476, Int.negSucc 26829421978361,
    Int.ofNat 9242312623218, Int.ofNat 11835651747949, Int.negSucc 7735202466825, Int.negSucc 3458724070668, Int.ofNat 4138630811437, Int.ofNat 212234953323, Int.negSucc 1290485649220, Int.ofNat 559646785788,
    Int.ofNat 94042577426, Int.negSucc 396891296725, Int.ofNat 1548926323, Int.ofNat 50605366144, Int.ofNat 9450098577, Int.ofNat 33730839344, Int.ofNat 14074737277, Int.ofNat 3960057472,
    Int.ofNat 2118422687, Int.ofNat 259022899, Int.ofNat 106847863, Int.ofNat 10365535, Int.ofNat 2218690, Int.ofNat 176223, Int.negSucc 17223, Int.negSucc 52722,
    Int.negSucc 31046, Int.negSucc 16973, Int.negSucc 3107, Int.negSucc 1245, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14348117430705, Int.negSucc 23841855894655, Int.ofNat 29334179969944, Int.negSucc 24984148742587, Int.ofNat 30808094940336, Int.negSucc 26514779484737, Int.ofNat 31659973866770, Int.negSucc 26682348329831,
    Int.ofNat 29166002327346, Int.negSucc 22556789159158, Int.ofNat 19598761412399, Int.negSucc 10730302290131, Int.ofNat 226281367359, Int.ofNat 9755766243568, Int.negSucc 25763767441991, Int.ofNat 31797589901909,
    Int.negSucc 43332484185253, Int.ofNat 36699379695691, Int.negSucc 28986737349457, Int.ofNat 6534513602981, Int.ofNat 21211129731394, Int.negSucc 40166919069531, Int.ofNat 55049942948241, Int.negSucc 36894042539359,
    Int.ofNat 6553866006549, Int.ofNat 32085408523540, Int.negSucc 59998101367229, Int.ofNat 41935610422573, Int.negSucc 3891022754754, Int.negSucc 40590221553650, Int.ofNat 57633533734948, Int.negSucc 17032782070432,
    Int.negSucc 28688349429658, Int.ofNat 42685013825454, Int.negSucc 22669260816322, Int.negSucc 24871384220954, Int.ofNat 41317795922232, Int.negSucc 114804548145, Int.negSucc 30818438083452, Int.ofNat 11262846746371,
    Int.ofNat 14308788128349, Int.negSucc 10458685677950, Int.negSucc 3786832687678, Int.ofNat 5641207507540, Int.negSucc 276232180245, Int.negSucc 1712258903318, Int.ofNat 962953571878, Int.ofNat 122178628704,
    Int.negSucc 522782219957, Int.ofNat 16118634528, Int.ofNat 43418330068, Int.negSucc 202606372, Int.ofNat 42987177508, Int.ofNat 17486265435, Int.ofNat 5312824816, Int.ofNat 3001248234,
    Int.ofNat 367873817, Int.ofNat 161964425, Int.ofNat 15816139, Int.ofNat 3468589, Int.ofNat 310196, Int.ofNat 19721, Int.negSucc 54705, Int.negSucc 42360,
    Int.negSucc 25069, Int.negSucc 5331, Int.negSucc 2255, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 416742048867, Int.negSucc 601774575103, Int.ofNat 1789792924051, Int.negSucc 2932178462659, Int.ofNat 4697676928125, Int.negSucc 7638877096975, Int.ofNat 9523810792264, Int.negSucc 14438277599505,
    Int.ofNat 15682626713590, Int.negSucc 21940263975587, Int.ofNat 21244852942421, Int.negSucc 26686917898197, Int.ofNat 22264416229551, Int.negSucc 23031321161417, Int.ofNat 13627694998080, Int.negSucc 6104926234967,
    Int.negSucc 6301970588425, Int.ofNat 20244466431891, Int.negSucc 27365262424129, Int.ofNat 35522564877956, Int.negSucc 25970756826453, Int.ofNat 13754362829074, Int.ofNat 9543794669340, Int.negSucc 32441009951415,
    Int.ofNat 37939212993707, Int.negSucc 32808438523154, Int.ofNat 1816897436293, Int.ofNat 29649566181017, Int.negSucc 40596299610435, Int.ofNat 30785207036837, Int.ofNat 9081018688989, Int.negSucc 39546240167233,
    Int.ofNat 30742424268305, Int.negSucc 2236685046605, Int.negSucc 29260640364536, Int.ofNat 32768394976006, Int.ofNat 5399021606040, Int.negSucc 31520051781940, Int.ofNat 10630582332860, Int.ofNat 16274930653859,
    Int.negSucc 12236234242653, Int.negSucc 4183959606093, Int.ofNat 7018937976031, Int.negSucc 767176116078, Int.negSucc 2148037963496, Int.ofNat 1393634721147, Int.ofNat 144166045541, Int.negSucc 651422787008,
    Int.ofNat 41728314557, Int.ofNat 31722369810, Int.negSucc 13657764988, Int.ofNat 53111820702, Int.ofNat 20896164333, Int.ofNat 6866565530, Int.ofNat 4090302009, Int.ofNat 501776127,
    Int.ofNat 235769833, Int.ofNat 23203959, Int.ofNat 5184651, Int.ofNat 484644, Int.ofNat 79923, Int.negSucc 48738, Int.negSucc 54208, Int.negSucc 34966,
    Int.negSucc 8775, Int.negSucc 3916, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 8037498386116, Int.ofNat 13203622632869, Int.negSucc 15845885942217, Int.ofNat 12644004951702, Int.negSucc 14907057441602, Int.ofNat 11118765398991, Int.negSucc 12526769663699, Int.ofNat 7884479035716,
    Int.negSucc 7654352243914, Int.ofNat 2147106604211, Int.ofNat 512733854771, Int.negSucc 6175385889403, Int.ofNat 11252882134587, Int.negSucc 15099364173729, Int.ofNat 20543815555916, Int.negSucc 19375511245210,
    Int.ofNat 20624749615888, Int.negSucc 12023271667942, Int.ofNat 4902778965084, Int.ofNat 7935731866553, Int.negSucc 19855956317206, Int.ofNat 24670258863234, Int.negSucc 26592218675979, Int.ofNat 12290710507386,
    Int.ofNat 4276146052103, Int.negSucc 22313477727957, Int.ofNat 32890091469778, Int.negSucc 20298797227901, Int.negSucc 319823130565, Int.ofNat 24202113956504, Int.negSucc 33648198078344, Int.ofNat 12136873948897,
    Int.ofNat 14839043623576, Int.negSucc 27731072562870, Int.ofNat 18900602555786, Int.ofNat 11721603056418, Int.negSucc 28278627238097, Int.ofNat 7211861858204, Int.ofNat 17345758537714, Int.negSucc 12481641608513,
    Int.negSucc 4763972758229, Int.ofNat 8016265153027, Int.negSucc 1103654381397, Int.negSucc 2557010651841, Int.ofNat 1791213328489, Int.ofNat 162742066416, Int.negSucc 774483158566, Int.ofNat 76445360282,
    Int.ofNat 17065094750, Int.negSucc 30168967332, Int.ofNat 63658863827, Int.ofNat 24079263151, Int.ofNat 8554151176, Int.ofNat 5365906368, Int.ofNat 657682073, Int.ofNat 329630053,
    Int.ofNat 32734035, Int.ofNat 7440533, Int.ofNat 701445, Int.ofNat 164582, Int.negSucc 33427, Int.negSucc 64606, Int.negSucc 45883, Int.negSucc 13865,
    Int.negSucc 6527, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4180490494872, Int.ofNat 8086026327967, Int.negSucc 8779977491270, Int.ofNat 9103521403056, Int.negSucc 9934513131234, Int.ofNat 10924555165553, Int.negSucc 11453272342331, Int.ofNat 12966912066597,
    Int.negSucc 12535487712997, Int.ofNat 14046409899016, Int.negSucc 11828623629692, Int.ofNat 12311755190471, Int.negSucc 7676387342656, Int.ofNat 5880183369617, Int.ofNat 740181805486, Int.negSucc 5199091476403,
    Int.ofNat 11160717110972, Int.negSucc 16033228465633, Int.ofNat 16461159364930, Int.negSucc 16516386746785, Int.ofNat 8042525672465, Int.ofNat 29861092995, Int.negSucc 11677027717728, Int.ofNat 20314621792157,
    Int.negSucc 19480317192479, Int.ofNat 13611398566060, Int.ofNat 3390476878549, Int.negSucc 18238544182946, Int.ofNat 22535776161151, Int.negSucc 16032138041617, Int.negSucc 5212910633270, Int.ofNat 21965081935782,
    Int.negSucc 19560678547386, Int.ofNat 4131142559072, Int.ofNat 15868106300122, Int.negSucc 21461199920432, Int.ofNat 1999323490570, Int.ofNat 17082987877315, Int.negSucc 10986885592911, Int.negSucc 5504632606723,
    Int.ofNat 8410935327549, Int.negSucc 1152334881946, Int.negSucc 2894395934513, Int.ofNat 2090216238729, Int.ofNat 184986374658, Int.negSucc 883361884716, Int.ofNat 115290813781, Int.ofNat 1988026277,
    Int.negSucc 48362155839, Int.ofNat 74044124924, Int.ofNat 26841232926, Int.ofNat 10276149130, Int.ofNat 6779819038, Int.ofNat 828849096, Int.ofNat 442679449, Int.ofNat 44392631,
    Int.ofNat 10275462, Int.ofNat 963411, Int.ofNat 270932, Int.negSucc 9813, Int.negSucc 70874, Int.negSucc 56340, Int.negSucc 21034, Int.negSucc 10444,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2775327510265, Int.negSucc 4146708963738, Int.ofNat 5178736267216, Int.negSucc 3350423365507, Int.ofNat 3974901485042, Int.negSucc 1635999569111, Int.ofNat 1723950416919, Int.ofNat 1132322770128,
    Int.negSucc 1738564800711, Int.ofNat 4849838212679, Int.negSucc 6157060074104, Int.ofNat 8758641655410, Int.negSucc 10319745090253, Int.ofNat 11053924191685, Int.negSucc 11718619774393, Int.ofNat 9106581407511,
    Int.negSucc 7356463710644, Int.ofNat 1281583187517, Int.ofNat 3193495511412, Int.negSucc 9455489724117, Int.ofNat 13510209290943, Int.negSucc 13554547704511, Int.ofNat 11408492960487, Int.negSucc 2372396607677,
    Int.negSucc 6266770289813, Int.ofNat 14327374073728, Int.negSucc 17111374740020, Int.ofNat 9401013152947, Int.ofNat 1841122316688, Int.negSucc 13989212286733, Int.ofNat 18157027202387, Int.negSucc 7813281251473,
    Int.negSucc 6853958803880, Int.ofNat 15792304739075, Int.negSucc 12587674549664, Int.negSucc 3262483188932, Int.ofNat 15203737010013, Int.negSucc 8041711213203, Int.negSucc 6213791839977, Int.ofNat 8078151347391,
    Int.negSucc 855770624913, Int.negSucc 3114664359172, Int.ofNat 2234188831015, Int.ofNat 218943450810, Int.negSucc 969536581772, Int.ofNat 151085860013, Int.negSucc 10409563273, Int.negSucc 66391896509,
    Int.ofNat 83580510277, Int.ofNat 29054161679, Int.ofNat 11908386022, Int.ofNat 8254872435, Int.ofNat 1004967318, Int.ofNat 571129261, Int.ofNat 57861153, Int.ofNat 13669167,
    Int.ofNat 1274505, Int.ofNat 392288, Int.ofNat 17965, Int.negSucc 70042, Int.negSucc 64171, Int.negSucc 30652, Int.negSucc 16048, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3790114303099, Int.negSucc 7316008528992, Int.ofNat 7665442163030, Int.negSucc 7550824023742, Int.ofNat 7823921378354, Int.negSucc 7828932740982, Int.ofNat 7751363681899, Int.negSucc 7734755837072,
    Int.ofNat 6927859509601, Int.negSucc 6625292089855, Int.ofNat 4710406268746, Int.negSucc 3795545464613, Int.ofNat 682429567658, Int.ofNat 996983812488, Int.negSucc 4633578118512, Int.ofNat 6611757401578,
    Int.negSucc 8973094751802, Int.ofNat 9818736485189, Int.negSucc 8552916428418, Int.ofNat 6499747729214, Int.negSucc 1044118913966, Int.negSucc 3609900806752, Int.ofNat 9059666333547, Int.negSucc 11638266690732,
    Int.ofNat 9810982910129, Int.negSucc 5088902376334, Int.negSucc 3755411894492, Int.ofNat 10608658204448, Int.negSucc 12393863866571, Int.ofNat 8077686074314, Int.ofNat 2496991873071, Int.negSucc 11290669793981,
    Int.ofNat 11559905833981, Int.negSucc 3919458475247, Int.negSucc 6850957185147, Int.ofNat 11816583030178, Int.negSucc 4364687789031, Int.negSucc 6593225642868, Int.ofNat 7037119278043, Int.negSucc 261662766060,
    Int.negSucc 3177245965544, Int.ofNat 2189692340558, Int.ofNat 268884202033, Int.negSucc 1024921593760, Int.ofNat 176168072598, Int.negSucc 17158136971, Int.negSucc 82207718265, Int.ofNat 91537078341,
    Int.ofNat 30672937967, Int.ofNat 13315571580, Int.ofNat 9689941346, Int.ofNat 1173019066, Int.ofNat 707984475, Int.ofNat 72472456, Int.ofNat 17518098, Int.ofNat 1637419,
    Int.ofNat 519374, Int.ofNat 43018, Int.negSucc 59540, Int.negSucc 66784, Int.negSucc 42918, Int.negSucc 23690, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 192506259443, Int.negSucc 243946492127, Int.negSucc 108769507867, Int.negSucc 824124803674, Int.ofNat 730114998880, Int.negSucc 1978818149988, Int.ofNat 2126814339512, Int.negSucc 3622767541058,
    Int.ofNat 3952405229448, Int.negSucc 5448042999197, Int.ofNat 5780889293718, Int.negSucc 6761426826774, Int.ofNat 6736260681078, Int.negSucc 6467353192819, Int.ofNat 5598638990237, Int.negSucc 3510289687212,
    Int.ofNat 1544982693324, Int.ofNat 1961157903356, Int.negSucc 4362178397456, Int.ofNat 7179552410234, Int.negSucc 8047441761557, Int.ofNat 7151699021040, Int.negSucc 4545469451013, Int.negSucc 490284815774,
    Int.ofNat 4977872431377, Int.negSucc 8634331138349, Int.ofNat 8831124333114, Int.negSucc 4743948769499, Int.negSucc 1456452539616, Int.ofNat 7561299902780, Int.negSucc 9519358162600, Int.ofNat 5226915253228,
    Int.ofNat 2405529428399, Int.negSucc 7828619027176, Int.ofNat 7517845441207, Int.negSucc 859016785945, Int.negSucc 6376138671749, Int.ofNat 5460470634053, Int.ofNat 485969909171, Int.negSucc 3055926208663,
    Int.ofNat 1956265186232, Int.ofNat 331553907751, Int.negSucc 1042545898404, Int.ofNat 184494036336, Int.negSucc 16185759803, Int.negSucc 93880710832, Int.ofNat 97219435216, Int.ofNat 31725900146,
    Int.ofNat 14369209975, Int.ofNat 10970287559, Int.ofNat 1318814210, Int.ofNat 843369770, Int.ofNat 87234170, Int.ofNat 21621498, Int.ofNat 2048329, Int.ofNat 642626,
    Int.ofNat 57277, Int.negSucc 38026, Int.negSucc 61680, Int.negSucc 57754, Int.negSucc 33607, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2537448958034, Int.ofNat 4791133882114, Int.negSucc 5032189461459, Int.ofNat 4724854030169, Int.negSucc 4841733812530, Int.ofNat 4474695255363, Int.negSucc 4321882346337, Int.ofNat 3815250875631,
    Int.negSucc 3205600299701, Int.ofNat 2466894319380, Int.negSucc 1252834497161, Int.ofNat 253313107162, Int.ofNat 1503052393513, Int.negSucc 2594454103544, Int.ofNat 4398330866436, Int.negSucc 5082986967653,
    Int.ofNat 5932225287182, Int.negSucc 5459353495531, Int.ofNat 4304436650370, Int.negSucc 2265155235532, Int.negSucc 779399912681, Int.ofNat 3395649342458, Int.negSucc 5944582154218, Int.ofNat 6484216340149,
    Int.negSucc 5242359115693, Int.ofNat 2017112987106, Int.ofNat 2393040993569, Int.negSucc 5829933284223, Int.ofNat 6883545303554, Int.negSucc 4418164458966, Int.negSucc 443897951882, Int.ofNat 5258241054646,
    Int.negSucc 6384212624280, Int.ofNat 3240797829575, Int.ofNat 1706635885253, Int.negSucc 5467053956983, Int.ofNat 3636437049175, Int.ofNat 1192992049295, Int.negSucc 2749806078904, Int.ofNat 1568823693509,
    Int.ofNat 395556216224, Int.negSucc 1017721823204, Int.ofNat 173440849191, Int.negSucc 6934300198, Int.negSucc 99928168404, Int.ofNat 100062890755, Int.ofNat 32282773184, Int.ofNat 14966673726,
    Int.ofNat 11982033053, Int.ofNat 1428962690, Int.ofNat 965543037, Int.ofNat 100927801, Int.ofNat 25686280, Int.ofNat 2490583, Int.ofNat 754610, Int.ofNat 54073,
    Int.negSucc 6151, Int.negSucc 47149, Int.negSucc 74711, Int.negSucc 45828, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 621704625848, Int.ofNat 1491949482585, Int.negSucc 1409408176393, Int.ofNat 1844528356038, Int.negSucc 1894009193374, Int.ofNat 2511801672072, Int.negSucc 2637317179523, Int.ofNat 3377137519459,
    Int.negSucc 3478040747187, Int.ofNat 4176664111618, Int.negSucc 4085893975161, Int.ofNat 4448966113041, Int.negSucc 3947039264149, Int.ofNat 3606013726928, Int.negSucc 2527468638133, Int.ofNat 1267916187819,
    Int.ofNat 262124286343, Int.negSucc 2106999421623, Int.ofNat 3409584287958, Int.negSucc 4704113391160, Int.ofNat 4647804979773, Int.negSucc 3997354640425, Int.ofNat 1980087078148, Int.ofNat 596186967038,
    Int.negSucc 3122149964079, Int.ofNat 4936382970240, Int.negSucc 4766470348048, Int.ofNat 2961212820353, Int.ofNat 482818964182, Int.negSucc 3521033410090, Int.ofNat 4912735452204, Int.negSucc 3595682966924,
    Int.negSucc 93800938672, Int.ofNat 2950779819190, Int.negSucc 4006461917687, Int.ofNat 1891178392168, Int.ofNat 1681071916399, Int.negSucc 2290517731410, Int.ofNat 1090873987091, Int.ofNat 444596626370,
    Int.negSucc 949523214612, Int.ofNat 144670912418, Int.ofNat 9389158900, Int.negSucc 99574393261, Int.ofNat 99723132462, Int.ofNat 32412188084, Int.ofNat 15047602219, Int.ofNat 12628353028,
    Int.ofNat 1492905537, Int.ofNat 1062497294, Int.ofNat 112271124, Int.ofNat 29356084, Int.ofNat 2930678, Int.ofNat 851522, Int.ofNat 30872, Int.ofNat 33055,
    Int.negSucc 22988, Int.negSucc 92928, Int.negSucc 60086, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1579438944637, Int.negSucc 2867539550563, Int.ofNat 3095895990396, Int.negSucc 2742532211284, Int.ofNat 2871105320259, Int.negSucc 2428326734004, Int.ofNat 2384787859199, Int.negSucc 1812882417483,
    Int.ofNat 1506103346487, Int.negSucc 785302391766, Int.ofNat 154010844645, Int.ofNat 659756040730, Int.negSucc 1557024279458, Int.ofNat 2263876840660, Int.negSucc 3145992245115, Int.ofNat 3378955288196,
    Int.negSucc 3733738860240, Int.ofNat 3097505009222, Int.negSucc 2440638986617, Int.ofNat 908382341703, Int.ofNat 640006481797, Int.negSucc 2248190329599, Int.ofNat 3520470564310, Int.negSucc 3685182716124,
    Int.ofNat 3167524305455, Int.negSucc 1206619251043, Int.negSucc 859480978468, Int.ofNat 2920415767191, Int.negSucc 3718145647370, Int.ofNat 2726188567620, Int.negSucc 800881119093, Int.negSucc 1941130272190,
    Int.ofNat 2956250525424, Int.negSucc 2323380762070, Int.ofNat 497215430071, Int.ofNat 1846332048179, Int.negSucc 1740153914859, Int.ofNat 599818244139, Int.ofNat 463367926363, Int.negSucc 842025487535,
    Int.ofNat 103731834789, Int.ofNat 30034474704, Int.negSucc 92896073701, Int.ofNat 96144826683, Int.ofNat 32145796720, Int.ofNat 14604025360, Int.ofNat 12844306250, Int.ofNat 1504575954,
    Int.ofNat 1123868634, Int.ofNat 120112586, Int.ofNat 32262683, Int.ofNat 3319954, Int.ofNat 933004, Int.negSucc 8955, Int.ofNat 74394, Int.ofNat 9006,
    Int.negSucc 111155, Int.negSucc 75760, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 649644761532, Int.negSucc 1342459842345, Int.ofNat 1395707167101, Int.negSucc 1553751379406, Int.ofNat 1670442206579, Int.negSucc 1943595840079, Int.ofNat 2069586002512, Int.negSucc 2424645923856,
    Int.ofNat 2473072841819, Int.negSucc 2821565326930, Int.ofNat 2668900165418, Int.negSucc 2855769907934, Int.ofNat 2368449160622, Int.negSucc 2205377538872, Int.ofNat 1324667060691, Int.negSucc 706036462999,
    Int.negSucc 408212554711, Int.ofNat 1318759368124, Int.negSucc 2175785445613, Int.ofNat 2837660274528, Int.negSucc 2757168636679, Int.ofNat 2513864573897, Int.negSucc 1224341195713, Int.ofNat 46364835254,
    Int.ofNat 1562961050937, Int.negSucc 2531511627887, Int.ofNat 2686629475155, Int.negSucc 2122391233167, Int.ofNat 333653274058, Int.ofNat 1037197677744, Int.negSucc 2309965859532, Int.ofNat 2153629693699,
    Int.negSucc 801676530225, Int.negSucc 397266699243, Int.ofNat 1687198263259, Int.negSucc 1178056356502, Int.ofNat 168524320573, Int.ofNat 443470710498, Int.negSucc 704625097654, Int.ofNat 58512308128,
    Int.ofNat 51356693315, Int.negSucc 80819112308, Int.ofNat 89589370825, Int.ofNat 31463656380, Int.ofNat 13681842270, Int.ofNat 12607266734, Int.ofNat 1463326784, Int.ofNat 1142741094,
    Int.ofNat 123616836, Int.ofNat 34089557, Int.ofNat 3603462, Int.ofNat 1000309, Int.negSucc 56294, Int.ofNat 111354, Int.ofNat 45000, Int.negSucc 127878,
    Int.negSucc 91880, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1027689116989, Int.ofNat 1794166983601, Int.negSucc 2010693207684, Int.ofNat 1696296226876, Int.negSucc 1855577734224, Int.ofNat 1464559336530, Int.negSucc 1532284580349, Int.ofNat 1039096388885,
    Int.negSucc 967556438478, Int.ofNat 368403021396, Int.negSucc 121116953369, Int.negSucc 529118387731, Int.ofNat 932385869173, Int.negSucc 1481489533289, Int.ofNat 1913395006375, Int.negSucc 2110255091018,
    Int.ofNat 2328365661587, Int.negSucc 1924046572735, Int.ofNat 1685091952946, Int.negSucc 674343156360, Int.negSucc 8436512292, Int.ofNat 1126775808598, Int.negSucc 1775516478811, Int.ofNat 2096912553856,
    Int.negSucc 2030171180402, Int.ofNat 1053975736133, Int.negSucc 239868871672, Int.negSucc 1136513832000, Int.ofNat 1641213094698, Int.negSucc 1671462149361, Int.ofNat 1088770264328, Int.ofNat 268725866665,
    Int.negSucc 791419063921, Int.ofNat 1292521831954, Int.negSucc 680324278351, Int.negSucc 151119290534, Int.ofNat 386704550331, Int.negSucc 550989570661, Int.ofNat 17083501289, Int.ofNat 69695947248,
    Int.negSucc 64960106596, Int.ofNat 80610289856, Int.ofNat 30306853819, Int.ofNat 12373222161, Int.ofNat 11940724332, Int.ofNat 1373928477, Int.ofNat 1116920183, Int.ofNat 122402404,
    Int.ofNat 34631497, Int.ofNat 3734014, Int.ofNat 1053662, Int.negSucc 98650, Int.ofNat 137502, Int.ofNat 79654, Int.negSucc 141514, Int.negSucc 107193,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 424933448272, Int.ofNat 761714207833, Int.negSucc 909823673860, Int.ofNat 896860358585, Int.negSucc 1080258281172, Int.ofNat 1148401309900, Int.negSucc 1327091777899, Int.ofNat 1466273632783,
    Int.negSucc 1577002413084, Int.ofNat 1749824644857, Int.negSucc 1704340612926, Int.ofNat 1838008511587, Int.negSucc 1541803982340, Int.ofNat 1539427155338, Int.negSucc 946809285115, Int.ofNat 736719971990,
    Int.ofNat 59422297025, Int.negSucc 438489714880, Int.ofNat 1135901027025, Int.negSucc 1474426503309, Int.ofNat 1633151873327, Int.negSucc 1637821021470, Int.ofNat 1005025372257, Int.negSucc 593536064594,
    Int.negSucc 460469907114, Int.ofNat 900994639929, Int.negSucc 1405898779904, Int.ofNat 1322101953687, Int.negSucc 677374648552, Int.ofNat 197874574129, Int.ofNat 783106275422, Int.negSucc 802028636608,
    Int.ofNat 799045177747, Int.negSucc 300082791077, Int.negSucc 337590558188, Int.ofNat 304359728722, Int.negSucc 396715862875, Int.negSucc 14345126291, Int.ofNat 82218037526, Int.negSucc 47338260469,
    Int.ofNat 69977143948, Int.ofNat 28611996046, Int.ofNat 10801603866, Int.ofNat 10910602379, Int.ofNat 1245664713, Int.ofNat 1049353944, Int.ofNat 116603965, Int.ofNat 33833752,
    Int.ofNat 3686438, Int.ofNat 1090162, Int.negSucc 124074, Int.ofNat 148002, Int.ofNat 107175, Int.negSucc 150651, Int.negSucc 120319, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 705699011617, Int.negSucc 1222921447465, Int.ofNat 1392166316060, Int.negSucc 1169856260082, Int.ofNat 1321427198638, Int.negSucc 1041525202859, Int.ofNat 1162604363414, Int.negSucc 800179108414,
    Int.ofNat 865996313458, Int.negSucc 410226162244, Int.ofNat 393758781484, Int.ofNat 127785342006, Int.negSucc 235816334154, Int.ofNat 730103322052, Int.negSucc 895043870797, Int.ofNat 1196081949948,
    Int.negSucc 1326624512203, Int.ofNat 1246336464111, Int.negSucc 1229206309907, Int.ofNat 694081875676, Int.negSucc 492727527708, Int.negSucc 286028593529, Int.ofNat 532621342901, Int.negSucc 1044216325614,
    Int.ofNat 1083263889312, Int.negSucc 869824999410, Int.ofNat 634696834592, Int.ofNat 139239836132, Int.negSucc 312513110933, Int.ofNat 821904790977, Int.negSucc 599836503238, Int.ofNat 339345366736,
    Int.negSucc 56470632647, Int.negSucc 399688525465, Int.ofNat 213046738107, Int.negSucc 256335568967, Int.negSucc 32714184324, Int.ofNat 87470011169, Int.negSucc 30016080822, Int.ofNat 58562445306,
    Int.ofNat 26353230959, Int.ofNat 9102634082, Int.ofNat 9614851102, Int.ofNat 1090761925, Int.ofNat 947589001, Int.ofNat 106847993, Int.ofNat 31799932, Int.ofNat 3466111,
    Int.ofNat 1103441, Int.negSucc 125207, Int.ofNat 140836, Int.ofNat 122639, Int.negSucc 154288, Int.negSucc 129944, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 169300398662, Int.negSucc 159128222539, Int.ofNat 378092367761, Int.negSucc 246897109225, Int.ofNat 492417183472, Int.negSucc 416239904952, Int.ofNat 665642733747, Int.negSucc 647199401604,
    Int.ofNat 860888934032, Int.negSucc 893315444264, Int.ofNat 1010544421302, Int.negSucc 1071041683111, Int.ofNat 1017235596501, Int.negSucc 1066403526262, Int.ofNat 782932211097, Int.negSucc 778740124188,
    Int.ofNat 278659975802, Int.negSucc 208096028822, Int.negSucc 365253000763, Int.ofNat 455158366921, Int.negSucc 831160900691, Int.ofNat 848313986341, Int.negSucc 769285139521, Int.ofNat 670381672447,
    Int.negSucc 144723581655, Int.ofNat 38735310987, Int.ofNat 531290507001, Int.negSucc 455771519301, Int.ofNat 576759987564, Int.negSucc 342983784314, Int.ofNat 2101463431, Int.ofNat 63998040246,
    Int.negSucc 368228752385, Int.ofNat 129089754776, Int.negSucc 140607539114, Int.negSucc 38329932734, Int.ofNat 85518212653, Int.negSucc 14748964829, Int.ofNat 47216119650, Int.ofNat 23574739608,
    Int.ofNat 7405116033, Int.ofNat 8168500198, Int.ofNat 922519873, Int.ofNat 822396389, Int.ofNat 94147822, Int.ofNat 28767576, Int.ofNat 3107972, Int.ofNat 1085442,
    Int.negSucc 101849, Int.ofNat 117331, Int.ofNat 123194, Int.negSucc 152018, Int.negSucc 135040, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 446903659031, Int.ofNat 829388857292, Int.negSucc 894995538190, Int.ofNat 814654328236, Int.negSucc 890902094095, Int.ofNat 771078492670, Int.negSucc 859054914948, Int.ofNat 672957657018,
    Int.negSucc 765207902713, Int.ofNat 490676618725, Int.negSucc 573017797380, Int.ofNat 207369764301, Int.negSucc 264712470058, Int.negSucc 154793400849, Int.ofNat 128435469042, Int.negSucc 508821989934,
    Int.ofNat 501441731678, Int.negSucc 705026495074, Int.ofNat 690822915253, Int.negSucc 597038762251, Int.ofNat 563171464756, Int.negSucc 174694131222, Int.ofNat 155122798289, Int.ofNat 328122019407,
    Int.negSucc 264052888115, Int.ofNat 528450088043, Int.negSucc 370016307241, Int.ofNat 252275723696, Int.negSucc 134112115029, Int.negSucc 182860002105, Int.ofNat 95903825074, Int.negSucc 283429952335,
    Int.ofNat 63870993111, Int.negSucc 54927954924, Int.negSucc 34100857825, Int.ofNat 77686055977, Int.negSucc 2724084693, Int.ofNat 36654775274, Int.ofNat 20401048687, Int.ofNat 5815660546,
    Int.ofNat 6687227624, Int.ofNat 753530191, Int.ofNat 685908673, Int.ofNat 79739456, Int.ofNat 25059900, Int.ofNat 2666238, Int.ofNat 1029681, Int.negSucc 61005,
    Int.ofNat 81816, Int.ofNat 108788, Int.negSucc 144096, Int.negSucc 135040, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26731391579, Int.negSucc 261532321989, Int.ofNat 29315326968, Int.negSucc 214203836760, Int.negSucc 42647949442, Int.negSucc 117993452891, Int.negSucc 158941230303, Int.ofNat 26134529423,
    Int.negSucc 307293630225, Int.ofNat 206970167964, Int.negSucc 458939831839, Int.ofNat 393895495549, Int.negSucc 563890344167, Int.ofNat 532379047090, Int.negSucc 558169293370, Int.ofNat 554460761179,
    Int.negSucc 392668418950, Int.ofNat 413091760260, Int.negSucc 82098239515, Int.ofNat 132885256257, Int.ofNat 255817440145, Int.negSucc 162018769753, Int.ofNat 429919047155, Int.negSucc 301210916691,
    Int.ofNat 311082832098, Int.negSucc 209352020919, Int.negSucc 7583428836, Int.negSucc 11112225824, Int.negSucc 235396533657, Int.ofNat 79480182385, Int.negSucc 182795673543, Int.ofNat 21721296975,
    Int.ofNat 766662521, Int.negSucc 24210151333, Int.ofNat 66032778160, Int.ofNat 5555844872, Int.ofNat 27387563165, Int.ofNat 17021688887, Int.ofNat 4409430430, Int.ofNat 5272613552,
    Int.ofNat 594288140, Int.ofNat 549710734, Int.ofNat 64891017, Int.ofNat 21027966, Int.ofNat 2199122, Int.ofNat 934571, Int.negSucc 14386, Int.ofNat 40524,
    Int.ofNat 82176, Int.negSucc 131400, Int.negSucc 129944, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 317073182565, Int.negSucc 771483898835, Int.ofNat 641047985901, Int.negSucc 775092209341, Int.ofNat 656824402147, Int.negSucc 770773617981, Int.ofNat 666660656674, Int.negSucc 736318185884,
    Int.ofNat 646686215362, Int.negSucc 642547420829, Int.ofNat 568220203342, Int.negSucc 463072007017, Int.ofNat 408550720459, Int.negSucc 192151269114, Int.ofNat 169006816871, Int.ofNat 133150864315,
    Int.negSucc 106198302579, Int.ofNat 421364029583, Int.negSucc 327611138052, Int.ofNat 549833497078, Int.negSucc 395834886481, Int.ofNat 437079018592, Int.negSucc 274473417518, Int.ofNat 132510239941,
    Int.negSucc 49581674255, Int.negSucc 168523046755, Int.ofNat 109958198665, Int.negSucc 261510631059, Int.ofNat 104771312740, Int.negSucc 134145832836, Int.ofNat 13074478368, Int.ofNat 20765575039,
    Int.negSucc 23719951430, Int.ofNat 54851252730, Int.ofNat 1928111541, Int.ofNat 20816243369, Int.ofNat 11650410558, Int.ofNat 3270590398, Int.ofNat 3803260866, Int.ofNat 438209152,
    Int.ofNat 414175091, Int.ofNat 50382843, Int.ofNat 16523933, Int.ofNat 1768777, Int.ofNat 731447, Int.ofNat 101908, Int.negSucc 72506, Int.ofNat 140088,
    Int.negSucc 115263, Int.negSucc 120319, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r0_e0_M : List (List Int) := c2_LL_2_r0_e0_p0 ++ c2_LL_2_r0_e0_p1 ++ c2_LL_2_r0_e0_p2 ++ c2_LL_2_r0_e0_p3 ++ c2_LL_2_r0_e0_p4 ++ c2_LL_2_r0_e0_p5 ++ c2_LL_2_r0_e0_p6
private def c2_LL_2_r0_e0 : List (List Int) × Nat := (c2_LL_2_r0_e0_M, 644777803773896)
private def c2_LL_2_r0 : List (List (List Int) × Nat) := [c2_LL_2_r0_e0]

private def c2_LL_2_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 1653304541852474756, Int.negSucc 9105891480187618681, Int.ofNat 20944613149206725470, Int.negSucc 27722533698051945584, Int.ofNat 23402623107318689053, Int.negSucc 11583054883893031721, Int.ofNat 597754437877411177, Int.ofNat 4238863287644037961,
    Int.negSucc 3518457774577606372, Int.ofNat 902673896370207829, Int.ofNat 825015804068427507, Int.negSucc 1130001053597605119, Int.ofNat 731828213727829065, Int.negSucc 314917933494061496, Int.ofNat 96727949872512780, Int.negSucc 21384384772297768,
    Int.ofNat 2617032820840525, Int.ofNat 269474361549206, Int.ofNat 360901672390009, Int.negSucc 608380531300506, Int.ofNat 14756187795247, Int.ofNat 329612796541158, Int.negSucc 89494038087457, Int.negSucc 132577723918205,
    Int.ofNat 57595547155382, Int.ofNat 47018299967965, Int.negSucc 25850812130511, Int.negSucc 15134332955411, Int.ofNat 6693579105687, Int.ofNat 4743505095377, Int.ofNat 1627811279142, Int.negSucc 2299004306953,
    Int.negSucc 1523091110187, Int.ofNat 1697040639091, Int.negSucc 1212731174162, Int.negSucc 1172030994851, Int.ofNat 2479970597871, Int.ofNat 712714465933, Int.negSucc 2034407288238, Int.negSucc 408668913113,
    Int.ofNat 1101383093758, Int.ofNat 208449953262, Int.negSucc 432847369257, Int.negSucc 70236882570, Int.ofNat 124348351681, Int.negSucc 13587362766, Int.negSucc 30143063349, Int.ofNat 50973899157,
    Int.ofNat 21717924747, Int.negSucc 57106577790, Int.negSucc 37424322250, Int.ofNat 44122392687, Int.ofNat 53542348018, Int.negSucc 16804021423, Int.negSucc 54962400870, Int.negSucc 18327777262,
    Int.ofNat 28107826296, Int.ofNat 36732917349, Int.ofNat 16027430752, Int.negSucc 9969590797, Int.negSucc 20572333493, Int.negSucc 14770886617, Int.negSucc 5227227410, Int.ofNat 1440593661,
    Int.ofNat 3910978545, Int.ofNat 3435494081, Int.ofNat 2218880717, Int.ofNat 1156632121, Int.ofNat 509646726, Int.ofNat 200317515, Int.ofNat 67957555, Int.ofNat 21459242,
    Int.ofNat 5877847, Int.ofNat 1539951, Int.ofNat 352909, Int.ofNat 80036, Int.ofNat 16503, Int.ofNat 3620, Int.ofNat 782, Int.ofNat 189
],
  [
    Int.negSucc 20929536088926239430, Int.ofNat 47898511450388916482, Int.negSucc 58230633533378440837, Int.ofNat 58042129035216575527, Int.negSucc 41295772605430290564, Int.ofNat 16392603366620090725, Int.ofNat 2854284224131237053, Int.negSucc 9444709169939245964,
    Int.ofNat 6443883906265067829, Int.negSucc 1080514811909817683, Int.negSucc 1963717542950063386, Int.ofNat 2252422502928537426, Int.negSucc 1362773448129416824, Int.ofNat 555983749776807911, Int.negSucc 161431573040065296, Int.ofNat 33094214945830550,
    Int.negSucc 3126565944544171, Int.negSucc 753758707645942, Int.negSucc 792295503135513, Int.ofNat 1188071092393293, Int.ofNat 48892330771944, Int.negSucc 673126847596888, Int.ofNat 155066260783880, Int.ofNat 272588515501098,
    Int.negSucc 106803200122381, Int.negSucc 94685030645024, Int.ofNat 38843345348403, Int.ofNat 35361120108968, Int.negSucc 11744908054629, Int.negSucc 14170174687285, Int.ofNat 5897115372524, Int.ofNat 3351330334557,
    Int.negSucc 799540430595, Int.ofNat 1545105795283, Int.negSucc 4301771401283, Int.negSucc 2478244906943, Int.ofNat 5731254737446, Int.ofNat 1872482427999, Int.negSucc 4171296024411, Int.negSucc 1096472425399,
    Int.ofNat 2077263738770, Int.ofNat 512391939219, Int.negSucc 726762631238, Int.negSucc 137983868070, Int.ofNat 152806374630, Int.negSucc 62042849978, Int.negSucc 2136000621, Int.ofNat 138155684353,
    Int.ofNat 6859553516, Int.negSucc 141742154221, Int.negSucc 47876936521, Int.ofNat 104161101716, Int.ofNat 85400137230, Int.negSucc 37406971506, Int.negSucc 95709365824, Int.negSucc 41236365107,
    Int.ofNat 51803854407, Int.ofNat 79108598780, Int.ofNat 30249412332, Int.negSucc 21860060733, Int.negSucc 39433390272, Int.negSucc 30101526107, Int.negSucc 10423164549, Int.ofNat 3256042283,
    Int.ofNat 7630042832, Int.ofNat 6937244981, Int.ofNat 4410760564, Int.ofNat 2289765524, Int.ofNat 1022613718, Int.ofNat 391677932, Int.ofNat 137130131, Int.ofNat 41585076,
    Int.ofNat 11899561, Int.ofNat 2964070, Int.ofNat 715601, Int.ofNat 153347, Int.ofNat 33481, Int.ofNat 6934, Int.ofNat 1587, Int.ofNat 364
],
  [
    Int.ofNat 45645857461302299953, Int.negSucc 86230913802430713230, Int.ofNat 70649486101105436890, Int.negSucc 45793833416213100041, Int.ofNat 17910743973259678774, Int.ofNat 3615860431815058754, Int.negSucc 12690901360277313102, Int.ofNat 10679387116599175444,
    Int.negSucc 4111819611829398140, Int.negSucc 1028224435673176585, Int.ofNat 2723154061098088627, Int.negSucc 2133796346256802056, Int.ofNat 1045069448579779274, Int.negSucc 347306307150481791, Int.ofNat 76824030666062548, Int.negSucc 9113312991636418,
    Int.negSucc 1703663456734382, Int.ofNat 1078995968964197, Int.ofNat 1035101643989901, Int.negSucc 1091778608021831, Int.negSucc 250406751192689, Int.ofNat 679265988881807, Int.negSucc 50996632215156, Int.negSucc 300717104023289,
    Int.ofNat 69618630141408, Int.ofNat 112364032316465, Int.negSucc 36917102439687, Int.negSucc 36426639587802, Int.ofNat 8429363008015, Int.ofNat 11053064759976, Int.ofNat 4893223519896, Int.negSucc 4826766898669,
    Int.negSucc 3408824063207, Int.ofNat 3163015162625, Int.negSucc 2493361117046, Int.negSucc 1981757740177, Int.ofNat 5096940188751, Int.ofNat 1134176343987, Int.negSucc 4166055180389, Int.negSucc 657708627192,
    Int.ofNat 2252353462429, Int.ofNat 354958642769, Int.negSucc 883394213346, Int.negSucc 125479658865, Int.ofNat 249573589649, Int.negSucc 27194768208, Int.negSucc 54388853986, Int.ofNat 100123737294,
    Int.ofNat 36276792760, Int.negSucc 114033328766, Int.negSucc 69061673082, Int.ofNat 89904016885, Int.ofNat 103983093763, Int.negSucc 36347844890, Int.negSucc 110010195733, Int.negSucc 34312172958,
    Int.ofNat 58547233638, Int.ofNat 73133412013, Int.ofNat 30183614907, Int.negSucc 21060640521, Int.negSucc 41259339304, Int.negSucc 29093736526, Int.negSucc 9901355204, Int.ofNat 3164203241,
    Int.ofNat 7874654038, Int.ofNat 6823997872, Int.ofNat 4365985146, Int.ofNat 2263147441, Int.ofNat 991594247, Int.ofNat 387771425, Int.ofNat 131022695, Int.ofNat 41139587,
    Int.ofNat 11236202, Int.ofNat 2924862, Int.ofNat 669310, Int.ofNat 150855, Int.ofNat 31166, Int.ofNat 6820, Int.ofNat 1485, Int.ofNat 359
],
  [
    Int.negSucc 32544393483762689971, Int.ofNat 53990955827946903298, Int.negSucc 26335272756744007000, Int.negSucc 4347847072519973715, Int.ofNat 24656000021968527865, Int.negSucc 28750354033103226598, Int.ofNat 20272457802555430855, Int.negSucc 7969620390486953359,
    Int.negSucc 871566363162878784, Int.ofNat 4031381974146270148, Int.negSucc 3368511569086384638, Int.ofNat 1668557302212408511, Int.negSucc 497563959476957900, Int.ofNat 50012939651385926, Int.ofNat 27670223358650296, Int.negSucc 16266780431687953,
    Int.ofNat 5722221083983877, Int.negSucc 810494465148619, Int.negSucc 1467389565176401, Int.ofNat 860113628048440, Int.ofNat 594468147090675, Int.negSucc 664680083542444, Int.negSucc 106559241299300, Int.ofNat 323882597212746,
    Int.negSucc 9595593910554, Int.negSucc 125796750935289, Int.ofNat 6890669076574, Int.ofNat 46557589946805, Int.negSucc 1700001671149, Int.negSucc 16102036789760, Int.ofNat 2671531245048, Int.ofNat 2776664659662,
    Int.ofNat 312143480483, Int.ofNat 1859395815038, Int.negSucc 4687823182808, Int.negSucc 2189951901685, Int.ofNat 5853916918118, Int.ofNat 1412681337298, Int.negSucc 4215520023486, Int.negSucc 762377882679,
    Int.ofNat 2103626509105, Int.ofNat 344888251089, Int.negSucc 743380177952, Int.negSucc 73933709021, Int.ofNat 158630730889, Int.negSucc 82286970211, Int.ofNat 270107458, Int.ofNat 145766914313,
    Int.ofNat 633793622, Int.negSucc 148371274862, Int.negSucc 41427667200, Int.ofNat 112680974139, Int.ofNat 81217978247, Int.negSucc 46779997169, Int.negSucc 95510878948, Int.negSucc 34385705071,
    Int.ofNat 55228286841, Int.ofNat 77948199427, Int.ofNat 27248552766, Int.negSucc 24371294393, Int.negSucc 39720372754, Int.negSucc 29007366877, Int.negSucc 9415396112, Int.ofNat 3819502996,
    Int.ofNat 7748898760, Int.ofNat 6822296708, Int.ofNat 4275225469, Int.ofNat 2188790196, Int.ofNat 967575747, Int.ofNat 367125384, Int.ofNat 127166898, Int.ofNat 38302572,
    Int.ofNat 10826773, Int.ofNat 2684857, Int.ofNat 639650, Int.ofNat 137041, Int.ofNat 29637, Int.ofNat 6197, Int.ofNat 1420, Int.ofNat 330
],
  [
    Int.negSucc 17274406104472613951, Int.ofNat 42048469841637628702, Int.negSucc 57704940283353944379, Int.ofNat 67004925687191576318, Int.negSucc 60091112152715352839, Int.ofNat 39131654989300500095, Int.negSucc 15077998062826638631, Int.negSucc 1652418079199591959,
    Int.ofNat 7740680395881116224, Int.negSucc 6490433127369990712, Int.ofNat 3072261027402502678, Int.negSucc 658503343184364269, Int.negSucc 210780657667493821, Int.ofNat 245794604007918352, Int.negSucc 107058186173613768, Int.ofNat 29159702171117911,
    Int.negSucc 6051359683590059, Int.negSucc 394837537998822, Int.ofNat 1960843361353134, Int.negSucc 397404172419835, Int.negSucc 1012389079984414, Int.ofNat 546785918418679, Int.ofNat 345822853055101, Int.negSucc 329903800869217,
    Int.negSucc 85323820080935, Int.ofNat 141852125381427, Int.ofNat 15828908125376, Int.negSucc 47216302667979, Int.negSucc 8871214896838, Int.ofNat 13465961075439, Int.ofNat 10106640118673, Int.negSucc 4824346341237,
    Int.negSucc 4385485890448, Int.ofNat 2270409879021, Int.negSucc 2735020034630, Int.negSucc 848414696591, Int.ofNat 5461124314749, Int.ofNat 255038431025, Int.negSucc 4397939651080, Int.negSucc 179110996241,
    Int.ofNat 2362033987220, Int.ofNat 168223930314, Int.negSucc 918103479539, Int.negSucc 79273737953, Int.ofNat 245223593524, Int.negSucc 27781868805, Int.negSucc 34196395901, Int.ofNat 94472515661,
    Int.ofNat 13529431347, Int.negSucc 112987561372, Int.negSucc 50548015569, Int.ofNat 94396445415, Int.ofNat 93471103765, Int.negSucc 44350455421, Int.negSucc 109252889270, Int.negSucc 27135304039,
    Int.ofNat 65065322684, Int.ofNat 71832713909, Int.ofNat 24503922269, Int.negSucc 24300570528, Int.negSucc 41415313255, Int.negSucc 27686618859, Int.negSucc 8270971717, Int.ofNat 3972697906,
    Int.ofNat 8000657009, Int.ofNat 6671202114, Int.ofNat 4151597871, Int.ofNat 2116287101, Int.ofNat 911896407, Int.ofNat 351132568, Int.ofNat 117244170, Int.ofNat 36180584,
    Int.ofNat 9799468, Int.ofNat 2501126, Int.ofNat 570055, Int.ofNat 126119, Int.ofNat 26228, Int.ofNat 5705, Int.ofNat 1269, Int.ofNat 308
],
  [
    Int.ofNat 56698153772006155964, Int.negSucc 112562039766602275140, Int.ofNat 106071490341133366293, Int.negSucc 87129377439051974263, Int.ofNat 55615014295288087758, Int.negSucc 21006451388465192533, Int.negSucc 4400261837773229249, Int.ofNat 14620091085612121902,
    Int.negSucc 12747575184821586492, Int.ofNat 6345147637594186561, Int.negSucc 1274218577684757796, Int.negSucc 777036901417404642, Int.ofNat 865319564340262522, Int.negSucc 422389454342351397, Int.ofNat 124714300959030186, Int.negSucc 23797253734389902,
    Int.ofNat 2766159397557991, Int.ofNat 2174032802190601, Int.negSucc 2208221115079131, Int.negSucc 399652743456376, Int.ofNat 1440018627432941, Int.negSucc 275580732678477, Int.negSucc 612757055429971, Int.ofNat 267773377932470,
    Int.ofNat 206156061935003, Int.negSucc 133735397320020, Int.negSucc 68956628353214, Int.ofNat 52136810189702, Int.ofNat 21961007135273, Int.negSucc 14941404108328, Int.negSucc 4331689826547, Int.ofNat 284585857884,
    Int.ofNat 2340031664351, Int.ofNat 2699043400233, Int.negSucc 5143011862621, Int.negSucc 1550032032450, Int.ofNat 5843136462010, Int.ofNat 415219420197, Int.negSucc 4155237278486, Int.negSucc 50253430126,
    Int.ofNat 2092726156822, Int.negSucc 7272175673, Int.negSucc 758078822749, Int.ofNat 57084955716, Int.ofNat 168452382090, Int.negSucc 119784785035, Int.ofNat 3281555708, Int.ofNat 156510827619,
    Int.negSucc 10485027537, Int.negSucc 157672351567, Int.negSucc 28760834074, Int.ofNat 127117700267, Int.ofNat 72255805807, Int.negSucc 64571305121, Int.negSucc 94215142057, Int.negSucc 20234039602,
    Int.ofNat 61558553129, Int.ofNat 74709134894, Int.ofNat 21112634888, Int.negSucc 28987873347, Int.negSucc 40001105247, Int.negSucc 26704129445, Int.negSucc 7433677605, Int.ofNat 4847305687,
    Int.ofNat 7927553733, Int.ofNat 6572128738, Int.ofNat 4004134137, Int.ofNat 1995145957, Int.ofNat 863904437, Int.ofNat 321821069, Int.ofNat 109053915, Int.ofNat 32417861,
    Int.ofNat 8935274, Int.ofNat 2197342, Int.ofNat 509572, Int.ofNat 109255, Int.ofNat 23210, Int.ofNat 4959, Int.ofNat 1139, Int.ofNat 272
],
  [
    Int.negSucc 50666430358090577648, Int.ofNat 95184177995686983891, Int.negSucc 76379032630249493617, Int.ofNat 46487332092671611339, Int.negSucc 12770690373573047306, Int.negSucc 13622710561077885853, Int.ofNat 24829227517329289882, Int.negSucc 21617535941893935634,
    Int.ofNat 11596225988462472894, Int.negSucc 2711434175552892508, Int.negSucc 1545763752150390953, Int.ofNat 2058736660167279103, Int.negSucc 1170265971149116967, Int.ofNat 400315139093520763, Int.negSucc 79698799621324542, Int.ofNat 8112284147235724,
    Int.ofNat 1102458258594126, Int.negSucc 3721110331278817, Int.ofNat 1843351956970036, Int.ofNat 1544980153351285, Int.negSucc 1679089443467533, Int.negSucc 234790494257618, Int.ofNat 880659553813135, Int.negSucc 116401595294082,
    Int.negSucc 342483178958285, Int.ofNat 95902053481742, Int.ofNat 112754204051707, Int.negSucc 35336062027015, Int.negSucc 40404455651760, Int.ofNat 8828686437993, Int.ofNat 18326028441844, Int.negSucc 2443430413072,
    Int.negSucc 5295529889476, Int.ofNat 220251275815, Int.negSucc 3304858599610, Int.ofNat 1097531805485, Int.ofNat 5891401106933, Int.negSucc 1168241120535, Int.negSucc 4565993064072, Int.ofNat 589987667275,
    Int.ofNat 2405431647163, Int.negSucc 136816674086, Int.negSucc 911889363705, Int.ofNat 153375173, Int.ofNat 214794150571, Int.negSucc 30934830127, Int.ofNat 6803826052, Int.ofNat 85017495596,
    Int.negSucc 27590899705, Int.negSucc 109847447524, Int.negSucc 16597002068, Int.ofNat 100315742764, Int.ofNat 72310685150, Int.negSucc 56879858154, Int.negSucc 104665866026, Int.negSucc 14785209381,
    Int.ofNat 74209397482, Int.ofNat 68679502816, Int.ofNat 14940152168, Int.negSucc 29250773733, Int.negSucc 41075508788, Int.negSucc 25156453168, Int.negSucc 5667423108, Int.ofNat 5182709091,
    Int.ofNat 8110196581, Int.ofNat 6381559391, Int.ofNat 3799558268, Int.ofNat 1883655479, Int.ofNat 790046938, Int.ofNat 296247610, Int.ofNat 97053221, Int.ofNat 29064648,
    Int.ofNat 7769279, Int.ofNat 1916826, Int.ofNat 434545, Int.ofNat 93244, Int.ofNat 19668, Int.ofNat 4251, Int.ofNat 982, Int.ofNat 239
],
  [
    Int.ofNat 12938621684616830928, Int.negSucc 20320220130645781128, Int.ofNat 5171946682575713354, Int.ofNat 14532380026585994065, Int.negSucc 30775056077329056132, Int.ofNat 36375578302727411872, Int.negSucc 29883755379496339550, Int.ofNat 16582314078269158735,
    Int.negSucc 4197753455863498097, Int.negSucc 2556129287083215215, Int.ofNat 3834051971267619483, Int.negSucc 2477309901577320817, Int.ofNat 975608139553877719, Int.negSucc 217560055030290914, Int.ofNat 15136972821587439, Int.ofNat 2437913550395077,
    Int.negSucc 3071946994831181, Int.ofNat 4634936997710764, Int.negSucc 614735754594765, Int.negSucc 2871728165701956, Int.ofNat 1508613666408523, Int.ofNat 968240453784155, Int.negSucc 1011132904588526, Int.negSucc 175569986770491,
    Int.ofNat 458319189163221, Int.negSucc 4336888623652, Int.negSucc 172619538838100, Int.ofNat 14018048216503, Int.ofNat 54952832963871, Int.ofNat 245615384563, Int.negSucc 13151106752804, Int.negSucc 6569363049495,
    Int.ofNat 4134563225617, Int.ofNat 4264430031354, Int.negSucc 4892447945379, Int.negSucc 401166784688, Int.ofNat 5190653984505, Int.negSucc 1220832221728, Int.negSucc 3712296757246, Int.ofNat 1072746027379,
    Int.ofNat 1926435862586, Int.negSucc 546730766256, Int.negSucc 735335346430, Int.ofNat 247260387224, Int.ofNat 177856906859, Int.negSucc 163667725428, Int.ofNat 3951958335, Int.ofNat 159671604848,
    Int.negSucc 23964432289, Int.negSucc 160733811185, Int.negSucc 10505796787, Int.ofNat 141324292527, Int.ofNat 57509970037, Int.negSucc 87980008986, Int.negSucc 90061209680, Int.ofNat 1510804382,
    Int.ofNat 69629222677, Int.ofNat 67745356688, Int.ofNat 11705715872, Int.negSucc 34826900434, Int.negSucc 39710989388, Int.negSucc 23035503163, Int.negSucc 4576260466, Int.ofNat 6143457409,
    Int.ofNat 8056939853, Int.ofNat 6156107667, Int.ofNat 3601730430, Int.ofNat 1725874622, Int.ofNat 723913395, Int.ofNat 262642866, Int.ofNat 85989241, Int.ofNat 25090667,
    Int.ofNat 6647174, Int.ofNat 1616629, Int.ofNat 359712, Int.ofNat 77470, Int.ofNat 16084, Int.ofNat 3567, Int.ofNat 826, Int.ofNat 204
]
]

private def c2_LL_2_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 18017748169366911397, Int.negSucc 37930874703874789748, Int.ofNat 42188796899696828713, Int.negSucc 45019195638251665100, Int.ofNat 42168223234140060708, Int.negSucc 31978741244835806539, Int.ofNat 17259347609094687849, Int.negSucc 3676472113875451513,
    Int.negSucc 4275725501884837496, Int.ofNat 6028119939567244979, Int.negSucc 4205893374837966908, Int.ofNat 1850822228626871262, Int.negSucc 465063615778778202, Int.ofNat 23875472379971041, Int.ofNat 15519205224265543, Int.negSucc 900554412999630,
    Int.ofNat 4341140600105349, Int.negSucc 4807769914224224, Int.negSucc 1623626119300509, Int.ofNat 3984139173798890, Int.negSucc 656639696550897, Int.negSucc 1829051089366586, Int.ofNat 890010901625350, Int.ofNat 572154947067874,
    Int.negSucc 493338679975926, Int.negSucc 144349371573049, Int.ofNat 196826688274188, Int.ofNat 41848836090569, Int.negSucc 69444700063589, Int.negSucc 15019681236462, Int.ofNat 23449431643842, Int.ofNat 5061407790139,
    Int.negSucc 3965412916641, Int.negSucc 3231884837687, Int.negSucc 4524198160382, Int.ofNat 3567126956917, Int.ofNat 6047045025370, Int.negSucc 2870313175610, Int.negSucc 4294729113419, Int.ofNat 1517423710150,
    Int.ofNat 2156976040001, Int.negSucc 521279418296, Int.negSucc 767090471591, Int.ofNat 110883887798, Int.ofNat 127142672900, Int.negSucc 41078361084, Int.ofNat 74969864095, Int.ofNat 73445978925,
    Int.negSucc 87810829201, Int.negSucc 103466833371, Int.ofNat 34493576268, Int.ofNat 105494730322, Int.ofNat 36663974445, Int.negSucc 72441950395, Int.negSucc 91664247461, Int.ofNat 2959033478,
    Int.ofNat 83053013282, Int.ofNat 62314609426, Int.ofNat 1756908430, Int.negSucc 35130593203, Int.negSucc 39452244964, Int.negSucc 21314944043, Int.negSucc 2313106444, Int.ofNat 6584235163,
    Int.ofNat 8076051922, Int.ofNat 5917659432, Int.ofNat 3324213734, Int.ofNat 1584716473, Int.ofNat 641171900, Int.ofNat 231246657, Int.ofNat 73884575, Int.ofNat 21164288,
    Int.ofNat 5563887, Int.ofNat 1306123, Int.ofNat 294795, Int.ofNat 60717, Int.ofNat 13160, Int.ofNat 2845, Int.ofNat 692, Int.ofNat 168
],
  [
    Int.negSucc 22415425837702058985, Int.ofNat 43942757497635354764, Int.negSucc 40735526580371222481, Int.ofNat 34083181241029427515, Int.negSucc 23608149885644355674, Int.ofNat 10965193698802921311, Int.ofNat 346264000720541885, Int.negSucc 7030127815037708157,
    Int.ofNat 8238031570592565385, Int.negSucc 5871314323735737060, Int.ofNat 2781905285412395731, Int.negSucc 767867757195981360, Int.ofNat 30070640271878740, Int.ofNat 48296410808924349, Int.negSucc 1723634142046938, Int.negSucc 2539654590433131,
    Int.negSucc 7684554263037854, Int.ofNat 3431029931642392, Int.ofNat 4745975144549763, Int.negSucc 4182309589793442, Int.negSucc 977781113086743, Int.ofNat 2505423713540930, Int.negSucc 350120994010638, Int.negSucc 1022101906171622,
    Int.ofNat 383293845227225, Int.ofNat 332948774280864, Int.negSucc 188003042675445, Int.negSucc 101352341168790, Int.ofNat 62762675485167, Int.ofNat 38832726061324, Int.negSucc 13613178933633, Int.negSucc 18687736129281,
    Int.ofNat 2503293903864, Int.ofNat 5922895410929, Int.negSucc 2696710582984, Int.ofNat 1576089499623, Int.ofNat 3289039126763, Int.negSucc 3478048590968, Int.negSucc 2582215932466, Int.ofNat 2501662346037,
    Int.ofNat 1473261746802, Int.negSucc 1193663774692, Int.negSucc 631243365312, Int.ofNat 451117126231, Int.ofNat 178389545533, Int.negSucc 187146082701, Int.ofNat 367551633, Int.ofNat 136508555914,
    Int.negSucc 36966332102, Int.negSucc 143002354679, Int.ofNat 12263678785, Int.ofNat 144530171334, Int.ofNat 35901758905, Int.negSucc 110915672886, Int.negSucc 80552573892, Int.ofNat 29777433174,
    Int.ofNat 77421455046, Int.ofNat 55176811753, Int.negSucc 842770844, Int.negSucc 40462040492, Int.negSucc 38082766111, Int.negSucc 17941592284, Int.negSucc 1056925901, Int.ofNat 7429258754,
    Int.ofNat 7998533261, Int.ofNat 5550810700, Int.ofNat 3083470647, Int.ofNat 1406690066, Int.ofNat 564544038, Int.ofNat 198178155, Int.ofNat 61785680, Int.ofNat 17625695,
    Int.ofNat 4414125, Int.ofNat 1060940, Int.ofNat 223197, Int.ofNat 48710, Int.ofNat 9905, Int.ofNat 2328, Int.ofNat 547, Int.ofNat 140
],
  [
    Int.ofNat 9795100952997693524, Int.negSucc 18167497455085929324, Int.ofNat 13989265609295064571, Int.negSucc 7526746423238001205, Int.ofNat 27143375366847221, Int.ofNat 6468045256754957136, Int.negSucc 9943560308069495168, Int.ofNat 9674850339697637889,
    Int.negSucc 6771475617451077677, Int.ofNat 3335256313722699889, Int.negSucc 974408520101249058, Int.ofNat 20240253519090989, Int.ofNat 94891749029950405, Int.negSucc 7662762468317343, Int.negSucc 16319676493840758, Int.negSucc 5113363177440121,
    Int.ofNat 10976018912823465, Int.ofNat 1252132860081510, Int.negSucc 7794894329455958, Int.ofNat 2638475460147334, Int.ofNat 3139005142503639, Int.negSucc 2551798378742657, Int.negSucc 610401642683642, Int.ofNat 1316543445650296,
    Int.negSucc 62689312121663, Int.negSucc 516907486528602, Int.ofNat 95301588232640, Int.ofNat 181062094484816, Int.negSucc 41405576477315, Int.negSucc 57520571990327, Int.ofNat 9423603867342, Int.ofNat 16188194303847,
    Int.ofNat 3542520999089, Int.negSucc 6584639355889, Int.negSucc 6598611303683, Int.ofNat 5414333512541, Int.ofNat 5293008165511, Int.negSucc 4156474362149, Int.negSucc 3042934475821, Int.ofNat 2286371823970,
    Int.ofNat 1329545578125, Int.negSucc 886871207477, Int.negSucc 374207401473, Int.ofNat 240886709719, Int.negSucc 42625598308, Int.negSucc 65276217159, Int.ofNat 166341591801, Int.ofNat 64421715295,
    Int.negSucc 158840154221, Int.negSucc 93679290955, Int.ofNat 98485224814, Int.ofNat 107221666975, Int.negSucc 14805029945, Int.negSucc 88427812558, Int.negSucc 65344402736, Int.ofNat 25651697678,
    Int.ofNat 87215831225, Int.ofNat 51168856240, Int.negSucc 13944690039, Int.negSucc 40696538340, Int.negSucc 35715234471, Int.negSucc 16077176697, Int.ofNat 1409539068, Int.ofNat 7890159219,
    Int.ofNat 7768044286, Int.ofNat 5255056499, Int.ofNat 2755021895, Int.ofNat 1247624030, Int.ofNat 483491143, Int.ofNat 165296950, Int.ofNat 51286691, Int.ofNat 13812918,
    Int.ofNat 3565621, Int.ofNat 782456, Int.ofNat 176713, Int.ofNat 34752, Int.ofNat 7907, Int.ofNat 1735, Int.ofNat 450, Int.ofNat 109
],
  [
    Int.ofNat 1982580082597467670, Int.negSucc 4668318254593889008, Int.ofNat 6549830358770437318, Int.negSucc 8930711645782721840, Int.ofNat 10782632008656480845, Int.negSucc 11090078688163959532, Int.ofNat 9434552551492133660, Int.negSucc 6377582817785257502,
    Int.ofNat 3175653391745236911, Int.negSucc 943036499068218906, Int.negSucc 13339982316487347, Int.ofNat 130680199668076928, Int.negSucc 11353043855370366, Int.negSucc 33833037117641745, Int.ofNat 3069166790687189, Int.ofNat 18510840074365969,
    Int.negSucc 6957811788922086, Int.negSucc 8925096984097032, Int.ofNat 8380746267440622, Int.ofNat 1083503814935140, Int.negSucc 4952983242197027, Int.ofNat 1503304636990749, Int.ofNat 1801725873508448, Int.negSucc 1249440215619927,
    Int.negSucc 436003639724870, Int.ofNat 592207881263456, Int.ofNat 75185767656500, Int.negSucc 221960157582467, Int.negSucc 18952476436307, Int.ofNat 79544449520045, Int.ofNat 12100406566569, Int.negSucc 27742268734951,
    Int.negSucc 6680143697348, Int.ofNat 4634665346546, Int.ofNat 2236945332736, Int.ofNat 4834420425118, Int.negSucc 4479328554, Int.negSucc 5939601175469, Int.negSucc 710089634712, Int.ofNat 3797870694463,
    Int.ofNat 688985150884, Int.negSucc 1695811587279, Int.negSucc 415469666464, Int.ofNat 556566935045, Int.ofNat 155569228852, Int.negSucc 143515712404, Int.negSucc 3701689856, Int.ofNat 63071749838,
    Int.negSucc 48753639447, Int.negSucc 86985422473, Int.ofNat 38475445146, Int.ofNat 122076015829, Int.ofNat 6684012745, Int.negSucc 122997127008, Int.negSucc 62790576744, Int.ofNat 60574856339,
    Int.ofNat 81899418759, Int.ofNat 35815906324, Int.negSucc 15755485449, Int.negSucc 44004501303, Int.negSucc 34303500541, Int.negSucc 11628880440, Int.ofNat 2746356060, Int.ofNat 8383449471,
    Int.ofNat 7618826612, Int.ofNat 4760125213, Int.ofNat 2482439422, Int.ofNat 1070077268, Int.ofNat 404964602, Int.ofNat 136934879, Int.ofNat 39944364, Int.ofNat 11119259,
    Int.ofNat 2581098, Int.ofNat 614669, Int.ofNat 120703, Int.ofNat 27165, Int.ofNat 5497, Int.ofNat 1400, Int.ofNat 336, Int.ofNat 89
],
  [
    Int.negSucc 5516228254691222173, Int.ofNat 11051193949746435861, Int.negSucc 10987072033663915686, Int.ofNat 10531986361333670212, Int.negSucc 9353458366093546101, Int.ofNat 7340660316341988431, Int.negSucc 4796649493669661755, Int.ofNat 2371158527959901011,
    Int.negSucc 689321239749996561, Int.negSucc 47945579010621990, Int.ofNat 125782331927941012, Int.negSucc 1258095734585576, Int.negSucc 49125065619075410, Int.ofNat 10786969922754151, Int.ofNat 25392602567852796, Int.negSucc 17808023461928109,
    Int.negSucc 6747084834033634, Int.ofNat 14497934922634916, Int.negSucc 4064093619625790, Int.negSucc 5869425253424164, Int.ofNat 5030464537346791, Int.ofNat 703265855987530, Int.negSucc 2681242228920527, Int.ofNat 590692921022862,
    Int.ofNat 989888121705037, Int.negSucc 473918953840586, Int.negSucc 302052231215856, Int.ofNat 214261636398370, Int.ofNat 92838549978226, Int.negSucc 69608253409860, Int.negSucc 37092039046606, Int.ofNat 16265425329476,
    Int.ofNat 18462449414062, Int.negSucc 4819594817686, Int.negSucc 8285566726500, Int.ofNat 4445359138110, Int.ofNat 2602484118628, Int.negSucc 3951430086997, Int.negSucc 314132402147, Int.ofNat 2429681883562,
    Int.negSucc 248262192555, Int.negSucc 1081973019879, Int.ofNat 295218031169, Int.ofNat 364197435145, Int.negSucc 273361147794, Int.negSucc 109585394422, Int.ofNat 249678897183, Int.ofNat 64087050960,
    Int.negSucc 214211078626, Int.negSucc 81070153234, Int.ofNat 158610376073, Int.ofNat 102203087545, Int.negSucc 76005034360, Int.negSucc 100658611814, Int.negSucc 23299374100, Int.ofNat 51387402727,
    Int.ofNat 81533350133, Int.ofNat 33998120583, Int.negSucc 29801517550, Int.negSucc 44247485681, Int.negSucc 29326471621, Int.negSucc 9623966557, Int.ofNat 4958740690, Int.ofNat 8772416018,
    Int.ofNat 7097816317, Int.ofNat 4403375097, Int.ofNat 2138667248, Int.ofNat 907020789, Int.ofNat 335149220, Int.ofNat 106683951, Int.ofNat 32083097, Int.ofNat 7955285,
    Int.ofNat 2019075, Int.ofNat 406468, Int.ofNat 92999, Int.ofNat 17606, Int.ofNat 4336, Int.ofNat 987, Int.ofNat 272, Int.ofNat 64
],
  [
    Int.ofNat 3824514917971290347, Int.negSucc 7450309539330361843, Int.ofNat 6839351721102276691, Int.negSucc 5801113037929313299, Int.ofNat 4393006497940814154, Int.negSucc 2811149593777585895, Int.ofNat 1374547646228947552, Int.negSucc 387280191263709191,
    Int.negSucc 44362261386645839, Int.ofNat 74211248242430292, Int.ofNat 20879592649465754, Int.negSucc 52723885941886842, Int.ofNat 8618227934341260, Int.ofNat 33328906867490009, Int.negSucc 27807122419634382, Int.negSucc 3333547775853801,
    Int.ofNat 19866422483853097, Int.negSucc 11096518673066375, Int.negSucc 4499480792303230, Int.ofNat 8796244578204906, Int.negSucc 2362293004894773, Int.negSucc 3309145159854694, Int.ofNat 2554798428806812, Int.ofNat 578471153607469,
    Int.negSucc 1297892465401195, Int.ofNat 81886128009124, Int.ofNat 503488328822197, Int.negSucc 99893117473985, Int.negSucc 177313120623344, Int.ofNat 44095274825990, Int.ofNat 60065737515897, Int.negSucc 10580698233176,
    Int.negSucc 20048069646638, Int.negSucc 4965328268217, Int.ofNat 7525134644115, Int.ofNat 9207120924513, Int.negSucc 3338912946456, Int.negSucc 7360108094721, Int.ofNat 1306612878892, Int.ofNat 4035254495913,
    Int.negSucc 247915492489, Int.negSucc 1597766000853, Int.negSucc 100990310094, Int.ofNat 394159921866, Int.ofNat 87213795181, Int.ofNat 16500384806, Int.ofNat 6952665901, Int.negSucc 74489100325,
    Int.negSucc 63958035410, Int.ofNat 17119108316, Int.ofNat 67813624150, Int.ofNat 61057052913, Int.negSucc 29960858224, Int.negSucc 110946937404, Int.negSucc 34237123482, Int.ofNat 85925067111,
    Int.ofNat 79123861136, Int.ofNat 10462039841, Int.negSucc 31198605485, Int.negSucc 43492614196, Int.negSucc 27794564104, Int.negSucc 4701659006, Int.ofNat 6282255609, Int.ofNat 8715997254,
    Int.ofNat 6835448728, Int.ofNat 3829763389, Int.ofNat 1851020047, Int.ofNat 750673306, Int.ofNat 263074131, Int.ofNat 85546979, Int.ofNat 22838975, Int.ofNat 6209780,
    Int.ofNat 1305692, Int.ofNat 310617, Int.ofNat 56711, Int.ofNat 13582, Int.ofNat 2835, Int.ofNat 792, Int.ofNat 192, Int.ofNat 51
],
  [
    Int.negSucc 1569883639071900801, Int.ofNat 2996920859622467899, Int.negSucc 2587859622458626327, Int.ofNat 1976026826484791643, Int.negSucc 1275107424573958393, Int.ofNat 635025956494933870, Int.negSucc 191702594574590273, Int.negSucc 2590943347645921,
    Int.ofNat 12036285433161157, Int.ofNat 32531700896826102, Int.negSucc 34790199292416022, Int.negSucc 8366780945433040, Int.ofNat 42339897721380706, Int.negSucc 32548862900796736, Int.negSucc 2861057667419789, Int.ofNat 24962568870163259,
    Int.negSucc 18153572252482740, Int.negSucc 1660628241789992, Int.ofNat 11841562527959621, Int.negSucc 6742125556145677, Int.negSucc 2419018406420750, Int.ofNat 4754311159636865, Int.negSucc 1016663597679848, Int.negSucc 1826576650901530,
    Int.ofNat 1074155239803247, Int.ofNat 476722288893652, Int.negSucc 537082597925207, Int.negSucc 99932133306507, Int.ofNat 211673076462017, Int.ofNat 31153594893720, Int.negSucc 79085808552456, Int.negSucc 17363691211271,
    Int.ofNat 27039124047435, Int.ofNat 7562116449329, Int.negSucc 4740556561055, Int.negSucc 851001560472, Int.negSucc 3071579145288, Int.negSucc 1640258848114, Int.ofNat 3714620556485, Int.ofNat 1652841033552,
    Int.negSucc 2248623821497, Int.negSucc 984037264488, Int.ofNat 1023472911070, Int.ofNat 442429715888, Int.negSucc 443615819670, Int.negSucc 166717387526, Int.ofNat 252862456804, Int.ofNat 71955570225,
    Int.negSucc 205552814438, Int.negSucc 63831026155, Int.ofNat 181894934528, Int.ofNat 85778672657, Int.negSucc 128581981801, Int.negSucc 102899470300, Int.ofNat 30160398991, Int.ofNat 75859260160,
    Int.ofNat 62027399089, Int.ofNat 10769564659, Int.negSucc 42221618643, Int.negSucc 43863066270, Int.negSucc 20436540009, Int.negSucc 2547699279, Int.ofNat 7716508819, Int.ofNat 8936289435,
    Int.ofNat 6061401635, Int.ofNat 3420927056, Int.ofNat 1534220584, Int.ofNat 598515182, Int.ofNat 210635665, Int.ofNat 61013597, Int.ofNat 17806542, Int.ofNat 3960959,
    Int.ofNat 994130, Int.ofNat 180759, Int.ofNat 42991, Int.ofNat 8129, Int.ofNat 2237, Int.ofNat 535, Int.ofNat 153, Int.ofNat 34
],
  [
    Int.ofNat 445067602580585289, Int.negSucc 833558992012412810, Int.ofNat 678613069770706674, Int.negSucc 466773406302945209, Int.ofNat 255792626414442011, Int.negSucc 99601988040906820, Int.ofNat 23297302555180001, Int.negSucc 9364390137712149,
    Int.ofNat 12372330647790711, Int.ofNat 2678965840502359, Int.negSucc 32217759914746485, Int.ofNat 46186170053093076, Int.negSucc 27021545040942625, Int.negSucc 9113609161244883, Int.ofNat 30640967875943504, Int.negSucc 23257818770218136,
    Int.ofNat 491434436936598, Int.ofNat 14328878749756151, Int.negSucc 11377875867670858, Int.negSucc 239605675221164, Int.ofNat 6446283632873915, Int.negSucc 3548741923716764, Int.negSucc 1476231175003410, Int.ofNat 2349218631260137,
    Int.negSucc 190890258926589, Int.negSucc 970835036134958, Int.ofNat 321935338654636, Int.ofNat 327697604914665, Int.negSucc 164213838871310, Int.negSucc 108833365806768, Int.ofNat 55930474745584, Int.ofNat 43387395825246,
    Int.negSucc 14835008202244, Int.negSucc 21765729160637, Int.ofNat 5270495660015, Int.ofNat 11493941341657, Int.negSucc 3516116558801, Int.negSucc 5413460267906, Int.ofNat 2176303323222, Int.ofNat 2040223393967,
    Int.negSucc 926289374343, Int.negSucc 455590703141, Int.ofNat 249328995202, Int.negSucc 143325421615, Int.negSucc 53193373759, Int.ofNat 284388835593, Int.ofNat 57860857253, Int.negSucc 246765225640,
    Int.negSucc 92147558807, Int.ofNat 150757045507, Int.ofNat 99957082043, Int.negSucc 36841032853, Int.negSucc 71503526710, Int.negSucc 64747201015, Int.ofNat 5707640667, Int.ofNat 94877515440,
    Int.ofNat 65024423613, Int.negSucc 16969138716, Int.negSucc 44070664950, Int.negSucc 37646106893, Int.negSucc 18597462930, Int.ofNat 1848591240, Int.ofNat 8899837576, Int.ofNat 8263420816,
    Int.ofNat 5663031503, Int.ofNat 2847275122, Int.ofNat 1254174906, Int.ofNat 478445707, Int.ofNat 151645925, Int.ofNat 47517932, Int.ofNat 11289301, Int.ofNat 3012760,
    Int.ofNat 559901, Int.ofNat 135575, Int.ofNat 23558, Int.ofNat 6288, Int.ofNat 1416, Int.ofNat 426, Int.ofNat 101, Int.ofNat 26
]
]

private def c2_LL_2_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 93248257366721225, Int.ofNat 170615669964374939, Int.negSucc 128647500846211163, Int.ofNat 75237687791906399, Int.negSucc 27460707466470452, Int.negSucc 3654127593026524, Int.ofNat 18678060515440184, Int.negSucc 27105903104708682,
    Int.ofNat 36462702252420661, Int.negSucc 42845544527145795, Int.ofNat 34750653617004480, Int.negSucc 8564955198574845, Int.negSucc 21950623707430026, Int.ofNat 35661944406074435, Int.negSucc 24070486585932827, Int.negSucc 526175110800995,
    Int.ofNat 17176765660946028, Int.negSucc 15319685236845966, Int.ofNat 2100223387423862, Int.ofNat 7546303637373632, Int.negSucc 6402220177727267, Int.negSucc 174169429472754, Int.ofNat 3415085430795433, Int.negSucc 1521406757053790,
    Int.negSucc 998595819212366, Int.ofNat 1019808159870923, Int.ofNat 155240191018965, Int.negSucc 455099265820389, Int.ofNat 9988756676411, Int.ofNat 175200977343106, Int.negSucc 14790296890564, Int.negSucc 63351901507329,
    Int.negSucc 624390527780, Int.ofNat 21591372307986, Int.ofNat 9948911655670, Int.negSucc 6534653094648, Int.negSucc 10693785824398, Int.ofNat 1259020736840, Int.ofNat 7109910034566, Int.ofNat 387265466913,
    Int.negSucc 3425561025350, Int.negSucc 629940575953, Int.ofNat 1233637302185, Int.ofNat 423810143021, Int.negSucc 327651474118, Int.negSucc 193915054082, Int.ofNat 84656080039, Int.ofNat 66369287388,
    Int.negSucc 81631403844, Int.negSucc 31948657425, Int.ofNat 128618613251, Int.ofNat 50744020144, Int.negSucc 142795362335, Int.negSucc 86853364644, Int.ofNat 80546356309, Int.ofNat 91694803256,
    Int.ofNat 29060541827, Int.negSucc 16198531302, Int.negSucc 47298795262, Int.negSucc 38001484512, Int.negSucc 10150058831, Int.ofNat 4114287241, Int.ofNat 9162299861, Int.ofNat 8225289833,
    Int.ofNat 4759474453, Int.ofNat 2412722102, Int.ofNat 1000874437, Int.ofNat 350637293, Int.ofNat 117911443, Int.ofNat 30166056, Int.ofNat 8588114, Int.ofNat 1661757,
    Int.ofNat 418010, Int.ofNat 68865, Int.ofNat 17863, Int.ofNat 3635, Int.ofNat 1123, Int.ofNat 275, Int.ofNat 79, Int.ofNat 15
],
  [
    Int.negSucc 5676327522894203, Int.ofNat 14869538262117353, Int.negSucc 23812800341417870, Int.ofNat 34245492545902300, Int.negSucc 42044342161876492, Int.ofNat 44963000379616115, Int.negSucc 42975654710495674, Int.ofNat 36491898594381762,
    Int.negSucc 24424951232272267, Int.ofNat 5459978522519165, Int.ofNat 17428474932030630, Int.negSucc 34631538083049896, Int.ofNat 35407341744393635, Int.negSucc 17998454014126964, Int.negSucc 6236529370722591, Int.ofNat 20838246547469042,
    Int.negSucc 17668647655437451, Int.ofNat 3136667338083818, Int.ofNat 8628075990201054, Int.negSucc 9001893163474283, Int.ofNat 1550687923414082, Int.ofNat 4045404762278729, Int.negSucc 3195779603442373, Int.negSucc 435855976720519,
    Int.ofNat 1745190060263557, Int.negSucc 442130085509438, Int.negSucc 635540114214827, Int.ofNat 339332779310522, Int.ofNat 201887286045700, Int.negSucc 161129835152778, Int.negSucc 72508646169946, Int.ofNat 65185401182521,
    Int.ofNat 29450128406034, Int.negSucc 21818524680193, Int.negSucc 9786826815905, Int.ofNat 3636494926559, Int.ofNat 1211335470347, Int.ofNat 2021225226889, Int.ofNat 1137112047180, Int.negSucc 2400337085150,
    Int.negSucc 1055199672696, Int.ofNat 1523605992269, Int.ofNat 569771179418, Int.negSucc 840455206019, Int.negSucc 271733372718, Int.ofNat 501897338925, Int.ofNat 160603689403, Int.negSucc 346008837503,
    Int.negSucc 134945912437, Int.ofNat 246705600502, Int.ofNat 128821451751, Int.negSucc 139345323625, Int.negSucc 109787105708, Int.ofNat 11240005785, Int.ofNat 52915477510, Int.ofNat 78226992616,
    Int.ofNat 37276283631, Int.negSucc 39570165043, Int.negSucc 50375001419, Int.negSucc 26759326828, Int.negSucc 7735712546, Int.ofNat 6879593323, Int.ofNat 10029766826, Int.ofNat 7067066181,
    Int.ofNat 4236213511, Int.ofNat 1922861727, Int.ofNat 753899029, Int.ofNat 271909020, Int.ofNat 75531914, Int.ofNat 22952583, Int.ofNat 4684222, Int.ofNat 1240084,
    Int.ofNat 200469, Int.ofNat 51423, Int.ofNat 9241, Int.ofNat 2854, Int.ofNat 698, Int.ofNat 217, Int.ofNat 47, Int.ofNat 11
],
  [
    Int.ofNat 17371582249022485, Int.negSucc 34360267323016252, Int.ofNat 32827091526463859, Int.negSucc 29236495080989296, Int.ofNat 22760738668061753, Int.negSucc 13155537242846597, Int.ofNat 908273646207404, Int.ofNat 12849563686444330,
    Int.negSucc 26073663696276788, Int.ofNat 35226880727082893, Int.negSucc 35639427126940523, Int.ofNat 24352793188115080, Int.negSucc 4146259883570285, Int.negSucc 15559950991015337, Int.ofNat 23966926186133030, Int.negSucc 17093530123267150,
    Int.ofNat 1553655399594540, Int.ofNat 10413284499453460, Int.negSucc 10989298243489818, Int.ofNat 2891241721446097, Int.ofNat 4445588864775486, Int.negSucc 4824355703828996, Int.ofNat 549576894884305, Int.ofNat 2252025902952507,
    Int.negSucc 1351122396916255, Int.negSucc 530720910240235, Int.ofNat 802820266249568, Int.ofNat 10855251989353, Int.negSucc 340177490129419, Int.ofNat 44365978296484, Int.ofNat 130161526400928, Int.negSucc 19093566935269,
    Int.negSucc 54032075832907, Int.ofNat 5048238698960, Int.ofNat 26073880363416, Int.negSucc 1867879280935, Int.negSucc 12981508606928, Int.ofNat 1005941087111, Int.ofNat 5710563135197, Int.negSucc 236114486188,
    Int.negSucc 1912328608232, Int.negSucc 191150679873, Int.ofNat 276365575480, Int.ofNat 224046588285, Int.ofNat 229444612396, Int.negSucc 101052881179, Int.negSucc 265000796754, Int.negSucc 646783543,
    Int.ofNat 152710506282, Int.ofNat 33359171495, Int.negSucc 14416285872, Int.negSucc 10794113949, Int.negSucc 92077645692, Int.negSucc 44373169981, Int.ofNat 105264228382, Int.ofNat 89185458678,
    Int.negSucc 9954690624, Int.negSucc 41371420541, Int.negSucc 42657376213, Int.negSucc 26435073965, Int.negSucc 391190232, Int.ofNat 9074498422, Int.ofNat 9081395615, Int.ofNat 6718051756,
    Int.ofNat 3377164381, Int.ofNat 1505433022, Int.ofNat 582234846, Int.ofNat 177247817, Int.ofNat 57433037, Int.ofNat 12483457, Int.ofNat 3501915, Int.ofNat 571629,
    Int.ofNat 148424, Int.ofNat 23644, Int.ofNat 7144, Int.ofNat 1671, Int.ofNat 553, Int.ofNat 129, Int.ofNat 36, Int.ofNat 6
],
  [
    Int.ofNat 7540566219094119, Int.negSucc 15922235640603996, Int.ofNat 18396077855442771, Int.negSucc 22268782393527997, Int.ofNat 26988792769624379, Int.negSucc 31555157209191712, Int.ofNat 34554013674200102, Int.negSucc 34298647319003417,
    Int.ofNat 29193702544216578, Int.negSucc 18400745237683365, Int.ofNat 3011362783026288, Int.ofNat 12999081404973139, Int.negSucc 23414754937858690, Int.ofNat 23057948881616914, Int.negSucc 11970427466163329, Int.negSucc 3178800940042739,
    Int.ofNat 12917225761009538, Int.negSucc 11865040097532475, Int.ofNat 2987832020721983, Int.ofNat 5128150120266371, Int.negSucc 6189100332497599, Int.ofNat 1554271614842792, Int.ofNat 2522050691780600, Int.negSucc 2342235242157937,
    Int.negSucc 109473995002754, Int.ofNat 1221728096941580, Int.negSucc 406452769465369, Int.negSucc 434700218759676, Int.ofNat 288814317438056, Int.ofNat 126467453501645, Int.negSucc 136950055396056, Int.negSucc 39341902719448,
    Int.ofNat 53690047875127, Int.ofNat 21822241782744, Int.negSucc 17797852226886, Int.negSucc 17204044425911, Int.ofNat 4297899136159, Int.ofNat 11840839696340, Int.ofNat 53720712724, Int.negSucc 6390083558799,
    Int.negSucc 977497050847, Int.ofNat 2733223977271, Int.ofNat 814275499515, Int.negSucc 974542142742, Int.negSucc 481085122884, Int.ofNat 353989170912, Int.ofNat 256808762550, Int.negSucc 210743380863,
    Int.negSucc 158255652693, Int.ofNat 202721624154, Int.ofNat 131541806685, Int.negSucc 181597439648, Int.negSucc 126440145313, Int.ofNat 88622772234, Int.ofNat 95038452359, Int.ofNat 36383854227,
    Int.negSucc 1660898697, Int.negSucc 49902040488, Int.negSucc 46589455013, Int.negSucc 13151395755, Int.ofNat 2720495483, Int.ofNat 9529657569, Int.ofNat 9436914282, Int.ofNat 5382601931,
    Int.ofNat 2784976283, Int.ofNat 1155986302, Int.ofNat 389951314, Int.ofNat 134475985, Int.ofNat 31395234, Int.ofNat 9356134, Int.ofNat 1574354, Int.ofNat 422375,
    Int.ofNat 61301, Int.ofNat 17960, Int.ofNat 3817, Int.ofNat 1326, Int.ofNat 327, Int.ofNat 100, Int.ofNat 19, Int.ofNat 4
],
  [
    Int.negSucc 15203214883542834, Int.ofNat 30157174407916816, Int.negSucc 29295190142407669, Int.ofNat 27519879755373119, Int.negSucc 24360199529651222, Int.ofNat 19325122889959339, Int.negSucc 12085242471536427, Int.ofNat 2797372825272114,
    Int.ofNat 7604236441891443, Int.negSucc 17164037017724494, Int.ofNat 23091389491131545, Int.negSucc 22654054598126641, Int.ofNat 14897561672653573, Int.negSucc 2246299069923556, Int.negSucc 9642450124245795, Int.ofNat 14705348109064834,
    Int.negSucc 10664026427073969, Int.ofNat 1190398597529449, Int.ofNat 6428116677647682, Int.negSucc 7088568205656740, Int.ofNat 2053240803779761, Int.ofNat 2809197300626651, Int.negSucc 3242419301462715, Int.ofNat 465258138117029,
    Int.ofNat 1502398781588128, Int.negSucc 967481101308586, Int.negSucc 346335215273816, Int.ofNat 580235653008654, Int.negSucc 5924671791500, Int.negSucc 261145937105054, Int.ofNat 48102955848315, Int.ofNat 107417957206974,
    Int.negSucc 27219070744945, Int.negSucc 40651823118605, Int.ofNat 7670207838181, Int.ofNat 12629043350537, Int.ofNat 1425056302309, Int.negSucc 2519574702678, Int.negSucc 3356924736895, Int.negSucc 97996599969,
    Int.ofNat 2590732155635, Int.ofNat 380774070010, Int.negSucc 1565685621796, Int.negSucc 262909935931, Int.ofNat 917067619203, Int.ofNat 188017636902, Int.negSucc 569635160677, Int.negSucc 161448328550,
    Int.ofNat 360341107706, Int.ofNat 137645060515, Int.negSucc 185876383380, Int.negSucc 95598510807, Int.ofNat 17528476318, Int.ofNat 25119229847, Int.ofNat 85839741071, Int.ofNat 60252076263,
    Int.negSucc 41467237600, Int.negSucc 56557383365, Int.negSucc 29392391817, Int.negSucc 11149375011, Int.ofNat 6773998356, Int.ofNat 11266439674, Int.ofNat 7690365803, Int.ofNat 4751552657,
    Int.ofNat 2122982373, Int.ofNat 804396117, Int.ofNat 294525670, Int.ofNat 74490518, Int.ofNat 23578671, Int.ofNat 4148795, Int.ofNat 1166409, Int.ofNat 160177,
    Int.ofNat 45870, Int.ofNat 8456, Int.ofNat 3024, Int.ofNat 774, Int.ofNat 256, Int.ofNat 52, Int.ofNat 13, Int.ofNat 1
],
  [
    Int.negSucc 990442257246182, Int.ofNat 2565372257282473, Int.negSucc 4292155103710533, Int.ofNat 7076066544494361, Int.negSucc 10701429246571704, Int.ofNat 14753797558557093, Int.negSucc 18530065763896467, Int.ofNat 21038323091066205,
    Int.negSucc 21112618748847637, Int.ofNat 17762183432970347, Int.negSucc 10728802797108580, Int.ofNat 1120428903581494, Int.ofNat 8343296895238512, Int.negSucc 14051268673657195, Int.ofNat 13333455556278526, Int.negSucc 6542702123726727,
    Int.negSucc 2375482698388096, Int.ofNat 7958193914625578, Int.negSucc 7095187286333891, Int.ofNat 1578635010044005, Int.ofNat 3379410855214466, Int.negSucc 3908240616902588, Int.ofNat 888599350004202, Int.ofNat 1717303626241337,
    Int.negSucc 1543669503679913, Int.negSucc 108272986967185, Int.ofNat 846023564290301, Int.negSucc 275805472468225, Int.negSucc 315724047031436, Int.ofNat 206835281641878, Int.ofNat 103617627442319, Int.negSucc 106183772009342,
    Int.negSucc 35888919269013, Int.ofNat 50731171733929, Int.ofNat 12853615712942, Int.negSucc 24084528706482, Int.negSucc 4422917576329, Int.ofNat 10587522690316, Int.ofNat 1823748625986, Int.negSucc 3801563624533,
    Int.negSucc 1123714821744, Int.ofNat 819034168372, Int.ofNat 745442070958, Int.ofNat 182677796771, Int.negSucc 410002614344, Int.negSucc 333718423606, Int.ofNat 180922013289, Int.ofNat 206618635668,
    Int.negSucc 79983519519, Int.negSucc 29201265762, Int.ofNat 66684741268, Int.negSucc 104090554208, Int.negSucc 93757106409, Int.ofNat 121416246328, Int.ofNat 110712740607, Int.negSucc 14937942831,
    Int.negSucc 41686650956, Int.negSucc 44455415423, Int.negSucc 32008236294, Int.negSucc 520598055, Int.ofNat 10205158033, Int.ofNat 9635081150, Int.ofNat 7417304919, Int.ofNat 3592752840,
    Int.ofNat 1555261905, Int.ofNat 603053358, Int.ofNat 166824076, Int.ofNat 55981099, Int.ofNat 10406460, Int.ofNat 3090312, Int.ofNat 416023, Int.ofNat 118810,
    Int.ofNat 18500, Int.ofNat 6648, Int.ofNat 1712, Int.ofNat 611, Int.ofNat 134, Int.ofNat 39, Int.ofNat 5, Int.ofNat 1
],
  [
    Int.ofNat 9041440290167693, Int.negSucc 18064833583887349, Int.ofNat 17956380776911282, Int.negSucc 17571372349507008, Int.ofNat 16632447953174435, Int.negSucc 14784995733182197, Int.ofNat 11704222047584008, Int.negSucc 7213321343911250,
    Int.ofNat 1492825298075101, Int.ofNat 4750796408713035, Int.negSucc 10211338296153141, Int.ofNat 13215821965133601, Int.negSucc 12362989465726342, Int.ofNat 7441631285488421, Int.negSucc 141350253884101, Int.negSucc 6264523464344581,
    Int.ofNat 8518411540109815, Int.negSucc 5637704940810727, Int.negSucc 25012079814897, Int.ofNat 4214553089332644, Int.negSucc 4147956342604336, Int.ofNat 870976431694277, Int.ofNat 1992265188562935, Int.negSucc 2001166434764182,
    Int.ofNat 128897163612194, Int.ofNat 1060412044798890, Int.negSucc 609546023990845, Int.negSucc 285720097835175, Int.ofNat 406893920473056, Int.ofNat 12004916257442, Int.negSucc 188588233270004, Int.ofNat 29090067370375,
    Int.ofNat 82322488154381, Int.negSucc 16977963291535, Int.negSucc 41616817359746, Int.ofNat 5259767301236, Int.ofNat 23339244895866, Int.negSucc 7635623518, Int.negSucc 12246687254768, Int.negSucc 1451611787875,
    Int.ofNat 5505694780873, Int.ofNat 1371781290329, Int.negSucc 2121372104861, Int.negSucc 914257119577, Int.ofNat 782505725106, Int.ofNat 536902764537, Int.negSucc 379670977493, Int.negSucc 324988485986,
    Int.ofNat 292375986214, Int.ofNat 223620387303, Int.negSucc 242603161980, Int.negSucc 166537323984, Int.ofNat 124360565958, Int.ofNat 101688975841, Int.ofNat 26975303200, Int.ofNat 6635342247,
    Int.negSucc 52669416233, Int.negSucc 54243531369, Int.negSucc 12433642591, Int.ofNat 3607218620, Int.ofNat 10111426165, Int.ofNat 10440986799, Int.ofNat 5569425551, Int.ofNat 2815286964,
    Int.ofNat 1153175456, Int.ofNat 352924298, Int.ofNat 125171149, Int.ofNat 24788679, Int.ofNat 7801414, Int.ofNat 1057768, Int.ofNat 308214, Int.ofNat 40704,
    Int.ofNat 14362, Int.ofNat 3557, Int.ofNat 1363, Int.ofNat 326, Int.ofNat 102, Int.ofNat 16, Int.ofNat 3, Int.ofNat 0
],
  [
    Int.negSucc 974763462368675, Int.ofNat 1652472985968865, Int.negSucc 761978955536684, Int.negSucc 711327285015822, Int.ofNat 2716243884783967, Int.negSucc 5120469053316379, Int.ofNat 7653639984218765, Int.negSucc 9881437730854467,
    Int.ofNat 11205281788523880, Int.negSucc 10988143730408121, Int.ofNat 8759974711165703, Int.negSucc 4571809755427999, Int.negSucc 749513397765982, Int.ofNat 5560868285790199, Int.negSucc 7958374903193861, Int.ofNat 6760219860917861,
    Int.negSucc 2530748990051585, Int.negSucc 2325045783339203, Int.ofNat 4858539060110138, Int.negSucc 3689526033008007, Int.ofNat 248619218367847, Int.ofNat 2382783352631783, Int.negSucc 2234648824824449, Int.ofNat 205343779663881,
    Int.ofNat 1242530979536862, Int.negSucc 903779411293288, Int.negSucc 210445972785143, Int.ofNat 595452741199123, Int.negSucc 139239410498412, Int.negSucc 249393366431489, Int.ofNat 144728063313074, Int.ofNat 83138171328360,
    Int.negSucc 80470035367044, Int.negSucc 29783698007863, Int.ofNat 33174576052797, Int.ofNat 16097854945494, Int.negSucc 10440140595813, Int.negSucc 10668824913663, Int.ofNat 2266322247089, Int.ofNat 6509885354786,
    Int.negSucc 104927530560, Int.negSucc 3538787698722, Int.negSucc 253776466450, Int.ofNat 1849845826539, Int.ofNat 248394573549, Int.negSucc 1013971809177, Int.negSucc 205058638949, Int.ofNat 588009208191,
    Int.ofNat 152598394828, Int.negSucc 306424657709, Int.negSucc 86016742701, Int.ofNat 69423333263, Int.ofNat 4782744467, Int.ofNat 79743404049, Int.ofNat 78589820036, Int.negSucc 50045142965,
    Int.negSucc 66030249912, Int.negSucc 27137844839, Int.negSucc 10876233846, Int.ofNat 7821189127, Int.ofNat 12872567760, Int.ofNat 7833926216, Int.ofNat 4760218358, Int.ofNat 2055770718,
    Int.ofNat 705876151, Int.ofNat 263558166, Int.ofNat 56048834, Int.ofNat 18700009, Int.ofNat 2600971, Int.ofNat 787828, Int.ofNat 91039, Int.ofNat 31113,
    Int.ofNat 6985, Int.ofNat 2851, Int.ofNat 736, Int.ofNat 252, Int.ofNat 43, Int.ofNat 11, Int.ofNat 0, Int.negSucc 0
]
]

private def c2_LL_2_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 4331544702987755, Int.ofNat 8692721076336035, Int.negSucc 8758055662085250, Int.ofNat 8774274436410458, Int.negSucc 8611598552279318, Int.ofNat 8090223352498519, Int.negSucc 7022498048235262, Int.ofNat 5249306844243093,
    Int.negSucc 2739384137318626, Int.negSucc 329410354062868, Int.ofNat 3475639404008055, Int.negSucc 5947611119074876, Int.ofNat 6890343220335485, Int.negSucc 5736525111003743, Int.ofNat 2647279352486203, Int.ofNat 1240422523629953,
    Int.negSucc 4131521322474109, Int.ofNat 4523829885710666, Int.negSucc 2303744390650065, Int.negSucc 897280905530773, Int.ofNat 2758851066489746, Int.negSucc 2117846627464020, Int.negSucc 1466179647380, Int.ofNat 1437818924017879,
    Int.negSucc 1087545340944061, Int.negSucc 159231682690686, Int.ofNat 743569538642387, Int.negSucc 303119188220172, Int.negSucc 270450762031029, Int.ofNat 272029914084997, Int.ofNat 48286166846173, Int.negSucc 151058624948318,
    Int.ofNat 11980057128365, Int.ofNat 67317065792060, Int.negSucc 15815730248754, Int.negSucc 25856213270706, Int.ofNat 8439362969805, Int.ofNat 9293320982254, Int.negSucc 2637535955048, Int.negSucc 3663316457327,
    Int.negSucc 60014976358, Int.ofNat 1735925619331, Int.ofNat 814046384885, Int.negSucc 882970744941, Int.negSucc 745374773941, Int.ofNat 432965308895, Int.ofNat 448653765091, Int.negSucc 223469376625,
    Int.negSucc 147406479018, Int.ofNat 154694281029, Int.negSucc 73360881085, Int.negSucc 146219329520, Int.ofNat 138905984220, Int.ofNat 138197276531, Int.negSucc 35550876854, Int.negSucc 51774199198,
    Int.negSucc 41337981401, Int.negSucc 33514652268, Int.ofNat 1846123321, Int.ofNat 12950476903, Int.ofNat 9840930136, Int.ofNat 7486758150, Int.ofNat 3406908426, Int.ofNat 1335674404,
    Int.ofNat 522518754, Int.ofNat 120358781, Int.ofNat 42500273, Int.ofNat 6136738, Int.ofNat 1956292, Int.ofNat 206693, Int.ofNat 68634, Int.ofNat 13074,
    Int.ofNat 5621, Int.ofNat 1559, Int.ofNat 577, Int.ofNat 110, Int.ofNat 32, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 739482044772094, Int.negSucc 1353182754583387, Int.ofNat 970071503558557, Int.negSucc 329530660199076, Int.negSucc 565308609864964, Int.ofNat 1674357218736302, Int.negSucc 2913677188665891, Int.ofNat 4115072290652388,
    Int.negSucc 5039441519561069, Int.ofNat 5378600013621912, Int.negSucc 4856570156569246, Int.ofNat 3333337602570353, Int.negSucc 986507158112917, Int.negSucc 1620325303536510, Int.ofNat 3596525884625190, Int.negSucc 4082209246048524,
    Int.ofNat 2757267614929989, Int.negSucc 236065292263007, Int.negSucc 2059747255374120, Int.ofNat 2745815851864090, Int.negSucc 1504355018939023, Int.negSucc 516004450288905, Int.ofNat 1622172006192850, Int.negSucc 1088164332877665,
    Int.negSucc 221317156272376, Int.ofNat 868359477739373, Int.negSucc 433333854010842, Int.negSucc 268035692361336, Int.ofNat 387823600211236, Int.negSucc 19221548887223, Int.negSucc 200863658306977, Int.ofNat 74189737391963,
    Int.ofNat 82844618881239, Int.negSucc 59373067491200, Int.negSucc 31448211399232, Int.ofNat 37123937351567, Int.ofNat 12511724647540, Int.negSucc 19898978562070, Int.negSucc 5921363528514, Int.ofNat 9036218982159,
    Int.ofNat 3308538345153, Int.negSucc 3449837943785, Int.negSucc 1925444278843, Int.ofNat 1168843961422, Int.ofNat 1092057194419, Int.negSucc 468373402406, Int.negSucc 623976528401, Int.ofNat 336850708201,
    Int.ofNat 379392243219, Int.negSucc 306853512196, Int.negSucc 240342712844, Int.ofNat 192326129983, Int.ofNat 131342262907, Int.negSucc 8418969552, Int.ofNat 289427358, Int.negSucc 52114131566,
    Int.negSucc 60210805601, Int.negSucc 7638812160, Int.ofNat 8132396388, Int.ofNat 10721046195, Int.ofNat 10871184575, Int.ofNat 5225495363, Int.ofNat 2392146538, Int.ofNat 974982160,
    Int.ofNat 245727124, Int.ofNat 91559638, Int.ofNat 13834398, Int.ofNat 4673555, Int.ofNat 470811, Int.ofNat 154700, Int.ofNat 23644, Int.ofNat 10510,
    Int.ofNat 3092, Int.ofNat 1239, Int.ofNat 259, Int.ofNat 82, Int.ofNat 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1848618326006855, Int.negSucc 3717054309262180, Int.ofNat 3755234746671400, Int.negSucc 3791311996231332, Int.ofNat 3761931422955928, Int.negSucc 3606257210716323, Int.ofNat 3231071154639971, Int.negSucc 2569810699005477,
    Int.ofNat 1572992325287633, Int.negSucc 285021110503893, Int.negSucc 1147359756518663, Int.ofNat 2434498407962717, Int.negSucc 3201017800412781, Int.ofNat 3103775412988915, Int.negSucc 2017563357385515, Int.ofNat 233976261518845,
    Int.ofNat 1550344080436805, Int.negSucc 2459475146303991, Int.ofNat 1994728677542606, Int.negSucc 444207334532965, Int.negSucc 1132191669225510, Int.ofNat 1628674794136420, Int.negSucc 817189249902138, Int.negSucc 438696395350119,
    Int.ofNat 965363424937926, Int.negSucc 467242248151817, Int.negSucc 297222851277938, Int.ofNat 487318389573081, Int.negSucc 94028162621184, Int.negSucc 233139122676436, Int.ofNat 150466456649312, Int.ofNat 68901895548852,
    Int.negSucc 102896848367841, Int.negSucc 12515282814482, Int.ofNat 59569901540580, Int.ofNat 1712718073020, Int.negSucc 33239072438450, Int.negSucc 1315146122016, Int.ofNat 17505741268966, Int.ofNat 1483694305690,
    Int.negSucc 8484853659858, Int.negSucc 1181807962806, Int.ofNat 3910740701018, Int.ofNat 788457902774, Int.negSucc 1868608354386, Int.negSucc 493837995556, Int.ofNat 994480982995, Int.ofNat 291055132889,
    Int.negSucc 541670027498, Int.negSucc 138959723772, Int.ofNat 202118242138, Int.ofNat 16092526144, Int.ofNat 37773568689, Int.ofNat 86361885435, Int.negSucc 59202672217, Int.negSucc 80725382625,
    Int.negSucc 19008713498, Int.negSucc 4414427749, Int.ofNat 9493601505, Int.ofNat 14374163049, Int.ofNat 7366482439, Int.ofNat 4055230179, Int.ofNat 1710653320, Int.ofNat 477607927,
    Int.ofNat 187023330, Int.ofNat 29747526, Int.ofNat 10682207, Int.ofNat 1059240, Int.ofNat 352905, Int.ofNat 42104, Int.ofNat 18855, Int.ofNat 5738,
    Int.ofNat 2488, Int.ofNat 574, Int.ofNat 198, Int.ofNat 25, Int.ofNat 7, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 229272511026466, Int.ofNat 409119123117286, Int.negSucc 261872546669927, Int.ofNat 13284951615291, Int.ofNat 333608490738378, Int.negSucc 767976845199470, Int.ofNat 1259623198822026, Int.negSucc 1749591928098666,
    Int.ofNat 2149930047934084, Int.negSucc 2339188507377764, Int.ofNat 2200501917293584, Int.negSucc 1645795126484445, Int.ofNat 703401311730564, Int.ofNat 458302094582427, Int.negSucc 1493616527644536, Int.ofNat 2003657172630440,
    Int.negSucc 1700581108003687, Int.ofNat 652535459431531, Int.ofNat 640522919592543, Int.negSucc 1449228018517760, Int.ofNat 1270894227896310, Int.negSucc 284349018322869, Int.negSucc 723507618928156, Int.ofNat 957271956991042,
    Int.negSucc 349816195939237, Int.negSucc 390759164941556, Int.ofNat 549752887300070, Int.negSucc 125360844411545, Int.negSucc 270056620175691, Int.ofNat 226390953938564, Int.ofNat 43521997315995, Int.negSucc 146796930942175,
    Int.ofNat 28853676471009, Int.ofNat 70264563563706, Int.negSucc 27419603771243, Int.negSucc 31896532058195, Int.ofNat 13903984633760, Int.ofNat 15782889998279, Int.negSucc 5801129368066, Int.negSucc 8424340963171,
    Int.ofNat 2442528841850, Int.ofNat 4567053315615, Int.negSucc 1116292306983, Int.negSucc 2447291410425, Int.ofNat 535399729709, Int.ofNat 1261065518969, Int.negSucc 288988678423, Int.negSucc 547785009067,
    Int.ofNat 209920324628, Int.ofNat 93099356578, Int.negSucc 192487392867, Int.ofNat 117918847552, Int.ofNat 176309107515, Int.negSucc 65331249354, Int.negSucc 79022483315, Int.negSucc 29831470059,
    Int.negSucc 26686440514, Int.ofNat 5538144948, Int.ofNat 16828513930, Int.ofNat 9438016010, Int.ofNat 6503892148, Int.ofNat 2817608595, Int.ofNat 885044907, Int.ofNat 362380770,
    Int.ofNat 60997996, Int.ofNat 23299574, Int.ofNat 2321408, Int.ofNat 801542, Int.ofNat 75447, Int.ofNat 33038, Int.ofNat 9961, Int.ofNat 4675,
    Int.ofNat 1198, Int.ofNat 445, Int.ofNat 63, Int.ofNat 18, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 737214579926090, Int.ofNat 1477425490203522, Int.negSucc 1482720691242440, Int.ofNat 1479501043469562, Int.negSucc 1449225845881938, Int.ofNat 1367457876908098, Int.negSucc 1204572487582335, Int.ofNat 934370811364031,
    Int.negSucc 539999805616916, Int.ofNat 33568554596729, Int.ofNat 535868432286326, Int.negSucc 1064575049629524, Int.ofNat 1412961006037685, Int.negSucc 1431016479500884, Int.ofNat 1038647869069398, Int.negSucc 291711644126664,
    Int.negSucc 564788019450792, Int.ofNat 1161366907903790, Int.negSucc 1175968280107642, Int.ofNat 565435902338493, Int.ofNat 314492345048735, Int.negSucc 887180220115367, Int.ofNat 759449810292779, Int.negSucc 91646741101811,
    Int.negSucc 508575774318347, Int.ofNat 536807491541271, Int.negSucc 76649249590281, Int.negSucc 317386050706431, Int.ofNat 272338220178782, Int.ofNat 34785159722934, Int.negSucc 190527043007942, Int.ofNat 72314511976912,
    Int.ofNat 77415731138678, Int.negSucc 66819068386739, Int.negSucc 18129607711694, Int.ofNat 37499933936050, Int.ofNat 349979039368, Int.negSucc 17621956557115, Int.ofNat 1389942470940, Int.ofNat 8202140319151,
    Int.negSucc 190807079214, Int.negSucc 4070824420877, Int.negSucc 401863787260, Int.ofNat 2120027010488, Int.ofNat 319335395887, Int.negSucc 1145624516780, Int.negSucc 14973966415, Int.ofNat 655811633627,
    Int.negSucc 222314966792, Int.negSucc 389376048648, Int.ofNat 245687962064, Int.ofNat 212415204153, Int.negSucc 72083059210, Int.negSucc 37361505817, Int.negSucc 38838685269, Int.negSucc 58094259288,
    Int.negSucc 780880511, Int.ofNat 16285397589, Int.ofNat 10778710853, Int.ofNat 9856051089, Int.ofNat 4344696043, Int.ofNat 1566011197, Int.ofNat 666352767, Int.ofNat 119351170,
    Int.ofNat 48458966, Int.ofNat 4908013, Int.ofNat 1783802, Int.ofNat 138424, Int.ofNat 57880, Int.ofNat 16159, Int.ofNat 8206, Int.ofNat 2355,
    Int.ofNat 944, Int.ofNat 148, Int.ofNat 47, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 34930436358298, Int.ofNat 87669273292181, Int.negSucc 139665815924443, Int.ofNat 227091074604569, Int.negSucc 345748877290317, Int.ofNat 492574027348779, Int.negSucc 651652668315171, Int.ofNat 806310254947635,
    Int.negSucc 918674884599904, Int.ofNat 955004883359501, Int.negSucc 864519933444913, Int.ofNat 627011866939697, Int.negSucc 237266971264129, Int.negSucc 235947920299539, Int.ofNat 680105978407743, Int.negSucc 929369578818944,
    Int.ofNat 852683083490882, Int.negSucc 430396173690760, Int.negSucc 184771766539162, Int.ofNat 678655699633564, Int.negSucc 767740463682676, Int.ofNat 376711637578495, Int.ofNat 215881332220326, Int.negSucc 566158782301211,
    Int.ofNat 423138152333779, Int.ofNat 41777710618791, Int.negSucc 358176729441550, Int.ofNat 264735796939562, Int.ofNat 54952420579858, Int.negSucc 223259141482571, Int.ofNat 97364370588787, Int.ofNat 88144133542100,
    Int.negSucc 101186245954041, Int.negSucc 3732260347654, Int.ofNat 61134687280779, Int.negSucc 21674567512342, Int.negSucc 29653673811653, Int.ofNat 19057970040625, Int.ofNat 13459690598749, Int.negSucc 10822443989366,
    Int.negSucc 6305010894102, Int.ofNat 5049972349222, Int.ofNat 3128734291594, Int.negSucc 2293772860807, Int.negSucc 1613603432531, Int.ofNat 1221094926455, Int.ofNat 833760502137, Int.negSucc 764483104094,
    Int.negSucc 393756596061, Int.ofNat 406974544351, Int.ofNat 125887949138, Int.negSucc 71083254123, Int.ofNat 55242137170, Int.negSucc 48674547108, Int.negSucc 93428240429, Int.negSucc 7655076109,
    Int.ofNat 10025370065, Int.ofNat 10568441805, Int.ofNat 14076949393, Int.ofNat 6243812787, Int.ofNat 2649982717, Int.ofNat 1163188507, Int.ofNat 223070230, Int.ofNat 96127369,
    Int.ofNat 9953568, Int.ofNat 3844148, Int.ofNat 261223, Int.ofNat 103749, Int.ofNat 24489, Int.ofNat 13429, Int.ofNat 4356, Int.ofNat 1884,
    Int.ofNat 326, Int.ofNat 111, Int.ofNat 7, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 262422213545261, Int.negSucc 519144303743814, Int.ofNat 514419566789427, Int.negSucc 493682084933940, Int.ofNat 464962293438452, Int.negSucc 407387606971415, Int.ofNat 326492722600839, Int.negSucc 202560525321653,
    Int.ofNat 46002366871927, Int.ofNat 147496381419160, Int.negSucc 348076497645471, Int.ofNat 526171443919987, Int.negSucc 628263396276272, Int.ofNat 602828442458961, Int.negSucc 423747437017041, Int.ofNat 100284718152657,
    Int.ofNat 269592980221374, Int.negSucc 557202196540759, Int.ofNat 603849686549995, Int.negSucc 364901712396158, Int.negSucc 60820821767595, Int.ofNat 429021287729900, Int.negSucc 489334989175031, Int.ofNat 213567207707971,
    Int.ofNat 185401505282107, Int.negSucc 366826595443161, Int.ofNat 201492557495000, Int.ofNat 100537166624201, Int.negSucc 235928873115022, Int.ofNat 97366165289804, Int.ofNat 100810275772518, Int.negSucc 121402797485624,
    Int.ofNat 3927575860253, Int.ofNat 76568781224153, Int.negSucc 39673785593873, Int.negSucc 36284944623925, Int.ofNat 36510000909047, Int.ofNat 14818637588769, Int.negSucc 23111977633784, Int.negSucc 5697738260799,
    Int.ofNat 12176793711161, Int.ofNat 2210008361459, Int.negSucc 5912589615695, Int.negSucc 889253254914, Int.ofNat 2860916794073, Int.ofNat 325336414798, Int.negSucc 1375300643835, Int.negSucc 30122610836,
    Int.ofNat 525604912896, Int.negSucc 127222349989, Int.negSucc 34554782513, Int.ofNat 191629228702, Int.negSucc 67779741917, Int.negSucc 121235438849, Int.negSucc 12010709891, Int.negSucc 5158488815,
    Int.ofNat 8131528073, Int.ofNat 18863106815, Int.ofNat 8300426665, Int.ofNat 4295552614, Int.ofNat 1927775384, Int.ofNat 398748613, Int.ofNat 182010430, Int.ofNat 19308816,
    Int.ofNat 7964926, Int.ofNat 501904, Int.ofNat 192610, Int.ofNat 34696, Int.ofNat 20443, Int.ofNat 7577, Int.ofNat 3538, Int.ofNat 682,
    Int.ofNat 250, Int.ofNat 19, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 94488361734615, Int.negSucc 193470011914185, Int.ofNat 209763535970181, Int.negSucc 234226194366828, Int.ofNat 267225856808331, Int.negSucc 304153057704084, Int.ofNat 339657772153410, Int.negSucc 367018848876514,
    Int.ofNat 372224655973439, Int.negSucc 347823628762885, Int.ofNat 274937244264000, Int.negSucc 156708346290986, Int.negSucc 11584826282709, Int.ofNat 193779259882816, Int.negSucc 357117422080017, Int.ofNat 433681517349654,
    Int.negSucc 382375354425458, Int.ofNat 188950701068257, Int.ofNat 91786236890075, Int.negSucc 334580858150925, Int.ofNat 415431666451947, Int.negSucc 260562675235651, Int.negSucc 38945151826025, Int.ofNat 290367368512830,
    Int.negSucc 311255214596885, Int.ofNat 90292034758840, Int.ofNat 161031580437392, Int.negSucc 226981796254449, Int.ofNat 71713823974161, Int.ofNat 115071860390687, Int.negSucc 129391153036588, Int.ofNat 5642702344012,
    Int.ofNat 83695031545945, Int.negSucc 50352112216212, Int.negSucc 34993196657680, Int.ofNat 46956690219132, Int.ofNat 9873029320796, Int.negSucc 30709843871112, Int.negSucc 792579932747, Int.ofNat 16937441510930,
    Int.negSucc 1433416615214, Int.negSucc 8465641358310, Int.ofNat 1456079739352, Int.ofNat 3952559554068, Int.negSucc 1062717153343, Int.negSucc 1645344902999, Int.ofNat 745925991510, Int.ofNat 443953129925,
    Int.negSucc 521036429026, Int.ofNat 87373839731, Int.ofNat 336106305359, Int.negSucc 109278778214, Int.negSucc 123510428154, Int.negSucc 10723832567, Int.negSucc 32350092862, Int.ofNat 3429343795,
    Int.ofNat 23522389447, Int.ofNat 10072839203, Int.ofNat 6681375086, Int.ofNat 3033001827, Int.ofNat 682596645, Int.ofNat 329266449, Int.ofNat 35794091, Int.ofNat 15809768,
    Int.ofNat 964100, Int.ofNat 368297, Int.ofNat 46133, Int.ofNat 28884, Int.ofNat 12372, Int.ofNat 6247, Int.ofNat 1352, Int.ofNat 532,
    Int.ofNat 46, Int.ofNat 14, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 64250089324710, Int.ofNat 124852032761182, Int.negSucc 117906531604295, Int.ofNat 102479630584949, Int.negSucc 81792382129935, Int.ofNat 49780225431808, Int.negSucc 10104376146860, Int.negSucc 42385712054297,
    Int.ofNat 100839993688548, Int.negSucc 165395578203631, Int.ofNat 222192909808091, Int.negSucc 262301644466415, Int.ofNat 265942488341636, Int.negSucc 221212602876941, Int.ofNat 120840551617574, Int.ofNat 23808172974721,
    Int.negSucc 176505247306896, Int.ofNat 286193011384168, Int.negSucc 293613642147042, Int.ofNat 178924793007793, Int.ofNat 25624490945004, Int.negSucc 217845782299325, Int.ofNat 282836634840205, Int.negSucc 171070406993481,
    Int.negSucc 48281418266832, Int.ofNat 207851798627619, Int.negSucc 186916271325164, Int.ofNat 16573660021397, Int.ofNat 134943936845920, Int.negSucc 126134627845708, Int.negSucc 635299868141, Int.ofNat 90426363041027,
    Int.negSucc 57536772994222, Int.negSucc 30219330079583, Int.ofNat 51781263883901, Int.negSucc 771944072658, Int.negSucc 30886846854503, Int.ofNat 8631400855762, Int.ofNat 15607088492128, Int.negSucc 7743070038930,
    Int.negSucc 7284150561981, Int.ofNat 5185909065755, Int.ofNat 3081584991814, Int.negSucc 3093023220557, Int.negSucc 960647717034, Int.ofNat 1747915687274, Int.negSucc 58135148204, Int.negSucc 928272383409,
    Int.ofNat 356500793327, Int.ofNat 420621953271, Int.negSucc 185696898578, Int.negSucc 77454841229, Int.negSucc 2860197713, Int.negSucc 73630820218, Int.negSucc 2364168669, Int.ofNat 26885170096,
    Int.ofNat 10870546661, Int.ofNat 9990035726, Int.ofNat 4528175663, Int.ofNat 1120468705, Int.ofNat 569713987, Int.ofNat 63410583, Int.ofNat 30022571, Int.ofNat 1818810,
    Int.ofNat 711777, Int.ofNat 58185, Int.ofNat 37849, Int.ofNat 18916, Int.ofNat 10342, Int.ofNat 2544, Int.ofNat 1073, Int.ofNat 102,
    Int.ofNat 34, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 67535060052303, Int.ofNat 135728379098440, Int.negSucc 138397738333585, Int.ofNat 141490942713726, Int.negSucc 145241035166114, Int.ofNat 146411441451467, Int.negSucc 144986741134623, Int.ofNat 135402154880324,
    Int.negSucc 118046593283078, Int.ofNat 85737650933433, Int.negSucc 41776334441050, Int.negSucc 18410351067705, Int.ofNat 83423168904942, Int.negSucc 147898293689990, Int.ofNat 189919826936080, Int.negSucc 194518559797130,
    Int.ofNat 146021321794677, Int.negSucc 45016818048362, Int.negSucc 79961433468209, Int.ofNat 187077966913212, Int.negSucc 214657821144487, Int.ofNat 141385166231785, Int.ofNat 10314528592704, Int.negSucc 155264479205629,
    Int.ofNat 193351574488583, Int.negSucc 100640211307805, Int.negSucc 59420879373367, Int.ofNat 151124457598313, Int.negSucc 100864835996080, Int.negSucc 23746798952647, Int.ofNat 100842354532803, Int.negSucc 60546557398272,
    Int.negSucc 31751629280419, Int.ofNat 57855646689623, Int.negSucc 12006251685783, Int.negSucc 28043763903937, Int.ofNat 21167498193529, Int.ofNat 8297165533044, Int.negSucc 16115303376124, Int.negSucc 879687974006,
    Int.ofNat 9641623267363, Int.negSucc 984123430599, Int.negSucc 5172826727132, Int.ofNat 1296850771503, Int.ofNat 2572798499729, Int.negSucc 1200319528431, Int.negSucc 1128527881181, Int.ofNat 824530848337,
    Int.ofNat 352570490640, Int.negSucc 300842745189, Int.ofNat 40526166286, Int.ofNat 7748607855, Int.negSucc 129144567305, Int.negSucc 6419413137, Int.ofNat 27292680198, Int.ofNat 9802413523,
    Int.ofNat 14386324931, Int.ofNat 6410319524, Int.ofNat 1765853104, Int.ofNat 943804573, Int.ofNat 107408385, Int.ofNat 54540654, Int.ofNat 3326645, Int.ofNat 1360791,
    Int.ofNat 71238, Int.ofNat 46191, Int.ofNat 26983, Int.ofNat 15999, Int.ofNat 4541, Int.ofNat 2056, Int.ofNat 217, Int.ofNat 77,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6409066533110, Int.ofNat 10917680362136, Int.negSucc 18553909572278, Int.ofNat 22384673970775, Int.negSucc 35921640821536, Int.ofNat 45410562785464, Int.negSucc 64036497106854, Int.ofNat 77370497310322,
    Int.negSucc 96626130157885, Int.ofNat 107168608803914, Int.negSucc 115605523705359, Int.ofNat 109674910156090, Int.negSucc 89801320169681, Int.ofNat 52982361050696, Int.ofNat 3128660012816, Int.negSucc 62009679309583,
    Int.ofNat 121159902107403, Int.negSucc 145355582380544, Int.ofNat 131795579268241, Int.negSucc 62907456011080, Int.negSucc 36958174343020, Int.ofNat 124141440605416, Int.negSucc 158970832414479, Int.ofNat 98848393513749,
    Int.ofNat 13937354430207, Int.negSucc 116893710350318, Int.ofNat 134704513332331, Int.negSucc 44178077974646, Int.negSucc 62819533420013, Int.ofNat 104238794940596, Int.negSucc 48795509759616, Int.negSucc 45711510008883,
    Int.ofNat 66836714464940, Int.negSucc 15390665305436, Int.negSucc 30256004439948, Int.ofNat 33234111850585, Int.ofNat 237997984942, Int.negSucc 25681101997655, Int.ofNat 9360822015104, Int.ofNat 14333215733216,
    Int.negSucc 8428001776531, Int.negSucc 6743255145984, Int.ofNat 5446353886772, Int.ofNat 2772965648960, Int.negSucc 3115133462266, Int.negSucc 871936516564, Int.ofNat 1509429216203, Int.ofNat 36066043485,
    Int.negSucc 443084829313, Int.ofNat 249294957026, Int.ofNat 10917747975, Int.negSucc 196460015835, Int.negSucc 4210059764, Int.ofNat 22710860644, Int.ofNat 5910425050, Int.ofNat 19993193025,
    Int.ofNat 8594461865, Int.ofNat 2675195001, Int.ofNat 1498558231, Int.ofNat 174082358, Int.ofNat 94839328, Int.ofNat 5854196, Int.ofNat 2530980, Int.ofNat 88129,
    Int.ofNat 53454, Int.ofNat 35730, Int.ofNat 23002, Int.ofNat 7686, Int.ofNat 3737, Int.ofNat 441, Int.ofNat 166, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 28248203487952, Int.negSucc 57573229541898, Int.ofNat 55123045630167, Int.negSucc 54032798127087, Int.ofNat 49728740555944, Int.negSucc 44395408097866, Int.ofNat 36662136174276, Int.negSucc 24147258132393,
    Int.ofNat 11128252560259, Int.ofNat 10547853790698, Int.negSucc 28479452598630, Int.ofNat 55934115293473, Int.negSucc 71487471133896, Int.ofNat 90248462642668, Int.negSucc 86408990604753, Int.ofNat 73055379739548,
    Int.negSucc 34959507089814, Int.negSucc 16950545917945, Int.ofNat 67558097433266, Int.negSucc 108809035753969, Int.ofNat 102151932132123, Int.negSucc 61141477668712, Int.negSucc 19607336071050, Int.ofNat 92598111949406,
    Int.negSucc 110658742479788, Int.ofNat 69630579189810, Int.ofNat 26708972051610, Int.negSucc 93292258044860, Int.ofNat 82566860784238, Int.negSucc 14621224323840, Int.negSucc 65192533692114, Int.ofNat 69272617775392,
    Int.negSucc 4559488757291, Int.negSucc 40803111376728, Int.ofNat 39239430210619, Int.negSucc 1225531798347, Int.negSucc 34932978387721, Int.ofNat 18994781652050, Int.ofNat 19258379110237, Int.negSucc 17786414261939,
    Int.negSucc 7739985902661, Int.ofNat 11226505376060, Int.ofNat 2130473480061, Int.negSucc 5773604376077, Int.ofNat 11806395158, Int.ofNat 2384360443348, Int.negSucc 596629166059, Int.negSucc 585399997595,
    Int.ofNat 557386467054, Int.negSucc 9012242295, Int.negSucc 270618495322, Int.ofNat 9911885485, Int.ofNat 11005371764, Int.negSucc 1625077233, Int.ofNat 26869569561, Int.ofNat 10893261865,
    Int.ofNat 3900321534, Int.ofNat 2282849273, Int.ofNat 270170176, Int.ofNat 157980876, Int.ofNat 9875859, Int.ofNat 4532977, Int.ofNat 115526, Int.ofNat 61530,
    Int.ofNat 43604, Int.ofNat 30460, Int.ofNat 12319, Int.ofNat 6448, Int.ofNat 855, Int.ofNat 342, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19501484405406, Int.negSucc 34502344143989, Int.ofNat 40858466473113, Int.negSucc 37868289820923, Int.ofNat 45808676440582, Int.negSucc 43420190696308, Int.ofNat 51583165263803, Int.negSucc 48034046932482,
    Int.ofNat 53244237563754, Int.negSucc 45663524362980, Int.ofNat 42758930324387, Int.negSucc 28010460804378, Int.ofNat 12147851876910, Int.ofNat 9413654338928, Int.negSucc 35805973617887, Int.ofNat 53563874197680,
    Int.negSucc 72273526821326, Int.ofNat 64319975438367, Int.negSucc 48286032961264, Int.ofNat 5427135076481, Int.ofNat 40664356351050, Int.negSucc 73796266526104, Int.ofNat 84585335532333, Int.negSucc 43443783069111,
    Int.negSucc 13149020553906, Int.ofNat 70057657828084, Int.negSucc 84717887017684, Int.ofNat 33297543281387, Int.ofNat 29817127662515, Int.negSucc 72353863148747, Int.ofNat 52966653539955, Int.ofNat 17974250851775,
    Int.negSucc 52922250253894, Int.ofNat 33956012730111, Int.ofNat 7598622809838, Int.negSucc 41124252526973, Int.ofNat 22553175322369, Int.ofNat 24484580881227, Int.negSucc 26108928044543, Int.negSucc 8733707352911,
    Int.ofNat 17677146592352, Int.ofNat 880025185575, Int.negSucc 8951438340513, Int.ofNat 1499209225035, Int.ofNat 3386880506782, Int.negSucc 1552018973107, Int.negSucc 695236703099, Int.ofNat 959009640271,
    Int.negSucc 69015111193, Int.negSucc 345108884540, Int.ofNat 41489499497, Int.negSucc 9618557000, Int.negSucc 13257916796, Int.ofNat 34993640203, Int.ofNat 13018298210, Int.ofNat 5478349881,
    Int.ofNat 3339951189, Int.ofNat 401783343, Int.ofNat 252310478, Int.ofNat 15951493, Int.ofNat 7777627, Int.ofNat 164373, Int.ofNat 76738, Int.ofNat 48541,
    Int.ofNat 36594, Int.ofNat 18672, Int.ofNat 10545, Int.ofNat 1589, Int.ofNat 676, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3967465236380, Int.ofNat 9805922714260, Int.negSucc 6371991386725, Int.ofNat 6137297755529, Int.negSucc 1438844555103, Int.negSucc 1686347119603, Int.ofNat 7329876818228, Int.negSucc 13984480715065,
    Int.ofNat 19675777395703, Int.negSucc 29355384515611, Int.ofNat 32785717647879, Int.negSucc 42278925814757, Int.ofNat 39178362667428, Int.negSucc 41692307977613, Int.ofNat 27453737030792, Int.negSucc 15852642369004,
    Int.negSucc 7915186064175, Int.ofNat 30617180181204, Int.negSucc 46928276326926, Int.ofNat 57980309175142, Int.negSucc 40999042781792, Int.ofNat 17046758548500, Int.ofNat 25481402115082, Int.negSucc 56932276384603,
    Int.ofNat 58871682478074, Int.negSucc 36422619592280, Int.negSucc 19234039298628, Int.ofNat 56527074776020, Int.negSucc 54151474991159, Int.ofNat 18271883602374, Int.ofNat 39529664654757, Int.negSucc 54295914459086,
    Int.ofNat 16722925909240, Int.ofNat 22833105989756, Int.negSucc 40742612005259, Int.ofNat 16888734025499, Int.ofNat 29280107980877, Int.negSucc 30035540946973, Int.negSucc 10525484665345, Int.ofNat 23284107571023,
    Int.negSucc 291449981145, Int.negSucc 12242190162900, Int.ofNat 3311743752281, Int.ofNat 4441619872572, Int.negSucc 2752131198226, Int.negSucc 751671452265, Int.ofNat 1432736833741, Int.negSucc 180540819350,
    Int.negSucc 413666620604, Int.ofNat 94299800796, Int.negSucc 40058997573, Int.negSucc 28899042406, Int.ofNat 44253124259, Int.ofNat 14612948496, Int.ofNat 7420173948, Int.ofNat 4698045507,
    Int.ofNat 572921673, Int.ofNat 386649485, Int.ofNat 24671308, Int.ofNat 12760516, Int.ofNat 248361, Int.ofNat 111583, Int.ofNat 48558, Int.ofNat 38726,
    Int.ofNat 26692, Int.ofNat 16326, Int.ofNat 2829, Int.ofNat 1276, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13108688036659, Int.ofNat 22452607049662, Int.negSucc 26254420072228, Int.ofNat 22200590450810, Int.negSucc 25927497421745, Int.ofNat 20934452525302, Int.negSucc 23886916195761, Int.ofNat 17129140284814,
    Int.negSucc 17944044082711, Int.ofNat 8816600188309, Int.negSucc 5829974403771, Int.negSucc 5112622870589, Int.ofNat 12493310394518, Int.negSucc 22024010926178, Int.ofNat 30843083616816, Int.negSucc 32220333009044,
    Int.ofNat 34576952173780, Int.negSucc 21067465065628, Int.ofNat 9453090193575, Int.ofNat 14352237549795, Int.negSucc 32599367730177, Int.ofNat 41515077134119, Int.negSucc 39997330220306, Int.ofNat 12526961385563,
    Int.ofNat 15317112384483, Int.negSucc 42806253539701, Int.ofNat 47589908057979, Int.negSucc 17193531854649, Int.negSucc 17446554049704, Int.ofNat 45446708657976, Int.negSucc 38291956017490, Int.negSucc 5965852562595,
    Int.ofNat 34866098917004, Int.negSucc 31663837470323, Int.ofNat 3648446830431, Int.ofNat 31740701575232, Int.negSucc 27404724370310, Int.negSucc 13398235395382, Int.ofNat 26398792454435, Int.negSucc 537410460465,
    Int.negSucc 15109356205215, Int.ofNat 4956547290876, Int.ofNat 5478153833196, Int.negSucc 4031970569289, Int.negSucc 761410474352, Int.ofNat 1942921430703, Int.negSucc 342233887270, Int.negSucc 472351145386,
    Int.ofNat 168700376407, Int.negSucc 79752538871, Int.negSucc 47857889808, Int.ofNat 54441411271, Int.ofNat 15318995255, Int.ofNat 9699301518, Int.ofNat 6360259103, Int.ofNat 783789292,
    Int.ofNat 568906806, Int.ofNat 36563154, Int.ofNat 20018043, Int.ofNat 379957, Int.ofNat 184981, Int.ofNat 42757, Int.ofNat 33663, Int.ofNat 35853,
    Int.ofNat 23872, Int.ofNat 4830, Int.ofNat 2312, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4711212340563, Int.ofNat 7672062660419, Int.negSucc 10208677776153, Int.ofNat 9516173919541, Int.negSucc 12460319342669, Int.ofNat 13010337109454, Int.negSucc 15723372858157, Int.ofNat 17455822524500,
    Int.negSucc 18828641030745, Int.ofNat 21098553883874, Int.negSucc 19474096230591, Int.ofNat 20708993327552, Int.negSucc 14369253519416, Int.ofNat 12326482883701, Int.negSucc 1154505869755, Int.negSucc 5245792342097,
    Int.ofNat 16976551290764, Int.negSucc 24248430296388, Int.ofNat 26801547506195, Int.negSucc 26028659161412, Int.ofNat 11551827360909, Int.ofNat 1962818658394, Int.negSucc 22380558122524, Int.ofNat 33154081537007,
    Int.negSucc 28746439525387, Int.ofNat 14314613667706, Int.ofNat 15576824970933, Int.negSucc 33479987389083, Int.ofNat 31175867354672, Int.negSucc 11268331290233, Int.negSucc 23129413048293, Int.ofNat 35196496942597,
    Int.negSucc 15614694363003, Int.negSucc 11130310364304, Int.ofNat 29642259034836, Int.negSucc 18554956000362, Int.negSucc 16586782350414, Int.ofNat 25829324543177, Int.ofNat 679413759615, Int.negSucc 16973536734119,
    Int.ofNat 5877993663449, Int.ofNat 6428308851346, Int.negSucc 5163920689748, Int.negSucc 763072570606, Int.ofNat 2443030244398, Int.negSucc 535431055031, Int.negSucc 521025279535, Int.ofNat 260520220072,
    Int.negSucc 126265275299, Int.negSucc 68932013307, Int.ofNat 65256505737, Int.ofNat 14867163899, Int.ofNat 12243315902, Int.ofNat 8296401877, Int.ofNat 1029296675, Int.ofNat 804172978,
    Int.ofNat 51964696, Int.ofNat 30050816, Int.ofNat 564648, Int.ofNat 319923, Int.ofNat 32468, Int.ofNat 18538, Int.ofNat 44986, Int.ofNat 32857,
    Int.ofNat 7909, Int.ofNat 4016, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 5118415942424, Int.negSucc 8234284657181, Int.ofNat 9802184420875, Int.negSucc 7168127244133, Int.ofNat 8323833454011, Int.negSucc 4766358755375, Int.ofNat 5336810764585, Int.negSucc 643228486279,
    Int.ofNat 328533194270, Int.ofNat 5296258469595, Int.negSucc 6666528068510, Int.ofNat 12095389440169, Int.negSucc 14044221402875, Int.ofNat 16844237844152, Int.negSucc 17702596775348, Int.ofNat 14732511832612,
    Int.negSucc 12030372947738, Int.ofNat 2234436903122, Int.ofNat 4574368703217, Int.negSucc 15635096692086, Int.ofNat 21083970997732, Int.negSucc 21068603522065, Int.ofNat 15823276946750, Int.ofNat 353608692766,
    Int.negSucc 13769251737338, Int.ofNat 25137473991198, Int.negSucc 24302238516376, Int.ofNat 6799182064723, Int.ofNat 11731644423075, Int.negSucc 26512769171027, Int.ofNat 22911400490629, Int.ofNat 1555825712749,
    Int.negSucc 20418084993939, Int.ofNat 22154882177991, Int.negSucc 6472244231923, Int.negSucc 18476436679975, Int.ofNat 21385236900673, Int.ofNat 3206573895999, Int.negSucc 17339367246839, Int.ofNat 5672585017660,
    Int.ofNat 7204956655645, Int.negSucc 5907578618654, Int.negSucc 813572622494, Int.ofNat 2880027873577, Int.negSucc 725284084640, Int.negSucc 563378682870, Int.ofNat 360940523589, Int.negSucc 175221377884,
    Int.negSucc 90616404191, Int.ofNat 76299997509, Int.ofNat 13169471752, Int.ofNat 14930443279, Int.ofNat 10438639348, Int.ofNat 1298225369, Int.ofNat 1092560296, Int.ofNat 70874290,
    Int.ofNat 43216397, Int.ofNat 795399, Int.ofNat 538255, Int.ofNat 22066, Int.negSucc 7988, Int.ofNat 52227, Int.ofNat 42352, Int.ofNat 12430,
    Int.ofNat 6694, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5212322448816, Int.negSucc 9339209266607, Int.ofNat 10629058621551, Int.negSucc 9840031441873, Int.ofNat 11101027095526, Int.negSucc 10581644380869, Int.ofNat 11382364648938, Int.negSucc 10963175981724,
    Int.ofNat 10641626298154, Int.negSucc 9972749882766, Int.ofNat 7758564299484, Int.negSucc 6362782954506, Int.ofNat 1848893919390, Int.ofNat 548004914579, Int.negSucc 6489341552840, Int.ofNat 9237452751697,
    Int.negSucc 13573705735978, Int.ofNat 14458153845188, Int.negSucc 12780818463138, Int.ofNat 9085218688587, Int.negSucc 86392510825, Int.negSucc 7125838993075, Int.ofNat 15597866082936, Int.negSucc 17942007916128,
    Int.ofNat 12849870354864, Int.negSucc 3531850146409, Int.negSucc 11302751883306, Int.ofNat 19199625028568, Int.negSucc 16636155007732, Int.ofNat 5338365278667, Int.ofNat 12883092546334, Int.negSucc 20420329552950,
    Int.ofNat 11048946967084, Int.ofNat 4491688180125, Int.negSucc 17531773648305, Int.ofNat 14103700934757, Int.ofNat 6167870108311, Int.negSucc 15953682528391, Int.ofNat 4275408393805, Int.ofNat 7684757950515,
    Int.negSucc 6074233618442, Int.negSucc 960063917788, Int.ofNat 3199695578973, Int.negSucc 868467163484, Int.negSucc 605125491278, Int.ofNat 457560148053, Int.negSucc 220708430430, Int.negSucc 111353246962,
    Int.ofNat 87076328688, Int.ofNat 10383788946, Int.ofNat 17593484386, Int.ofNat 12682733023, Int.ofNat 1573481596, Int.ofNat 1427252143, Int.ofNat 92808587, Int.ofNat 59602251,
    Int.ofNat 1050164, Int.ofNat 853560, Int.ofNat 18909, Int.negSucc 44538, Int.ofNat 55170, Int.ofNat 50702, Int.ofNat 18755, Int.ofNat 10711,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 569297123648, Int.ofNat 411112579472, Int.negSucc 762748102977, Int.negSucc 422925816305, Int.ofNat 392793921751, Int.negSucc 2109918793914, Int.ofNat 2360698800621, Int.negSucc 4571920833653,
    Int.ofNat 5013001794792, Int.negSucc 7398659229611, Int.ofNat 7779283285345, Int.negSucc 9554306641785, Int.ofNat 9359146013062, Int.negSucc 9291324906733, Int.ofNat 7817917101229, Int.negSucc 4839171022184,
    Int.ofNat 1760166808786, Int.ofNat 3579981576051, Int.negSucc 7097436815801, Int.ofNat 11200519114923, Int.negSucc 11916368580485, Int.ofNat 9618710936532, Int.negSucc 4828457185518, Int.negSucc 3747016604468,
    Int.ofNat 10125995589370, Int.negSucc 14023926930112, Int.ofNat 11789975730805, Int.negSucc 2127893189493, Int.negSucc 7647012060595, Int.ofNat 14667392325775, Int.negSucc 12674104519352, Int.ofNat 176392588083,
    Int.ofNat 10720397017648, Int.negSucc 13361130794553, Int.ofNat 5968938458096, Int.ofNat 8345672154880, Int.negSucc 12946434807752, Int.ofNat 2023555190209, Int.ofNat 7722241641570, Int.negSucc 5587154085370,
    Int.negSucc 1210538569587, Int.ofNat 3353535234479, Int.negSucc 925671822697, Int.negSucc 650838742249, Int.ofNat 536514637015, Int.negSucc 256185968698, Int.negSucc 129729101519, Int.ofNat 96997614673,
    Int.ofNat 6923015749, Int.ofNat 20032556501, Int.ofNat 14895353828, Int.ofNat 1833647078, Int.ofNat 1793344896, Int.ofNat 116708133, Int.ofNat 78900467, Int.ofNat 1294729,
    Int.ofNat 1264468, Int.ofNat 31949, Int.negSucc 86352, Int.ofNat 51265, Int.ofNat 55583, Int.ofNat 27176, Int.ofNat 16458, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3401149720916, Int.ofNat 6353326659116, Int.negSucc 6754277869148, Int.ofNat 6270449137753, Int.negSucc 6519237271464, Int.ofNat 5936598043254, Int.negSucc 5829415344270, Int.ofNat 5025444182498,
    Int.negSucc 4284430685849, Int.ofNat 3125237166106, Int.negSucc 1516663213679, Int.negSucc 26970319090, Int.ofNat 2423837284339, Int.negSucc 4070452495920, Int.ofNat 6491611036322, Int.negSucc 7448053053546,
    Int.ofNat 8313979848983, Int.negSucc 7426300530308, Int.ofNat 5155748606296, Int.negSucc 1931293317838, Int.negSucc 2909055879474, Int.ofNat 6574967202329, Int.negSucc 9540083475028, Int.ofNat 9337819128816,
    Int.negSucc 5441245022426, Int.negSucc 152598962903, Int.ofNat 7250743786655, Int.negSucc 10729840458225, Int.ofNat 8733461731671, Int.negSucc 2579557375512, Int.negSucc 6646761843199, Int.ofNat 11042901730459,
    Int.negSucc 7140559923575, Int.negSucc 826891049644, Int.ofNat 8788015338467, Int.negSucc 8871987904864, Int.negSucc 448968405673, Int.ofNat 7203785332551, Int.negSucc 4515749960228, Int.negSucc 1519483191830,
    Int.ofNat 3307680757326, Int.negSucc 874679282802, Int.negSucc 700686430995, Int.ofNat 585217474612, Int.negSucc 275761446475, Int.negSucc 144561417744, Int.ofNat 105403766076, Int.ofNat 3394386167,
    Int.ofNat 22036574060, Int.ofNat 16926674144, Int.ofNat 2055695466, Int.ofNat 2168029308, Int.ofNat 140937397, Int.ofNat 100315968, Int.ofNat 1491156, Int.ofNat 1751179,
    Int.ofNat 69106, Int.negSucc 125718, Int.ofNat 38459, Int.ofNat 54290, Int.ofNat 37829, Int.ofNat 24296, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1038172655427, Int.ofNat 2241217768880, Int.negSucc 2300504195696, Int.ofNat 2706263374736, Int.negSucc 2950981771231, Int.ofNat 3579091748015, Int.negSucc 3932996789937, Int.ofNat 4685708678048,
    Int.negSucc 4999114090644, Int.ofNat 5636610375755, Int.negSucc 5653356526269, Int.ofNat 5760461972725, Int.negSucc 5143377738836, Int.ofNat 4234183250081, Int.negSucc 2739900864291, Int.ofNat 634099167521,
    Int.ofNat 1506379195708, Int.negSucc 4072265418235, Int.ofNat 5756127028232, Int.negSucc 6858105706332, Int.ofNat 6377361166832, Int.negSucc 4137373687955, Int.ofNat 926340353554, Int.ofNat 3472350076020,
    Int.negSucc 6538377341134, Int.ofNat 7663649622318, Int.negSucc 5904336955647, Int.ofNat 702427487422, Int.ofNat 4384055548765, Int.negSucc 7857465299471, Int.ofNat 7030990250761, Int.negSucc 1046598454021,
    Int.negSucc 4756012998338, Int.ofNat 7292221483344, Int.negSucc 4586301725821, Int.negSucc 2448855823839, Int.ofNat 6118382231088, Int.negSucc 3066957372845, Int.negSucc 1798781461543, Int.ofNat 3052650208640,
    Int.negSucc 718962092578, Int.negSucc 748645002059, Int.ofNat 595094098708, Int.negSucc 275538632273, Int.negSucc 154883670243, Int.ofNat 111608398707, Int.ofNat 475708284, Int.ofNat 23411265784,
    Int.ofNat 18626380501, Int.ofNat 2218389734, Int.ofNat 2522429565, Int.ofNat 163415081, Int.ofNat 122545176, Int.ofNat 1609286, Int.ofNat 2277152, Int.ofNat 134054,
    Int.negSucc 153714, Int.ofNat 15926, Int.ofNat 44310, Int.ofNat 50599, Int.ofNat 34467, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1807026429142, Int.negSucc 3547022295485, Int.ofNat 3506576406736, Int.negSucc 3325335318741, Int.ofNat 3138421128672, Int.negSucc 2796043478591, Int.ofNat 2385830196238, Int.negSucc 1815888597516,
    Int.ofNat 1100420413131, Int.negSucc 264996413920, Int.negSucc 765962653525, Int.ofNat 1790085280146, Int.negSucc 2949371792580, Int.ofNat 3865805265557, Int.negSucc 4655071507838, Int.ofNat 4920149612200,
    Int.negSucc 4611782561879, Int.ofNat 3672590009315, Int.negSucc 1840732462215, Int.negSucc 228787031602, Int.ofNat 2782008506910, Int.negSucc 4611762249887, Int.ofNat 5544998544595, Int.negSucc 5001594562614,
    Int.ofNat 2473582896878, Int.ofNat 623638377798, Int.negSucc 4189525791271, Int.ofNat 5893609842239, Int.negSucc 4829151803983, Int.ofNat 1777806161638, Int.ofNat 2935886403223, Int.negSucc 5513289988250,
    Int.ofNat 4483212605444, Int.negSucc 976086713328, Int.negSucc 3487407617102, Int.ofNat 4601324668341, Int.negSucc 1531343603785, Int.negSucc 1951031603304, Int.ofNat 2610669541379, Int.negSucc 488108979669,
    Int.negSucc 783308727239, Int.ofNat 563625507355, Int.negSucc 254655913073, Int.negSucc 159900083108, Int.ofNat 114975563401, Int.negSucc 1242208239, Int.ofNat 24009234157, Int.ofNat 19860696441,
    Int.ofNat 2305639993, Int.ofNat 2825030849, Int.ofNat 181880879, Int.ofNat 143856671, Int.ofNat 1636710, Int.ofNat 2795886, Int.ofNat 223609, Int.negSucc 162965,
    Int.negSucc 15307, Int.ofNat 24057, Int.ofNat 65048, Int.ofNat 47000, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1209141252845, Int.negSucc 2441182095998, Int.ofNat 2535922519438, Int.negSucc 2666511681764, Int.ofNat 2861121003110, Int.negSucc 3057432469403, Int.ofNat 3297033089696, Int.negSucc 3468943392415,
    Int.ofNat 3644761491224, Int.negSucc 3638272244001, Int.ofNat 3581880573259, Int.negSucc 3193660220777, Int.ofNat 2717592526017, Int.negSucc 1787665380351, Int.ofNat 813654850971, Int.ofNat 571318774716,
    Int.negSucc 1802947075943, Int.ofNat 3076341770556, Int.negSucc 3872640584940, Int.ofNat 4037238141093, Int.negSucc 3544972382096, Int.ofNat 1940005610097, Int.negSucc 100294599457, Int.negSucc 2286844087616,
    Int.ofNat 3837902895805, Int.negSucc 4282158241541, Int.ofNat 3346937836268, Int.negSucc 625538327672, Int.negSucc 1960558027867, Int.ofNat 4026893567423, Int.negSucc 3969096280345, Int.ofNat 1455911509558,
    Int.ofNat 1347733471176, Int.negSucc 3448005444454, Int.ofNat 2915432975275, Int.negSucc 199872546768, Int.negSucc 1909985768104, Int.ofNat 2036361343942, Int.negSucc 229475523912, Int.negSucc 791307785341,
    Int.ofNat 495129700564, Int.negSucc 215670629364, Int.negSucc 158998401607, Int.ofNat 115020875513, Int.negSucc 1402848844, Int.ofNat 23755903235, Int.ofNat 20527998890, Int.ofNat 2309074099,
    Int.ofNat 3046183582, Int.ofNat 194261408, Int.ofNat 162285706, Int.ofNat 1582612, Int.ofNat 3260377, Int.ofNat 326958, Int.negSucc 150525, Int.negSucc 52117,
    Int.negSucc 6379, Int.ofNat 80387, Int.ofNat 61622, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 920985843856, Int.ofNat 1935494347425, Int.negSucc 1747982085536, Int.ofNat 1742605237010, Int.negSucc 1444790658776, Int.ofNat 1315254147311, Int.negSucc 879899452437, Int.ofNat 593792675104,
    Int.negSucc 8355162029, Int.negSucc 443031358301, Int.ofNat 1130836209992, Int.negSucc 1682296193512, Int.ofNat 2307444347405, Int.negSucc 2768950580819, Int.ofNat 3024473244075, Int.negSucc 3088775124513,
    Int.ofNat 2625259852118, Int.negSucc 2025981328750, Int.ofNat 760342907341, Int.ofNat 391711656509, Int.negSucc 1866699872229, Int.ofNat 2809497377878, Int.negSucc 3238119118420, Int.ofNat 2929468895710,
    Int.negSucc 1497260500738, Int.negSucc 80639361412, Int.ofNat 2087656354783, Int.negSucc 3059752126879, Int.ofNat 2857209527045, Int.negSucc 1580332593164, Int.negSucc 785506642829, Int.ofNat 2241404926212,
    Int.negSucc 2584507387258, Int.ofNat 1369430726608, Int.ofNat 718750240174, Int.negSucc 1668454733097, Int.ofNat 1408116531823, Int.ofNat 5989135700, Int.negSucc 762106228787, Int.ofNat 399987520239,
    Int.negSucc 164118926381, Int.negSucc 151868303846, Int.ofNat 111516938406, Int.ofNat 23570609, Int.ofNat 22665032846, Int.ofNat 20570984050, Int.ofNat 2229266085, Int.ofNat 3162814450,
    Int.ofNat 199056025, Int.ofNat 175922416, Int.ofNat 1473392, Int.ofNat 3631613, Int.ofNat 427466, Int.negSucc 119688, Int.negSucc 89565, Int.negSucc 44747,
    Int.ofNat 95513, Int.ofNat 77698, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 922149806711, Int.ofNat 1881602784283, Int.negSucc 1908773317980, Int.ofNat 1994587845725, Int.negSucc 2081739146775, Int.ofNat 2177434264809, Int.negSucc 2295260961867, Int.ofNat 2333075907587,
    Int.negSucc 2419881924223, Int.ofNat 2301045428009, Int.negSucc 2262635394765, Int.ofNat 1877287477419, Int.negSucc 1613360511602, Int.ofNat 904028286259, Int.negSucc 379982123745, Int.negSucc 547045123574,
    Int.ofNat 1193769073147, Int.negSucc 1969335200446, Int.ofNat 2375706265870, Int.negSucc 2443943930776, Int.ofNat 2187648533587, Int.negSucc 1234474189020, Int.ofNat 298750175320, Int.ofNat 1120357712125,
    Int.negSucc 1952684259432, Int.ofNat 2421422753105, Int.negSucc 2101379564335, Int.ofNat 850091729684, Int.ofNat 366351101733, Int.negSucc 1760988281755, Int.ofNat 2010603709911, Int.negSucc 1366354273101,
    Int.ofNat 211358947895, Int.ofNat 1148987533827, Int.negSucc 1280504931121, Int.ofNat 811213670300, Int.ofNat 178438284738, Int.negSucc 692219706432, Int.ofNat 292426868364, Int.negSucc 107336961738,
    Int.negSucc 138695288721, Int.ofNat 104573350424, Int.ofNat 2731787232, Int.ofNat 20839277783, Int.ofNat 19983865634, Int.ofNat 2075407470, Int.ofNat 3162326702, Int.ofNat 195641798,
    Int.ofNat 183238618, Int.ofNat 1341866, Int.ofNat 3883104, Int.ofNat 506802, Int.negSucc 79742, Int.negSucc 121771, Int.negSucc 86632, Int.ofNat 109125,
    Int.ofNat 94230, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 546530401467, Int.negSucc 1222980356019, Int.ofNat 1028398217656, Int.negSucc 1094667617148, Int.ofNat 823400593336, Int.negSucc 815127276492, Int.ofNat 452263394900, Int.negSucc 353282310131,
    Int.negSucc 101636626086, Int.ofNat 296304642626, Int.negSucc 801680021843, Int.ofNat 1059341889741, Int.negSucc 1501252796888, Int.ofNat 1725422695012, Int.negSucc 1911498787764, Int.ofNat 1946254948295,
    Int.negSucc 1671687494575, Int.ofNat 1380209935411, Int.negSucc 601445635928, Int.ofNat 27693899845, Int.ofNat 924787238540, Int.negSucc 1427513531567, Int.ofNat 1858538514819, Int.negSucc 1792549899230,
    Int.ofNat 1180293620348, Int.negSucc 479416139510, Int.negSucc 696118835346, Int.ofNat 1254182577297, Int.negSucc 1608614674331, Int.ofNat 1207667669341, Int.negSucc 260640222573, Int.negSucc 449781793791,
    Int.ofNat 1150021365952, Int.negSucc 838213136821, Int.ofNat 317816074237, Int.ofNat 269003821061, Int.negSucc 587080229220, Int.ofNat 187413256601, Int.negSucc 52872300568, Int.negSucc 120331246607,
    Int.ofNat 94661997606, Int.ofNat 6160313974, Int.ofNat 18454765413, Int.ofNat 18813637780, Int.ofNat 1863576843, Int.ofNat 3044798070, Int.ofNat 184409588, Int.ofNat 183374859,
    Int.ofNat 1214943, Int.ofNat 4000708, Int.ofNat 550092, Int.negSucc 43402, Int.negSucc 143182, Int.negSucc 126073, Int.ofNat 119898, Int.ofNat 109935,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 567741530399, Int.negSucc 1223315890402, Int.ofNat 1177813794458, Int.negSucc 1294564356560, Int.ofNat 1292769283538, Int.negSucc 1410661357612, Int.ofNat 1440477112237, Int.negSucc 1513018575758,
    Int.ofNat 1545138927046, Int.negSucc 1506244228847, Int.ofNat 1493404704874, Int.negSucc 1270052355251, Int.ofNat 1158741489279, Int.negSucc 709076936847, Int.ofNat 473215793946, Int.ofNat 148382864513,
    Int.negSucc 456151346234, Int.ofNat 1039952417177, Int.negSucc 1258750307739, Int.ofNat 1471280684101, Int.negSucc 1399603262585, Int.ofNat 998219624018, Int.negSucc 596758322885, Int.negSucc 232826238890,
    Int.ofNat 653375990816, Int.negSucc 1212172553403, Int.ofNat 1175756308087, Int.negSucc 857970776123, Int.ofNat 366228662556, Int.ofNat 439928530645, Int.negSucc 658418535341, Int.ofNat 872205853725,
    Int.negSucc 435685499873, Int.negSucc 29061539091, Int.ofNat 281766773296, Int.negSucc 459801570358, Int.ofNat 97499019966, Int.negSucc 6944912119, Int.negSucc 98326432483, Int.ofNat 82570869870,
    Int.ofNat 9632854809, Int.ofNat 15732804804, Int.ofNat 17155026324, Int.ofNat 1614053783, Int.ofNat 2822960495, Int.ofNat 166689173, Int.ofNat 176310438, Int.ofNat 1105383,
    Int.ofNat 3979609, Int.ofNat 550274, Int.negSucc 22667, Int.negSucc 149898, Int.negSucc 156718, Int.ofNat 126693, Int.ofNat 123396, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 416319415395, Int.ofNat 937001641935, Int.negSucc 795519048936, Int.ofNat 868765910390, Int.negSucc 676860512516, Int.ofNat 716671093670, Int.negSucc 458751302556, Int.ofNat 457176680054,
    Int.negSucc 125949299247, Int.ofNat 76868929799, Int.ofNat 309437220008, Int.negSucc 397619840995, Int.ofNat 775113951534, Int.negSucc 865596545268, Int.ofNat 1116046010755, Int.negSucc 1141625178200,
    Int.ofNat 1121975835269, Int.negSucc 1015015201134, Int.ofNat 648398265791, Int.negSucc 409863489913, Int.negSucc 186764503890, Int.ofNat 423847569019, Int.negSucc 896184107705, Int.ofNat 917203402400,
    Int.negSucc 880610028802, Int.ofNat 617123099299, Int.negSucc 77984359767, Int.negSucc 189077516649, Int.ofNat 675798802820, Int.negSucc 564084777830, Int.ofNat 491334330903, Int.negSucc 137659951001,
    Int.negSucc 221976108125, Int.ofNat 238145388502, Int.negSucc 327435854186, Int.ofNat 30513976410, Int.ofNat 26618548778, Int.negSucc 74756605268, Int.ofNat 69290703630, Int.ofNat 12519125997,
    Int.ofNat 12905193814, Int.ofNat 15139484034, Int.ofNat 1348270146, Int.ofNat 2519968554, Int.ofNat 144484226, Int.ofNat 162867897, Int.ofNat 1010911, Int.ofNat 3821589,
    Int.ofNat 509997, Int.negSucc 24616, Int.negSucc 140659, Int.negSucc 173247, Int.ofNat 128755, Int.ofNat 133268, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 243366825038, Int.ofNat 621136717377, Int.negSucc 517985380007, Int.ofNat 676356402159, Int.negSucc 606390490846, Int.ofNat 773412777057, Int.negSucc 733377056508, Int.ofNat 881398590870,
    Int.negSucc 861055901617, Int.ofNat 947093941182, Int.negSucc 927713964489, Int.ofNat 897517782322, Int.negSucc 854874685842, Int.ofNat 661765996372, Int.negSucc 578468907842, Int.ofNat 220887058067,
    Int.negSucc 107900495582, Int.negSucc 326786136074, Int.ofNat 413793238474, Int.negSucc 740122916190, Int.ofNat 720597635864, Int.negSucc 736494683859, Int.ofNat 582203211156, Int.negSucc 244038954678,
    Int.ofNat 64606924449, Int.ofNat 384615021233, Int.negSucc 387245280670, Int.ofNat 567877089065, Int.negSucc 343303084230, Int.ofNat 149616659311, Int.ofNat 34796238717, Int.negSucc 284374830728,
    Int.ofNat 166929955647, Int.negSucc 206291137441, Int.negSucc 11307620656, Int.ofNat 46737104035, Int.negSucc 51869035632, Int.ofNat 55860216840, Int.ofNat 14368756560, Int.ofNat 10180973338,
    Int.ofNat 12919494344, Int.ofNat 1085985318, Int.ofNat 2165483379, Int.ofNat 120092928, Int.ofNat 144550837, Int.ofNat 920119, Int.ofNat 3534904, Int.ofNat 440397,
    Int.negSucc 48840, Int.negSucc 117170, Int.negSucc 172660, Int.ofNat 125848, Int.ofNat 138494, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 336387731913, Int.negSucc 707803559526, Int.ofNat 657708483618, Int.negSucc 686336199461, Int.ofNat 607111020264, Int.negSucc 632368537414, Int.ofNat 506524108072, Int.negSucc 526794575913,
    Int.ofNat 338553786138, Int.negSucc 350197170170, Int.ofNat 95358393442, Int.negSucc 97524674513, Int.negSucc 202409862430, Int.ofNat 201722767284, Int.negSucc 487127528653, Int.ofNat 468311766611,
    Int.negSucc 644786292643, Int.ofNat 585305083360, Int.negSucc 560215490705, Int.ofNat 459566140776, Int.negSucc 213072939333, Int.ofNat 120186414976, Int.ofNat 232488236236, Int.negSucc 230449066605,
    Int.ofNat 471269269576, Int.negSucc 332339812119, Int.ofNat 308204105822, Int.negSucc 132773732183, Int.negSucc 76032515965, Int.ofNat 99194007998, Int.negSucc 257890697509, Int.ofNat 94326057510,
    Int.negSucc 108069603664, Int.negSucc 30672857001, Int.ofNat 54724604286, Int.negSucc 31654264996, Int.ofNat 43208712565, Int.ofNat 14984501687, Int.ofNat 7721479261, Int.ofNat 10650397186,
    Int.ofNat 843142698, Int.ofNat 1790967799, Int.ofNat 95716172, Int.ofNat 123261486, Int.ofNat 821345, Int.ofNat 3136724, Int.ofNat 357299, Int.negSucc 87555,
    Int.negSucc 83663, Int.negSucc 155035, Int.ofNat 118302, Int.ofNat 138494, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1771680733, Int.negSucc 141513238959, Int.ofNat 16507771123, Int.negSucc 182182712603, Int.ofNat 75670193944, Int.negSucc 259149213285, Int.ofNat 169392603788, Int.negSucc 360632793879,
    Int.ofNat 285281360004, Int.negSucc 462741337969, Int.ofNat 397957928437, Int.negSucc 526639439259, Int.ofNat 467317525923, Int.negSucc 503865569875, Int.ofNat 446917496570, Int.negSucc 356688835424,
    Int.ofNat 308005770036, Int.negSucc 93388553418, Int.ofNat 74069290223, Int.ofNat 200590718434, Int.negSucc 160167195910, Int.ofNat 376794461641, Int.negSucc 265517942659, Int.ofNat 316516348168,
    Int.negSucc 180636852522, Int.ofNat 60078680499, Int.ofNat 525245122, Int.negSucc 173898012369, Int.ofNat 94063093569, Int.negSucc 187361310415, Int.ofNat 37473423184, Int.negSucc 38000883401,
    Int.negSucc 33466330877, Int.ofNat 53459557695, Int.negSucc 15484423729, Int.ofNat 32034193535, Int.ofNat 14423360413, Int.ofNat 5627672141, Int.ofNat 8472637202, Int.ofNat 630662470,
    Int.ofNat 1425206061, Int.ofNat 73145658, Int.ofNat 100974191, Int.ofNat 709757, Int.ofNat 2655754, Int.ofNat 276380, Int.negSucc 128374, Int.negSucc 45840,
    Int.negSucc 123510, Int.ofNat 106949, Int.ofNat 133268, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 332790438439, Int.ofNat 573962921484, Int.negSucc 660527062129, Int.ofNat 568456661123, Int.negSucc 640668549210, Int.ofNat 549356939949, Int.negSucc 592728551949, Int.ofNat 501863879160,
    Int.negSucc 498038807288, Int.ofNat 408467554912, Int.negSucc 339894010079, Int.ofNat 257279457867, Int.negSucc 116305769722, Int.ofNat 54807512930, Int.ofNat 144303754600, Int.negSucc 161536102820,
    Int.ofNat 374231122588, Int.negSucc 322990179534, Int.ofNat 481118699224, Int.negSucc 355612073173, Int.ofNat 397911607938, Int.negSucc 233867249105, Int.ofNat 150659745216, Int.negSucc 27206253632,
    Int.negSucc 117747703846, Int.ofNat 123602386074, Int.negSucc 233395904076, Int.ofNat 122535984609, Int.negSucc 150361488578, Int.ofNat 23159788699, Int.negSucc 4696481469, Int.negSucc 36094513284,
    Int.ofNat 51394102766, Int.negSucc 15287520725, Int.ofNat 26078445930, Int.ofNat 9027439967, Int.ofNat 4522767427, Int.ofNat 5902023149, Int.ofNat 489451236, Int.ofNat 1046912066,
    Int.ofNat 54367263, Int.ofNat 78662283, Int.ofNat 321259, Int.ofNat 2185124, Int.ofNat 302006, Int.negSucc 243875, Int.ofNat 83421, Int.negSucc 177728,
    Int.ofNat 92975, Int.ofNat 123396, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r1_e0_M : List (List Int) := c2_LL_2_r1_e0_p0 ++ c2_LL_2_r1_e0_p1 ++ c2_LL_2_r1_e0_p2 ++ c2_LL_2_r1_e0_p3 ++ c2_LL_2_r1_e0_p4 ++ c2_LL_2_r1_e0_p5 ++ c2_LL_2_r1_e0_p6
private def c2_LL_2_r1_e0 : List (List Int) × Nat := (c2_LL_2_r1_e0_M, 1003619408518584)
private def c2_LL_2_r1 : List (List (List Int) × Nat) := [c2_LL_2_r1_e0]

private def c2_LL_2_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 4889279096928337900, Int.negSucc 8422993027562566759, Int.ofNat 4935346686728647893, Int.negSucc 823927058325937133, Int.negSucc 2175996338580628513, Int.ofNat 3055315023573821556, Int.negSucc 2082613392710829997, Int.ofNat 442599453548388114,
    Int.ofNat 727604606096731840, Int.negSucc 1033505339545010006, Int.ofNat 762842858072102213, Int.negSucc 375606244791431259, Int.ofNat 124091763946219321, Int.negSucc 23742805402027675, Int.ofNat 519016966704961, Int.ofNat 1113616290850187,
    Int.negSucc 431946301479363, Int.ofNat 51715913424734, Int.ofNat 110470417918513, Int.negSucc 6138392769343, Int.negSucc 128415838088533, Int.ofNat 58584423925853, Int.ofNat 75167599122625, Int.negSucc 61823388565022,
    Int.negSucc 27316445880369, Int.ofNat 38435442460651, Int.ofNat 5410858004622, Int.negSucc 16812933834492, Int.negSucc 1630195415653, Int.ofNat 5587075247699, Int.ofNat 2517833168193, Int.negSucc 1955725680354,
    Int.negSucc 1428927209122, Int.ofNat 1243898204317, Int.negSucc 601627397843, Int.negSucc 1012645463510, Int.ofNat 1504976550750, Int.ofNat 705541824652, Int.negSucc 1255783818530, Int.negSucc 399699633979,
    Int.ofNat 696249129772, Int.ofNat 193318203337, Int.negSucc 301883506906, Int.negSucc 90774062742, Int.ofNat 113565236793, Int.ofNat 50755011130, Int.negSucc 39578957577, Int.negSucc 36092864667,
    Int.ofNat 10896672941, Int.ofNat 27823655464, Int.ofNat 2678813168, Int.negSucc 18897777630, Int.negSucc 10595210757, Int.ofNat 7013689214, Int.ofNat 13286313113, Int.ofNat 6098183321,
    Int.negSucc 7560316711, Int.negSucc 12263593464, Int.negSucc 4329298981, Int.ofNat 3464974589, Int.ofNat 5774194217, Int.ofNat 4545424708, Int.ofNat 1560025344, Int.negSucc 512274782,
    Int.negSucc 1131137464, Int.negSucc 1046738057, Int.negSucc 661335934, Int.negSucc 343709585, Int.negSucc 154332812, Int.negSucc 58795789, Int.negSucc 20843264, Int.negSucc 6269732,
    Int.negSucc 1815040, Int.negSucc 440206, Int.negSucc 102231, Int.negSucc 18273, Int.negSucc 2549, Int.ofNat 92, Int.ofNat 187, Int.ofNat 89
],
  [
    Int.negSucc 5707917301644929147, Int.ofNat 9283753428750048469, Int.negSucc 3907547918111262211, Int.negSucc 2115743497066913688, Int.ofNat 5944892510723747827, Int.negSucc 6153603121792483020, Int.ofNat 3534018215900670798, Int.negSucc 280073311935156801,
    Int.negSucc 1740814858989292600, Int.ofNat 2078641452623526483, Int.negSucc 1428634492236216978, Int.ofNat 663665623791160739, Int.negSucc 203451943408163491, Int.ofNat 32799988704507275, Int.ofNat 1767592657146973, Int.negSucc 2349114351761516,
    Int.ofNat 763138117394242, Int.negSucc 53465848185853, Int.negSucc 225255098306656, Int.negSucc 8644540609960, Int.ofNat 267434406126563, Int.negSucc 106525196775173, Int.negSucc 154110481613154, Int.ofNat 116268720762072,
    Int.ofNat 58563391381016, Int.negSucc 71586799803878, Int.negSucc 20038101691500, Int.ofNat 34717979738753, Int.ofNat 5400403021661, Int.negSucc 14418775128888, Int.ofNat 640735726280, Int.ofNat 3856640173155,
    Int.ofNat 930338260, Int.ofNat 933085517068, Int.negSucc 2696952856724, Int.negSucc 2159842237784, Int.ofNat 3528742889364, Int.ofNat 1742965468959, Int.negSucc 2556683965969, Int.negSucc 986008523355,
    Int.ofNat 1297807155752, Int.ofNat 440165611162, Int.negSucc 510656811568, Int.negSucc 171403606802, Int.ofNat 167379693416, Int.ofNat 73506622583, Int.negSucc 45450211865, Int.negSucc 45846069049,
    Int.ofNat 1521915760, Int.ofNat 36791576074, Int.ofNat 20210155837, Int.negSucc 27344864829, Int.negSucc 33574748494, Int.ofNat 11560280069, Int.ofNat 35475453589, Int.ofNat 9191273612,
    Int.negSucc 18612062825, Int.negSucc 20997856539, Int.negSucc 9252890921, Int.ofNat 5977818063, Int.ofNat 12608858881, Int.ofNat 8660687146, Int.ofNat 3016451326, Int.negSucc 871286790,
    Int.negSucc 2383963942, Int.negSucc 2044745694, Int.negSucc 1323826784, Int.negSucc 688541248, Int.negSucc 301635421, Int.negSucc 119369937, Int.negSucc 40148256, Int.negSucc 12818310,
    Int.negSucc 3463376, Int.negSucc 903149, Int.negSucc 193150, Int.negSucc 37833, Int.negSucc 4546, Int.ofNat 104, Int.ofNat 398, Int.ofNat 171
],
  [
    Int.negSucc 3616618520959661284, Int.ofNat 7857010329488114461, Int.negSucc 9127869521596295996, Int.ofNat 9661334852777650029, Int.negSucc 8310543530473921037, Int.ofNat 5108927150870492894, Int.negSucc 1336478325460740106, Int.negSucc 1424815685388230981,
    Int.ofNat 2413914101606484032, Int.negSucc 2005467986917196624, Int.ofNat 1111110731427015528, Int.negSucc 412315463591237722, Int.ofNat 84395348813095803, Int.ofNat 3097817356686928, Int.negSucc 7534183887896741, Int.ofNat 2220100412157921,
    Int.negSucc 444198992833587, Int.negSucc 76663459632741, Int.ofNat 232349237367024, Int.ofNat 64731189244498, Int.negSucc 273092023463108, Int.ofNat 57632816904004, Int.ofNat 181535355520535, Int.negSucc 96241740782465,
    Int.negSucc 78642421060041, Int.ofNat 67964581164702, Int.ofNat 23248881842920, Int.negSucc 31219974473915, Int.negSucc 8370159684865, Int.ofNat 10559826641659, Int.ofNat 6756880751726, Int.negSucc 3698099425916,
    Int.negSucc 3240553077041, Int.ofNat 2274148953710, Int.negSucc 1252453859630, Int.negSucc 1789914252878, Int.ofNat 3131320902534, Int.ofNat 1231371947355, Int.negSucc 2597027244096, Int.negSucc 701837310345,
    Int.ofNat 1434156074404, Int.ofNat 347108049082, Int.negSucc 619361154379, Int.negSucc 169334741238, Int.ofNat 231829617020, Int.ofNat 98857323999, Int.negSucc 80571168017, Int.negSucc 72334814565,
    Int.ofNat 22573392758, Int.ofNat 56745519085, Int.ofNat 4661026025, Int.negSucc 39384217237, Int.negSucc 20690664666, Int.ofNat 15731856851, Int.ofNat 26518792873, Int.ofNat 10987607132,
    Int.negSucc 15543038899, Int.negSucc 24312163974, Int.negSucc 8270766701, Int.ofNat 7328534149, Int.ofNat 11601802399, Int.ofNat 8914513722, Int.ofNat 2975719256, Int.negSucc 1110557579,
    Int.negSucc 2282243542, Int.negSucc 2075311941, Int.negSucc 1302878658, Int.negSucc 672040417, Int.negSucc 300305108, Int.negSucc 113881503, Int.negSucc 40142940, Int.negSucc 12042094,
    Int.negSucc 3461034, Int.negSucc 837743, Int.negSucc 192480, Int.negSucc 34175, Int.negSucc 4584, Int.ofNat 242, Int.ofNat 376, Int.ofNat 173
],
  [
    Int.ofNat 11107318313195132454, Int.negSucc 21103140394894119797, Int.ofNat 17797501761876632924, Int.negSucc 12607606475374063025, Int.ofNat 6489137587606043987, Int.negSucc 967461102507424243, Int.negSucc 2561601662189611026, Int.ofNat 3637252320721517897,
    Int.negSucc 2917264361475675067, Int.ofNat 1582830970390880259, Int.negSucc 536113750521240409, Int.ofNat 44755311632103290, Int.ofNat 64189555908160513, Int.negSucc 38997947002617899, Int.ofNat 10151728276054565, Int.negSucc 923985203206431,
    Int.negSucc 87198718691645, Int.ofNat 246020302449404, Int.negSucc 213097725023779, Int.negSucc 165459030261062, Int.ofNat 282629997561530, Int.ofNat 17957602598763, Int.negSucc 206293533118411, Int.ofNat 54927452686591,
    Int.ofNat 103098710923714, Int.negSucc 50453539698922, Int.negSucc 43909639329631, Int.ofNat 28798859707263, Int.ofNat 14986579137604, Int.negSucc 12239585023086, Int.negSucc 2506271295817, Int.ofNat 2675794642029,
    Int.ofNat 943527282648, Int.ofNat 1327469264486, Int.negSucc 3006347605127, Int.negSucc 2019466789455, Int.ofNat 3659148938352, Int.ofNat 1458216510370, Int.negSucc 2623846142436, Int.negSucc 773479456466,
    Int.ofNat 1334820242850, Int.ofNat 329436610551, Int.negSucc 531951441739, Int.negSucc 124231588392, Int.ofNat 180966372614, Int.ofNat 55332601844, Int.negSucc 55201663691, Int.negSucc 39113288451,
    Int.ofNat 8809389739, Int.ofNat 34596692403, Int.ofNat 15138971970, Int.negSucc 27247478775, Int.negSucc 30894731837, Int.ofNat 12528035091, Int.ofNat 35265717514, Int.ofNat 8105751392,
    Int.negSucc 20080716514, Int.negSucc 20830128324, Int.negSucc 8004134347, Int.ofNat 6589702709, Int.ofNat 12634743894, Int.ofNat 8412789244, Int.ofNat 2675698665, Int.negSucc 1035657957,
    Int.negSucc 2409218190, Int.negSucc 2017708411, Int.negSucc 1279834926, Int.negSucc 659028649, Int.negSucc 285371278, Int.negSucc 111768614, Int.negSucc 37327298, Int.negSucc 11765741,
    Int.negSucc 3165573, Int.negSucc 811494, Int.negSucc 172556, Int.negSucc 32688, Int.negSucc 3702, Int.ofNat 240, Int.ofNat 394, Int.ofNat 163
],
  [
    Int.negSucc 10400668463657076979, Int.ofNat 18680732215400781354, Int.negSucc 12939689100899309804, Int.ofNat 5347820929098139104, Int.ofNat 1647254840033632300, Int.negSucc 5922993227248453706, Int.ofNat 6739993362072382499, Int.negSucc 5009606799484481683,
    Int.ofNat 2490571391236426976, Int.negSucc 596124274280298164, Int.negSucc 237325021458875938, Int.ofNat 331549197940881904, Int.negSucc 176546129969141543, Int.ofNat 51197226661549309, Int.negSucc 5102738774438842, Int.negSucc 1462743608658609,
    Int.ofNat 555091477679344, Int.negSucc 365975951157876, Int.ofNat 136607270641668, Int.ofNat 299307238343552, Int.negSucc 251959206943134, Int.negSucc 138329351219272, Int.ofNat 233445899874194, Int.ofNat 7594796840317,
    Int.negSucc 133899309252525, Int.ofNat 27385637135329, Int.ofNat 55498305711286, Int.negSucc 17746564355716, Int.negSucc 22326835008158, Int.ofNat 6489451663545, Int.ofNat 11417340860253, Int.negSucc 2394616459787,
    Int.negSucc 4165057931757, Int.ofNat 1461237923454, Int.negSucc 1456347564825, Int.negSucc 1043267960176, Int.ofNat 3471248725756, Int.ofNat 682057974328, Int.negSucc 2815654360394, Int.negSucc 404985637243,
    Int.ofNat 1533658227995, Int.ofNat 225627196836, Int.negSucc 653569276258, Int.negSucc 130393689211, Int.ofNat 240662229327, Int.ofNat 89096390732, Int.negSucc 82753970532, Int.negSucc 71425280811,
    Int.ofNat 24117590802, Int.ofNat 59091544842, Int.ofNat 2862081471, Int.negSucc 43589181838, Int.negSucc 19251101908, Int.ofNat 20648087771, Int.ofNat 26313095901, Int.ofNat 7283173573,
    Int.negSucc 16771586816, Int.negSucc 23504829016, Int.negSucc 7082971167, Int.ofNat 8452718691, Int.ofNat 11723889481, Int.ofNat 8367948279, Int.ofNat 2545199981, Int.negSucc 1352498004,
    Int.negSucc 2333441736, Int.negSucc 2017781564, Int.negSucc 1243264598, Int.negSucc 627218269, Int.negSucc 276169265, Int.negSucc 103332998, Int.negSucc 35794601, Int.negSucc 10653412,
    Int.negSucc 2994651, Int.negSucc 720623, Int.negSucc 160116, Int.negSucc 27809, Int.negSucc 3241, Int.ofNat 384, Int.ofNat 376, Int.ofNat 160
],
  [
    Int.ofNat 1652456596808007248, Int.negSucc 1452892877759829894, Int.negSucc 3227422955056902121, Int.ofNat 8478571233679958784, Int.negSucc 11737105791901430973, Int.ofNat 11536902097732010550, Int.negSucc 8342013518843109566, Int.ofNat 4085124112996067786,
    Int.negSucc 749100410435662720, Int.negSucc 812866169086867672, Int.ofNat 968543606723485697, Int.negSucc 562336525326609625, Int.ofNat 194358836884889080, Int.negSucc 29471102406764772, Int.negSucc 5647711676847379, Int.ofNat 3279611969016666,
    Int.negSucc 597498608028618, Int.ofNat 397437555865561, Int.ofNat 21725201817477, Int.negSucc 450107550031349, Int.ofNat 170429696936832, Int.ofNat 282928269423314, Int.negSucc 221678602905088, Int.negSucc 101863065699205,
    Int.ofNat 153696941478867, Int.ofNat 16244259302945, Int.negSucc 78741994299646, Int.ofNat 5276069342295, Int.ofNat 30339796983598, Int.negSucc 3557652166516, Int.negSucc 7653050780558, Int.negSucc 918410801618,
    Int.ofNat 2386239048650, Int.ofNat 2311404599564, Int.negSucc 3367642180109, Int.negSucc 1681285238162, Int.ofNat 3752054344912, Int.ofNat 818327629551, Int.negSucc 2665708762758, Int.negSucc 309718418991,
    Int.ofNat 1369290496870, Int.ofNat 93120367908, Int.negSucc 561730006244, Int.negSucc 26033264684, Int.ofNat 205237823493, Int.ofNat 18662044622, Int.negSucc 74573212009, Int.negSucc 25929632554,
    Int.ofNat 23931943570, Int.ofNat 30340087418, Int.ofNat 4196077009, Int.negSucc 27015716615, Int.negSucc 24627806599, Int.ofNat 14406934129, Int.ofNat 34070134146, Int.ofNat 5880798012,
    Int.negSucc 22634521674, Int.negSucc 20363844991, Int.negSucc 5491457457, Int.ofNat 7758942908, Int.ofNat 12566362162, Int.ofNat 7880477015, Int.ofNat 2017522363, Int.negSucc 1342337251,
    Int.negSucc 2440684352, Int.negSucc 1956628755, Int.negSucc 1192931168, Int.negSucc 601994022, Int.negSucc 254890262, Int.negSucc 97708985, Int.negSucc 32198443, Int.negSucc 9882265,
    Int.negSucc 2637894, Int.negSucc 652468, Int.negSucc 137058, Int.negSucc 24093, Int.negSucc 2324, Int.ofNat 440, Int.ofNat 378, Int.ofNat 148
],
  [
    Int.ofNat 7955638203113512741, Int.negSucc 16578588714526475805, Int.ofNat 17880261020899627904, Int.negSucc 18170778512711998303, Int.ofNat 16007883898359240303, Int.negSucc 11297602586594652693, Int.ofNat 5525320447871924286, Int.negSucc 770448200625200927,
    Int.negSucc 1696029324414218144, Int.ofNat 2035370072405114409, Int.negSucc 1313362550781093196, Int.ofNat 532934494484833319, Int.negSucc 110370692305780832, Int.negSucc 11076473148635408, Int.ofNat 13448442281610593, Int.negSucc 2514689502930566,
    Int.ofNat 190219897866040, Int.negSucc 372693778811472, Int.negSucc 269850159914986, Int.ofNat 569562470638140, Int.ofNat 14506351083537, Int.negSucc 445987374167611, Int.ofNat 163786625726491, Int.ofNat 214394777788009,
    Int.negSucc 152496853520264, Int.negSucc 72369792657724, Int.ofNat 82591978210646, Int.ofNat 21369386214479, Int.negSucc 36976277175405, Int.negSucc 6562293571635, Int.ofNat 16203561805641, Int.ofNat 1634703261255,
    Int.negSucc 4640692961609, Int.negSucc 322611238039, Int.negSucc 2020631127409, Int.ofNat 261435289154, Int.ofNat 3938722625023, Int.negSucc 228520385512, Int.negSucc 3037723506545, Int.ofNat 86584948945,
    Int.ofNat 1606909754565, Int.ofNat 19314036273, Int.negSucc 666242722555, Int.negSucc 59185001403, Int.ofNat 237450826076, Int.ofNat 66897729896, Int.negSucc 79667532600, Int.negSucc 65212221443,
    Int.ofNat 24186053571, Int.ofNat 59630155392, Int.ofNat 761436348, Int.negSucc 48512764622, Int.negSucc 17032494198, Int.ofNat 27993344165, Int.ofNat 25818835578, Int.ofNat 972090897,
    Int.negSucc 18679064974, Int.negSucc 21656652134, Int.negSucc 5033417531, Int.ofNat 10076147978, Int.ofNat 11800186103, Int.ofNat 7411258749, Int.ofNat 1840501695, Int.negSucc 1702726098,
    Int.negSucc 2390750569, Int.negSucc 1913368136, Int.negSucc 1143812322, Int.negSucc 556946456, Int.negSucc 239041957, Int.negSucc 87577050, Int.negSucc 29423469, Int.negSucc 8652900,
    Int.negSucc 2339314, Int.negSucc 557613, Int.negSucc 116578, Int.negSucc 19350, Int.negSucc 1571, Int.ofNat 535, Int.ofNat 361, Int.ofNat 138
],
  [
    Int.negSucc 10964892819850649832, Int.ofNat 21459975760183977737, Int.negSucc 19757109147625591214, Int.ofNat 16282046940436486654, Int.negSucc 11011346115469632392, Int.ofNat 4951996444842624240, Int.ofNat 186487522497747196, Int.negSucc 3036576767630814345,
    Int.ofNat 3443596153075040590, Int.negSucc 2383333461986894878, Int.ofNat 1093088089005609411, Int.negSucc 279703282782124670, Int.negSucc 11534524258046770, Int.ofNat 37933962623788724, Int.negSucc 10560653945535413, Int.negSucc 508889097440498,
    Int.negSucc 16047502200987, Int.ofNat 360414491455462, Int.ofNat 606272261405224, Int.negSucc 584293647722405, Int.negSucc 304871142880920, Int.ofNat 565659088711319, Int.negSucc 11859795884692, Int.negSucc 339640532611743,
    Int.ofNat 108339373533626, Int.ofNat 144634332256092, Int.negSucc 82285609404282, Int.negSucc 48678793174914, Int.ofNat 36744358988772, Int.ofNat 17090213131102, Int.negSucc 10174740282952, Int.negSucc 8359105492143,
    Int.ofNat 2837438456929, Int.ofNat 3953584304220, Int.negSucc 3152841960482, Int.negSucc 980438134147, Int.ofNat 3467046049761, Int.negSucc 284774425517, Int.negSucc 2504335586420, Int.ofNat 446209196519,
    Int.ofNat 1324550439272, Int.negSucc 277057919146, Int.negSucc 573487697902, Int.ofNat 121216795399, Int.ofNat 232571053024, Int.negSucc 33340909046, Int.negSucc 101640875335, Int.negSucc 8291719040,
    Int.ofNat 46758804087, Int.ofNat 24844011832, Int.negSucc 13431750992, Int.negSucc 26795134779, Int.negSucc 13361157299, Int.ofNat 17151320591, Int.ofNat 30430073776, Int.ofNat 2404536558,
    Int.negSucc 25430253753, Int.negSucc 19333218558, Int.negSucc 1771687776, Int.ofNat 9356979789, Int.ofNat 12187264071, Int.ofNat 7002524740, Int.ofNat 1098202084, Int.negSucc 1745309042,
    Int.negSucc 2444807710, Int.negSucc 1849971714, Int.negSucc 1066421463, Int.negSucc 521735146, Int.negSucc 214036306, Int.negSucc 79289618, Int.negSucc 25658490, Int.negSucc 7547125,
    Int.negSucc 1993423, Int.negSucc 465306, Int.negSucc 95714, Int.negSucc 14631, Int.negSucc 871, Int.ofNat 605, Int.ofNat 343, Int.ofNat 124
]
]

private def c2_LL_2_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 6564712834349222757, Int.negSucc 12265122342501603724, Int.ofNat 9717757439014546417, Int.negSucc 5772848004619948650, Int.ofNat 1213493138386398906, Int.ofNat 2721273436555224942, Int.negSucc 4881982888458974119, Int.ofNat 4915555563314200489,
    Int.negSucc 3481846161637054902, Int.ofNat 1729089515928494427, Int.negSucc 506220678659541288, Int.negSucc 6246167489895967, Int.ofNat 80609595927151978, Int.negSucc 30259489299415983, Int.negSucc 548179416937771, Int.ofNat 2478194205390108,
    Int.ofNat 712794250273606, Int.negSucc 178129077934045, Int.negSucc 1012529656512448, Int.ofNat 394939900997800, Int.ofNat 695900824273342, Int.negSucc 581551900637302, Int.negSucc 225145190876013, Int.ofNat 425223373357623,
    Int.negSucc 5456949461939, Int.negSucc 214742093804819, Int.ofNat 44681396811934, Int.ofNat 88450117998881, Int.negSucc 29577494483523, Int.negSucc 30984420912998, Int.ofNat 13304932480651, Int.ofNat 9071402986708,
    Int.negSucc 2319550311311, Int.negSucc 3020001069008, Int.negSucc 3310488607946, Int.ofNat 1925041694971, Int.ofNat 4310273456165, Int.negSucc 1359290864156, Int.negSucc 3003744165813, Int.ofNat 711535654234,
    Int.ofNat 1498587524947, Int.negSucc 258070298208, Int.negSucc 587968304040, Int.ofNat 48610002478, Int.ofNat 196343778840, Int.ofNat 24249856448, Int.negSucc 62603265724, Int.negSucc 46542361207,
    Int.ofNat 19886229120, Int.ofNat 52908934514, Int.negSucc 687291110, Int.negSucc 50466775933, Int.negSucc 14181793749, Int.ofNat 35901533127, Int.ofNat 24772219307, Int.negSucc 7722049885,
    Int.negSucc 21009149967, Int.negSucc 18169791461, Int.negSucc 2060332257, Int.ofNat 11797426909, Int.ofNat 11643282753, Int.ofNat 6018540237, Int.ofNat 896070449, Int.negSucc 2085473985,
    Int.negSucc 2416166453, Int.negSucc 1754459311, Int.negSucc 1006564436, Int.negSucc 467907824, Int.negSucc 193331042, Int.negSucc 68965764, Int.negSucc 22126841, Int.negSucc 6414219,
    Int.negSucc 1634744, Int.negSucc 384564, Int.negSucc 72831, Int.negSucc 11027, Int.negSucc 110, Int.ofNat 623, Int.ofNat 322, Int.ofNat 109
],
  [
    Int.negSucc 27058744189725226, Int.negSucc 522445726541735505, Int.ofNat 2086842495484464853, Int.negSucc 4137150405228087889, Int.ofNat 5899742143756555967, Int.negSucc 6601336061068069336, Int.ofNat 5896640836493670337, Int.negSucc 4130597342304353860,
    Int.ofNat 2134571166221897628, Int.negSucc 668432798579048734, Int.negSucc 13677790669631726, Int.ofNat 137089814801541190, Int.negSucc 61706181145162895, Int.ofNat 1380305219050868, Int.ofNat 8006113554147200, Int.negSucc 527346028100576,
    Int.negSucc 1706814855642404, Int.negSucc 527914714094741, Int.ofNat 1320583534409320, Int.ofNat 111855969357685, Int.negSucc 1080701105876404, Int.ofNat 390207136401636, Int.ofNat 542034736082174, Int.negSucc 433147859084115,
    Int.negSucc 157618864493656, Int.ofNat 259306442156683, Int.ofNat 15965400980863, Int.negSucc 114061384637123, Int.ofNat 5049261569361, Int.ofNat 45113280025817, Int.negSucc 349227512698, Int.negSucc 17813459175285,
    Int.negSucc 575782247221, Int.ofNat 5291576342032, Int.negSucc 1424712413898, Int.ofNat 450417935421, Int.ofNat 2390356030275, Int.negSucc 1901421471601, Int.negSucc 1932437548265, Int.ofNat 1449317500744,
    Int.ofNat 1106221262242, Int.negSucc 735459713540, Int.negSucc 529148521334, Int.ofNat 290053448529, Int.ofNat 247619292512, Int.negSucc 87044034958, Int.negSucc 129288507839, Int.ofNat 7778921366,
    Int.ofNat 73847712845, Int.ofNat 20416150821, Int.negSucc 36787349008, Int.negSucc 27214201146, Int.ofNat 3807248285, Int.ofNat 20815461893, Int.ofNat 22567561320, Int.negSucc 2486673361,
    Int.negSucc 27108315275, Int.negSucc 17337785279, Int.ofNat 2873264112, Int.ofNat 11145637234, Int.ofNat 11241888915, Int.ofNat 5718861569, Int.ofNat 19679609, Int.negSucc 2173167360,
    Int.negSucc 2382655012, Int.negSucc 1686469221, Int.negSucc 907481731, Int.negSucc 425200472, Int.negSucc 167906754, Int.negSucc 59189242, Int.negSucc 18763420, Int.negSucc 5188352,
    Int.negSucc 1354135, Int.negSucc 289814, Int.negSucc 57489, Int.negSucc 6641, Int.ofNat 250, Int.ofNat 663, Int.ofNat 286, Int.ofNat 96
],
  [
    Int.negSucc 3564323621634102876, Int.ofNat 7245221375075968913, Int.negSucc 7476757414941478808, Int.ofNat 7512731467152585412, Int.negSucc 6993346738383189285, Int.ofNat 5734736890356625021, Int.negSucc 3914242523296566661, Int.ofNat 2035327621564269638,
    Int.negSucc 633273286589773338, Int.negSucc 58379057265207077, Int.ofNat 191332836003416498, Int.negSucc 93263990768876266, Int.ofNat 3682223773306160, Int.ofNat 16218669611819774, Int.negSucc 4108713197896943, Int.negSucc 3390180092444240,
    Int.ofNat 1241064738514352, Int.ofNat 1780595218969973, Int.negSucc 1148552613569478, Int.negSucc 935621981206327, Int.ofNat 1269134240218516, Int.ofNat 59616066602870, Int.negSucc 832954406338019, Int.ofNat 281395120879570,
    Int.ofNat 362367319493297, Int.negSucc 245941760558918, Int.negSucc 115543951469832, Int.ofNat 130537389713563, Int.ofNat 29107062730396, Int.negSucc 50518105120519, Int.negSucc 8149801113371, Int.ofNat 14924565479885,
    Int.ofNat 5668999354812, Int.negSucc 4825443705100, Int.negSucc 5444391234480, Int.ofNat 3108357593703, Int.ofNat 4095054531648, Int.negSucc 2294699470484, Int.negSucc 2312400747333, Int.ofNat 1295681451044,
    Int.ofNat 1001041356728, Int.negSucc 554780421831, Int.negSucc 337024296667, Int.ofNat 188095738155, Int.ofNat 91716088055, Int.negSucc 46084957982, Int.negSucc 25114675835, Int.negSucc 7106859682,
    Int.ofNat 9933390457, Int.ofNat 31819137154, Int.negSucc 1330362950, Int.negSucc 43940171243, Int.negSucc 10487222531, Int.ofNat 40921943179, Int.ofNat 22664612622, Int.negSucc 17689537253,
    Int.negSucc 23289040414, Int.negSucc 12578250742, Int.ofNat 1822384021, Int.ofNat 13053033077, Int.ofNat 11009991852, Int.ofNat 4229210307, Int.negSucc 213284315, Int.negSucc 2406964945,
    Int.negSucc 2366067837, Int.negSucc 1539208775, Int.negSucc 837950412, Int.negSucc 369093490, Int.negSucc 144567848, Int.negSucc 50082622, Int.negSucc 15052343, Int.negSucc 4300633,
    Int.negSucc 1007463, Int.negSucc 232661, Int.negSucc 37454, Int.negSucc 4533, Int.ofNat 800, Int.ofNat 609, Int.ofNat 260, Int.ofNat 79
],
  [
    Int.ofNat 3435021797024724157, Int.negSucc 6734321461613989297, Int.ofNat 6293844141116471290, Int.negSucc 5482491667561317397, Int.ofNat 4288725622657290188, Int.negSucc 2845732333299516653, Int.ofNat 1440968436896898644, Int.negSucc 394068794611488024,
    Int.negSucc 130683848490609293, Int.ofNat 217333073880525366, Int.negSucc 105186641482153680, Int.ofNat 1527287322752118, Int.ofNat 25107289969327413, Int.negSucc 8790311314396686, Int.negSucc 4930392430901893, Int.ofNat 4083970271214267,
    Int.ofNat 1319538339717039, Int.negSucc 2608203937616899, Int.ofNat 81038506226355, Int.ofNat 1831064076266137, Int.negSucc 995213128708937, Int.negSucc 733869801145834, Int.ofNat 961331662142256, Int.ofNat 38998227286886,
    Int.negSucc 536321103694601, Int.ofNat 135772114638852, Int.ofNat 220587981518278, Int.negSucc 100451173355120, Int.negSucc 79285764425679, Int.ofNat 49025811994099, Int.ofNat 28320688181177, Int.negSucc 18821642078983,
    Int.negSucc 9577138691353, Int.ofNat 3186754195832, Int.ofNat 2136912184222, Int.ofNat 3137229207569, Int.ofNat 432009872507, Int.negSucc 3805590073304, Int.negSucc 879041442651, Int.ofNat 2423046925184,
    Int.ofNat 657934972562, Int.negSucc 1116839357137, Int.negSucc 390193884507, Int.ofNat 404760427800, Int.ofNat 225138630447, Int.negSucc 112273682874, Int.negSucc 140965299208, Int.ofNat 11122536749,
    Int.ofNat 94827297358, Int.ofNat 20914483235, Int.negSucc 60432181329, Int.negSucc 29348034798, Int.ofNat 25453457124, Int.ofNat 25507366765, Int.ofNat 9283624174, Int.negSucc 8935498651,
    Int.negSucc 25946009539, Int.negSucc 13875320666, Int.ofNat 7780401318, Int.ofNat 12737703687, Int.ofNat 9533908886, Int.ofNat 4012556872, Int.negSucc 1066677872, Int.negSucc 2532617602,
    Int.negSucc 2222770769, Int.negSucc 1461555482, Int.negSucc 728195481, Int.negSucc 321868418, Int.negSucc 122005105, Int.negSucc 40133003, Int.negSucc 12472075, Int.negSucc 3164362,
    Int.negSucc 815638, Int.negSucc 153453, Int.negSucc 28340, Int.negSucc 1366, Int.ofNat 851, Int.ofNat 604, Int.ofNat 215, Int.ofNat 67
],
  [
    Int.negSucc 1780438826097030606, Int.ofNat 3409712129893040921, Int.negSucc 2968984881912679596, Int.ofNat 2287830685323959084, Int.negSucc 1472540012289432155, Int.ofNat 686903503919053352, Int.negSucc 104356949512270787, Int.negSucc 177072968169875532,
    Int.ofNat 193664517177592365, Int.negSucc 85542531120317191, Int.negSucc 7521697206691714, Int.ofNat 30905051923256448, Int.negSucc 11336850692810923, Int.negSucc 6731530896546486, Int.ofNat 7257202193506101, Int.ofNat 208314986582838,
    Int.negSucc 3895858000797970, Int.ofNat 1721557726571973, Int.ofNat 1692395823780693, Int.negSucc 2189347874174334, Int.ofNat 92543058118006, Int.ofNat 1400823464683937, Int.negSucc 739959158321603, Int.negSucc 504400428863625,
    Int.ofNat 591705171830791, Int.ofNat 68860870314368, Int.negSucc 298872959063991, Int.ofNat 31866962745432, Int.ofNat 119307244821291, Int.negSucc 21466304099547, Int.negSucc 44325897256359, Int.ofNat 5274531665623,
    Int.ofNat 17368814318723, Int.negSucc 1491891401223, Int.negSucc 6923371367009, Int.ofNat 2290008725972, Int.ofNat 2388363329744, Int.negSucc 2374306903721, Int.negSucc 548505477273, Int.ofNat 1559508332224,
    Int.negSucc 28992159685, Int.negSucc 773891928610, Int.ofNat 117951610769, Int.ofNat 334845820324, Int.negSucc 74713149728, Int.negSucc 141849177419, Int.ofNat 26378583362, Int.ofNat 56463221857,
    Int.negSucc 1299583026, Int.negSucc 8770777401, Int.negSucc 3385210467, Int.negSucc 23213868469, Int.negSucc 4786818896, Int.ofNat 38198500968, Int.ofNat 18525999602, Int.negSucc 26446866180,
    Int.negSucc 24688422679, Int.negSucc 4975456580, Int.ofNat 6398657963, Int.ofNat 13219111731, Int.ofNat 9649369102, Int.ofNat 2194260470, Int.negSucc 1357050559, Int.negSucc 2575263378,
    Int.negSucc 2203099721, Int.negSucc 1276615433, Int.negSucc 650459657, Int.negSucc 270713192, Int.negSucc 98529456, Int.negSucc 33196312, Int.negSucc 9119951, Int.negSucc 2574185,
    Int.negSucc 535645, Int.negSucc 120013, Int.negSucc 14194, Int.negSucc 546, Int.ofNat 1118, Int.ofNat 506, Int.ofNat 188, Int.ofNat 51
],
  [
    Int.ofNat 521662951105869738, Int.negSucc 966200732102870544, Int.ofNat 752991188651999645, Int.negSucc 456724845562555827, Int.ofNat 156803892652091287, Int.ofNat 63862644837891483, Int.negSucc 154760261933362099, Int.ofNat 126582682707391660,
    Int.negSucc 44632356437425955, Int.negSucc 17775531921157509, Int.ofNat 29243963126827016, Int.negSucc 8701544533447757, Int.negSucc 9244599150299354, Int.ofNat 9648032541648671, Int.negSucc 656249798248454, Int.negSucc 5013889795797053,
    Int.ofNat 3503361924751054, Int.ofNat 995674812699677, Int.negSucc 3118192857283351, Int.ofNat 1423705637498994, Int.ofNat 1232522484943463, Int.negSucc 1658747718522281, Int.ofNat 93825944498971, Int.ofNat 926320239361063,
    Int.negSucc 414819965914029, Int.negSucc 339367510214570, Int.ofNat 294564924561055, Int.ofNat 88500927356310, Int.negSucc 140863182784164, Int.negSucc 16273103542075, Int.ofNat 53468661798045, Int.ofNat 4475262114334,
    Int.negSucc 17148189190292, Int.negSucc 6166734628006, Int.ofNat 5047346780603, Int.ofNat 6927107445034, Int.negSucc 1474196036553, Int.negSucc 5112193657441, Int.ofNat 341957183397, Int.ofNat 2726487666589,
    Int.ofNat 44641833625, Int.negSucc 1106777107791, Int.negSucc 139703397051, Int.ofNat 342863444771, Int.ofNat 133218411925, Int.negSucc 68661613801, Int.negSucc 109588484779, Int.negSucc 9934570267,
    Int.ofNat 90432718229, Int.ofNat 29265460166, Int.negSucc 72185041096, Int.negSucc 33591289042, Int.ofNat 45655261535, Int.ofNat 30898135600, Int.negSucc 8518844788, Int.negSucc 16797875666,
    Int.negSucc 20444303976, Int.negSucc 8471164707, Int.ofNat 11870672748, Int.ofNat 13585088092, Int.ofNat 7051622727, Int.ofNat 1964075181, Int.negSucc 1978646382, Int.negSucc 2722407552,
    Int.negSucc 1954597566, Int.negSucc 1183686152, Int.negSucc 544874118, Int.negSucc 222681606, Int.negSucc 81204179, Int.negSucc 24299693, Int.negSucc 7436266, Int.negSucc 1677284,
    Int.negSucc 426159, Int.negSucc 65392, Int.negSucc 10061, Int.ofNat 1194, Int.ofNat 972, Int.ofNat 467, Int.ofNat 143, Int.ofNat 41
],
  [
    Int.negSucc 54658519409264933, Int.ofNat 87725883640762302, Int.negSucc 32148668795955032, Int.negSucc 33178996055800869, Int.ofNat 78888185253841571, Int.negSucc 85068368947869258, Int.ofNat 53761638850454080, Int.negSucc 9149186841383689,
    Int.negSucc 19159499532409302, Int.ofNat 18590531978300875, Int.negSucc 1156378124947754, Int.negSucc 11666712604823719, Int.ofNat 9922677429608987, Int.negSucc 187453777345700, Int.negSucc 6226126725562877, Int.ofNat 5009568519237382,
    Int.ofNat 219041830345183, Int.negSucc 3719437193045566, Int.ofNat 2834542183900458, Int.ofNat 497570268218379, Int.negSucc 2318315668377237, Int.ofNat 1130497765533785, Int.ofNat 819977858473664, Int.negSucc 1064450054594570,
    Int.negSucc 5369057745652, Int.ofNat 549401656240134, Int.negSucc 158110473540076, Int.negSucc 212492962413959, Int.ofNat 107545292898626, Int.ofNat 75580241136517, Int.negSucc 49986327119673, Int.negSucc 28022181769978,
    Int.ofNat 17958033313658, Int.ofNat 9180490181689, Int.negSucc 3218668009809, Int.negSucc 1181941447945, Int.negSucc 1812588743451, Int.negSucc 1253633368175, Int.ofNat 2257167110672, Int.ofNat 1295868400989,
    Int.negSucc 1399026763509, Int.negSucc 807477391479, Int.ofNat 641058336984, Int.ofNat 436314732660, Int.negSucc 232906472007, Int.negSucc 236289857378, Int.ofNat 60297747228, Int.ofNat 130623244020,
    Int.negSucc 421119850, Int.negSucc 64052173361, Int.negSucc 12409720514, Int.ofNat 13075396444, Int.ofNat 5364992246, Int.ofNat 23336100340, Int.ofNat 10794335300, Int.negSucc 30262945052,
    Int.negSucc 23890852187, Int.ofNat 3556660464, Int.ofNat 11083003613, Int.ofNat 11834288720, Int.ofNat 7398862852, Int.ofNat 185457180, Int.negSucc 2349525929, Int.negSucc 2527852116,
    Int.negSucc 1911472503, Int.negSucc 988097548, Int.negSucc 462281198, Int.negSucc 182398342, Int.negSucc 60065199, Int.negSucc 19808530, Int.negSucc 4819229, Int.negSucc 1349025,
    Int.negSucc 236757, Int.negSucc 49700, Int.negSucc 2118, Int.ofNat 1199, Int.ofNat 1016, Int.ofNat 359, Int.ofNat 119, Int.ofNat 28
],
  [
    Int.negSucc 13490099262113322, Int.ofNat 29294501771152618, Int.negSucc 33776302947060409, Int.ofNat 34719922066553713, Int.negSucc 27446982035096962, Int.ofNat 12700907489563494, Int.ofNat 2359180709127309, Int.negSucc 8809985734202611,
    Int.ofNat 3666311116660516, Int.ofNat 6598366744997630, Int.negSucc 11618437964352133, Int.ofNat 6990500539435563, Int.ofNat 2194523336724686, Int.negSucc 7601573047011128, Int.ofNat 5827955292206063, Int.negSucc 42285394143928,
    Int.negSucc 4287807305284815, Int.ofNat 4070425492253468, Int.negSucc 460812449816950, Int.negSucc 2583437961601281, Int.ofNat 2268604820812496, Int.ofNat 202532476695948, Int.negSucc 1552629336265622, Int.ofNat 682719662124800,
    Int.ofNat 558067708146288, Int.negSucc 571048398188948, Int.negSucc 88274408230584, Int.ofNat 286923786161550, Int.negSucc 19679456487338, Int.negSucc 114388344132898, Int.ofNat 15627226470675, Int.ofNat 43312723764129,
    Int.negSucc 4289404486260, Int.negSucc 18393785550353, Int.ofNat 1392338436108, Int.ofNat 8765705481509, Int.negSucc 1316215964277, Int.negSucc 3993943505114, Int.ofNat 1018039922447, Int.ofNat 1492417538592,
    Int.negSucc 524057667039, Int.negSucc 380773748842, Int.ofNat 195584364659, Int.ofNat 12687313199, Int.negSucc 50119392011, Int.ofNat 58765300115, Int.negSucc 8541973788, Int.negSucc 52403710942,
    Int.ofNat 38518194728, Int.ofNat 41052118945, Int.negSucc 55107879918, Int.negSucc 36925567231, Int.ofNat 53345443740, Int.ofNat 35031307358, Int.negSucc 26274917821, Int.negSucc 25043311751,
    Int.negSucc 10398756356, Int.negSucc 996482494, Int.ofNat 13890455674, Int.ofNat 13053119379, Int.ofNat 4065718511, Int.negSucc 200712693, Int.negSucc 2549677983, Int.negSucc 2660939652,
    Int.negSucc 1596834544, Int.negSucc 877518637, Int.negSucc 375211022, Int.negSucc 137902735, Int.negSucc 48794464, Int.negSucc 12848278, Int.negSucc 3903251, Int.negSucc 749509,
    Int.negSucc 185706, Int.negSucc 19091, Int.negSucc 1023, Int.ofNat 1841, Int.ofNat 794, Int.ofNat 309, Int.ofNat 82, Int.ofNat 22
]
]

private def c2_LL_2_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 6809825153222219, Int.negSucc 13318210705128245, Int.ofNat 12140467138653166, Int.negSucc 9707684605320080, Int.ofNat 6422539733846677, Int.negSucc 3855931466831070, Int.ofNat 3771375508640455, Int.negSucc 6193763036459797,
    Int.ofNat 8435580953892129, Int.negSucc 6951745243321185, Int.ofNat 999019079270114, Int.ofNat 5826251688335393, Int.negSucc 8536679442909456, Int.ofNat 5385263909042389, Int.ofNat 754660491229409, Int.negSucc 5166369904619028,
    Int.ofNat 5030604805548554, Int.negSucc 1192221855910862, Int.negSucc 2691767016079536, Int.ofNat 3277530933132397, Int.negSucc 714218780353472, Int.negSucc 1699445794645787, Int.ofNat 1518645562201577, Int.ofNat 180961079152103,
    Int.negSucc 939932428646338, Int.ofNat 287998053520214, Int.ofNat 371764432601747, Int.negSucc 242358628937902, Int.negSucc 109211377632305, Int.ofNat 122557408178729, Int.ofNat 27067961159962, Int.negSucc 48646398570665,
    Int.negSucc 10640420567248, Int.ofNat 15819988666242, Int.ofNat 9255171079524, Int.negSucc 3736477768521, Int.negSucc 7667412669865, Int.ofNat 67438649530, Int.ofNat 4763329100529, Int.ofNat 678551816263,
    Int.negSucc 2263191160370, Int.negSucc 605788584243, Int.ofNat 840643780190, Int.ofNat 410844291590, Int.negSucc 231537119885, Int.negSucc 264230248148, Int.ofNat 24276587134, Int.ofNat 172318287339,
    Int.ofNat 29920754737, Int.negSucc 109591260772, Int.negSucc 34386573120, Int.ofNat 54965055896, Int.ofNat 22380562811, Int.negSucc 3501681328, Int.negSucc 2152952701, Int.negSucc 25597306311,
    Int.negSucc 19214897311, Int.ofNat 10876496109, Int.ofNat 14794303399, Int.ofNat 8890162101, Int.ofNat 4326498348, Int.negSucc 1462466389, Int.negSucc 2982311298, Int.negSucc 2256936055,
    Int.negSucc 1510617624, Int.negSucc 703719473, Int.negSucc 293945140, Int.negSucc 111185079, Int.negSucc 31966989, Int.negSucc 10441727, Int.negSucc 2158617, Int.negSucc 599998,
    Int.negSucc 80295, Int.negSucc 13737, Int.ofNat 2309, Int.ofNat 1483, Int.ofNat 728, Int.ofNat 216, Int.ofNat 65, Int.ofNat 13
],
  [
    Int.negSucc 5132532200815092, Int.ofNat 10047020344918802, Int.negSucc 9398024965491541, Int.ofNat 8383852911332236, Int.negSucc 7177936695989546, Int.ofNat 5931767326652117, Int.negSucc 4466496251794705, Int.ofNat 2176207357265402,
    Int.ofNat 1425135279379060, Int.negSucc 5682471478130458, Int.ofNat 8497746927459288, Int.negSucc 7659319813903296, Int.ofNat 3005061671056900, Int.ofNat 2888849747916165, Int.negSucc 6406242474022174, Int.ofNat 5538344828282690,
    Int.negSucc 1278215953138038, Int.negSucc 3027518844359321, Int.ofNat 4111702809039095, Int.negSucc 1582863795138702, Int.negSucc 1615742979014664, Int.ofNat 2292543447558482, Int.negSucc 492681701331351, Int.negSucc 1095129176954386,
    Int.ofNat 837084234041365, Int.ofNat 220357485008620, Int.negSucc 502935969021676, Int.ofNat 49520584182771, Int.ofNat 217977314288610, Int.negSucc 64433017351636, Int.negSucc 84848720615005, Int.ofNat 34263543056438,
    Int.ofNat 31560219789167, Int.negSucc 12373603461927, Int.negSucc 9676414033959, Int.ofNat 2017279363656, Int.ofNat 1372816109195, Int.ofNat 1279638328824, Int.ofNat 806561575916, Int.negSucc 1506681535352,
    Int.negSucc 861354890996, Int.ofNat 950224820344, Int.ofNat 538646868066, Int.negSucc 465724289792, Int.negSucc 297651820467, Int.ofNat 196281621427, Int.ofNat 154978293880, Int.negSucc 78039324293,
    Int.negSucc 64408694431, Int.ofNat 37530193731, Int.ofNat 984368225, Int.negSucc 30121347426, Int.ofNat 36588752241, Int.ofNat 32968054582, Int.negSucc 35858561156, Int.negSucc 30941437726,
    Int.ofNat 2009400386, Int.ofNat 7792548186, Int.ofNat 12988237752, Int.ofNat 10649805216, Int.ofNat 1112277458, Int.negSucc 2107958220, Int.negSucc 2690266190, Int.negSucc 2322989037,
    Int.negSucc 1194992921, Int.negSucc 580571150, Int.negSucc 234036362, Int.negSucc 74437485, Int.negSucc 25960329, Int.negSucc 5762628, Int.negSucc 1753976, Int.negSucc 267871,
    Int.negSucc 61720, Int.negSucc 398, Int.ofNat 2004, Int.ofNat 1538, Int.ofNat 516, Int.ofNat 176, Int.ofNat 40, Int.ofNat 10
],
  [
    Int.ofNat 459142650880198, Int.negSucc 651766945267978, Int.negSucc 127371996633566, Int.ofNat 1359277142880919, Int.negSucc 2936816466987488, Int.ofNat 4720901619563072, Int.negSucc 6514206362669488, Int.ofNat 7964679477772599,
    Int.negSucc 8426487226332205, Int.ofNat 7080046484930668, Int.negSucc 3508497419447546, Int.negSucc 1515183635410885, Int.ofNat 5923801841371267, Int.negSucc 7415418547372623, Int.ofNat 5090029989005947, Int.negSucc 317423987665541,
    Int.negSucc 3889819382656581, Int.ofNat 4798837798041165, Int.negSucc 2094833234845581, Int.negSucc 1587822214860535, Int.ofNat 2925262992067516, Int.negSucc 1231929711383302, Int.negSucc 1030938624290115, Int.ofNat 1396075873622167,
    Int.negSucc 165435849089090, Int.negSucc 681204259133894, Int.ofNat 362179283710646, Int.ofNat 208444645117705, Int.negSucc 224633300939320, Int.negSucc 44869592615671, Int.ofNat 101159941115790, Int.ofNat 9749078955314,
    Int.negSucc 42504820741956, Int.negSucc 3649452031719, Int.ofNat 19314773383093, Int.ofNat 1441873673216, Int.negSucc 9140300086566, Int.negSucc 442128455843, Int.ofNat 3896200603529, Int.ofNat 205335497440,
    Int.negSucc 1301913726541, Int.negSucc 186602866318, Int.ofNat 253829113807, Int.ofNat 165160780751, Int.ofNat 56676860977, Int.negSucc 135423288048, Int.negSucc 104233875983, Int.ofNat 115734682060,
    Int.ofNat 88089479372, Int.negSucc 101733310865, Int.negSucc 65466481079, Int.ofNat 77423305725, Int.ofNat 44110488499, Int.negSucc 32986624285, Int.negSucc 20010147074, Int.negSucc 11959286906,
    Int.negSucc 9403075791, Int.ofNat 14504256363, Int.ofNat 16069549190, Int.ofNat 5008995569, Int.ofNat 864453247, Int.negSucc 2474531195, Int.negSucc 3096361796, Int.negSucc 1817262480,
    Int.negSucc 1058369080, Int.negSucc 453785340, Int.negSucc 162416438, Int.negSucc 60097481, Int.negSucc 14399688, Int.negSucc 4732595, Int.negSucc 786014, Int.negSucc 213531,
    Int.negSucc 15276, Int.ofNat 256, Int.ofNat 2838, Int.ofNat 1112, Int.ofNat 434, Int.ofNat 109, Int.ofNat 30, Int.ofNat 5
],
  [
    Int.ofNat 4292029450249892, Int.negSucc 8614281106208492, Int.ofNat 8669393538517185, Int.negSucc 8635786378432963, Int.ofNat 8340793430364367, Int.negSucc 7562537941910131, Int.ofNat 6076222252147506, Int.negSucc 3706125429940049,
    Int.ofNat 468842430812084, Int.ofNat 3241691538072373, Int.negSucc 6488631139708544, Int.ofNat 7984908405581097, Int.negSucc 6733232141403959, Int.ofNat 2887799010776849, Int.ofNat 1919375022508359, Int.negSucc 5215182003833587,
    Int.ofNat 5151905432951798, Int.negSucc 1939552792238222, Int.negSucc 1942567608728326, Int.ofNat 3479473337195740, Int.negSucc 1816801078974533, Int.negSucc 898727410364097, Int.ofNat 1862781763473888, Int.negSucc 670208854259974,
    Int.negSucc 704934675972425, Int.ofNat 732934368630182, Int.ofNat 51646824775840, Int.negSucc 387017007479679, Int.ofNat 96391089685457, Int.ofNat 149368295187222, Int.negSucc 71710709691569, Int.negSucc 52102496689877,
    Int.ofNat 32150668931141, Int.ofNat 22695417454396, Int.negSucc 10118683584495, Int.negSucc 13557035324740, Int.ofNat 1523528608967, Int.ofNat 8238757882289, Int.ofNat 824234738325, Int.negSucc 4250153312476,
    Int.negSucc 1026040505332, Int.ofNat 1798335251484, Int.ofNat 745183523309, Int.negSucc 618335472448, Int.negSucc 474934045140, Int.ofNat 160469724156, Int.ofNat 291811937445, Int.negSucc 18392911806,
    Int.negSucc 170135326924, Int.negSucc 8517026503, Int.ofNat 78495297318, Int.negSucc 586801838, Int.negSucc 6071139563, Int.ofNat 17595467535, Int.negSucc 29539005055, Int.negSucc 29899061874,
    Int.ofNat 12243134166, Int.ofNat 15737441835, Int.ofNat 9390684330, Int.ofNat 6413816025, Int.negSucc 1197531165, Int.negSucc 3326978402, Int.negSucc 2430286458, Int.negSucc 1768277946,
    Int.negSucc 806854718, Int.negSucc 332068281, Int.negSucc 129531611, Int.negSucc 33860385, Int.negSucc 11899241, Int.negSucc 2109999, Int.negSucc 644032, Int.negSucc 66732,
    Int.negSucc 10884, Int.ofNat 4288, Int.ofNat 2114, Int.ofNat 981, Int.ofNat 274, Int.ofNat 84, Int.ofNat 15, Int.ofNat 3
],
  [
    Int.negSucc 1072219419265243, Int.ofNat 1940053193509928, Int.negSucc 1315968473621378, Int.ofNat 268063712955114, Int.ofNat 1197599615171910, Int.negSucc 3006203470060925, Int.ofNat 4988487438215569, Int.negSucc 6818183607732609,
    Int.ofNat 8019502932476721, Int.negSucc 8015632608313649, Int.ofNat 6352423178157091, Int.negSucc 3026951182166958, Int.negSucc 1191752796120748, Int.ofNat 4807018481154070, Int.negSucc 6192281277323752, Int.ofNat 4568980770491124,
    Int.negSucc 789376106938836, Int.negSucc 2840580978833786, Int.ofNat 3948731758996860, Int.negSucc 2026108481268740, Int.negSucc 949371027576804, Int.ofNat 2261066354676834, Int.negSucc 1147926358769198, Int.negSucc 621921910398716,
    Int.ofNat 1074462319297622, Int.negSucc 229737651853022, Int.negSucc 472211054314564, Int.ofNat 308651546378042, Int.ofNat 126287352659211, Int.negSucc 183620935244311, Int.negSucc 15341350502154, Int.ofNat 84338558084614,
    Int.negSucc 3464543130622, Int.negSucc 32489804771888, Int.ofNat 977733563075, Int.ofNat 9847845358328, Int.ofNat 1928093745510, Int.negSucc 1789501135827, Int.negSucc 2404928787550, Int.negSucc 265896532726,
    Int.ofNat 1720442365178, Int.ofNat 474362528365, Int.negSucc 961122600446, Int.negSucc 327668493967, Int.ofNat 471826693890, Int.ofNat 180376100853, Int.negSucc 226014633188, Int.negSucc 70921267582,
    Int.ofNat 120911149913, Int.negSucc 7478720075, Int.negSucc 78892070666, Int.ofNat 51251108082, Int.ofNat 57668006789, Int.negSucc 47036831854, Int.negSucc 37300552299, Int.ofNat 5470391719,
    Int.ofNat 4695517389, Int.ofNat 13155601801, Int.ofNat 13668965549, Int.ofNat 1274629828, Int.negSucc 2193002187, Int.negSucc 2763526778, Int.negSucc 2673316088, Int.negSucc 1306663873,
    Int.negSucc 635518147, Int.negSucc 259555023, Int.negSucc 75150712, Int.negSucc 28003952, Int.negSucc 5281205, Int.negSucc 1768752, Int.negSucc 214680, Int.negSucc 51776,
    Int.ofNat 4094, Int.ofNat 3348, Int.ofNat 2031, Int.ofNat 633, Int.ofNat 216, Int.ofNat 45, Int.ofNat 11, Int.ofNat 1
],
  [
    Int.negSucc 3831939646766128, Int.ofNat 7727799902418055, Int.negSucc 7891446980340792, Int.ofNat 8078803024128965, Int.negSucc 8153907398276491, Int.ofNat 7933839762916532, Int.negSucc 7199164494678199, Int.ofNat 5750807454914674,
    Int.negSucc 3487863176494123, Int.ofNat 532570730196297, Int.ofNat 2664469619110572, Int.negSucc 5306098001331203, Int.ofNat 6446105314693484, Int.negSucc 5431881798891488, Int.ofNat 2426511275487363, Int.ofNat 1341516969080756,
    Int.negSucc 3988504775710106, Int.ofNat 4041027774895987, Int.negSucc 1616888559310918, Int.negSucc 1376785711263354, Int.ofNat 2618985845608786, Int.negSucc 1436350656946552, Int.negSucc 585204118261226, Int.ofNat 1367409204950891,
    Int.negSucc 549314200964037, Int.negSucc 472999191946175, Int.ofNat 545539024065467, Int.ofNat 8104362179331, Int.negSucc 278914801986831, Int.ofNat 81221873844305, Int.ofNat 111479752130362, Int.negSucc 58339789689791,
    Int.negSucc 41484395098619, Int.ofNat 31306663082024, Int.ofNat 15175606315230, Int.negSucc 15405367486609, Int.negSucc 5435420741185, Int.ofNat 6786650484818, Int.ofNat 2051556107283, Int.negSucc 2411540774066,
    Int.negSucc 937940736196, Int.ofNat 541495911371, Int.ofNat 523403701854, Int.ofNat 63559359222, Int.negSucc 329005922822, Int.negSucc 174290557680, Int.ofNat 228880255857, Int.ofNat 146356456697,
    Int.negSucc 171497425943, Int.negSucc 97067870269, Int.ofNat 119442295610, Int.ofNat 51969038210, Int.negSucc 53028001890, Int.negSucc 13953595081, Int.negSucc 7660633799, Int.negSucc 17619722873,
    Int.ofNat 15695370958, Int.ofNat 19491329982, Int.ofNat 4595997695, Int.ofNat 1272093607, Int.negSucc 2475668871, Int.negSucc 3567100641, Int.negSucc 1907352663, Int.negSucc 1135772933,
    Int.negSucc 482189091, Int.negSucc 157690412, Int.negSucc 61792570, Int.negSucc 12451790, Int.negSucc 4511162, Int.negSucc 595715, Int.negSucc 174862, Int.negSucc 3262,
    Int.ofNat 3578, Int.ofNat 3808, Int.ofNat 1347, Int.ofNat 510, Int.ofNat 117, Int.ofNat 33, Int.ofNat 4, Int.ofNat 0
],
  [
    Int.ofNat 1907338112618723, Int.negSucc 3667579991631365, Int.ofNat 3222006318785872, Int.negSucc 2451970858777771, Int.ofNat 1342233387818202, Int.ofNat 103661328510799, Int.negSucc 1811848046925868, Int.ofNat 3616015420414319,
    Int.negSucc 5217883829572578, Int.ofNat 6213133329699131, Int.negSucc 6167254080343813, Int.ofNat 4796477205794898, Int.negSucc 2197908580820418, Int.negSucc 984155324976957, Int.ofNat 3621443640611058, Int.negSucc 4552728528358616,
    Int.ofNat 3264006882395677, Int.negSucc 456478827523268, Int.negSucc 2138998359407749, Int.ofNat 2836744459997400, Int.negSucc 1377863298263347, Int.negSucc 737726136730985, Int.ofNat 1613965883207202, Int.negSucc 789324184226636,
    Int.negSucc 457719981517735, Int.ofNat 764194982804038, Int.negSucc 165577370636831, Int.negSucc 337081469230925, Int.ofNat 225000676681667, Int.ofNat 87895652667996, Int.negSucc 131169353140771, Int.negSucc 10700016624454,
    Int.ofNat 62435616733714, Int.negSucc 770041663609, Int.negSucc 30882712808293, Int.negSucc 743415387656, Int.ofNat 16306898984065, Int.ofNat 1889256600512, Int.negSucc 8195716478521, Int.negSucc 1781095703308,
    Int.ofNat 3608135827052, Int.ofNat 1272661460922, Int.negSucc 1352514054506, Int.negSucc 812516236115, Int.ofNat 426356506339, Int.ofNat 493236620833, Int.negSucc 113526770816, Int.negSucc 282834872696,
    Int.ofNat 35816440794, Int.ofNat 134223402938, Int.negSucc 31945494527, Int.negSucc 24828360856, Int.ofNat 40821623132, Int.negSucc 30701364043, Int.negSucc 42197767325, Int.ofNat 17041187787,
    Int.ofNat 18430104783, Int.ofNat 8108894413, Int.ofNat 7660864809, Int.negSucc 1328631676, Int.negSucc 3967985298, Int.negSucc 2468044006, Int.negSucc 1887062709, Int.negSucc 826918735,
    Int.negSucc 313107469, Int.negSucc 127845128, Int.negSucc 27818238, Int.negSucc 10789986, Int.negSucc 1503071, Int.negSucc 505316, Int.negSucc 31614, Int.negSucc 1410,
    Int.ofNat 6338, Int.ofNat 2619, Int.ofNat 1121, Int.ofNat 283, Int.ofNat 88, Int.ofNat 14, Int.ofNat 2, Int.negSucc 0
],
  [
    Int.ofNat 2385766436554900, Int.negSucc 4847328496997589, Int.ofNat 5060114472177385, Int.negSucc 5362490994461617, Int.ofNat 5671527599924336, Int.negSucc 5865828021084752, Int.ofNat 5788420649420538, Int.negSucc 5270933949974079,
    Int.ofNat 4170645762953067, Int.negSucc 2450512969554761, Int.ofNat 248500329576741, Int.ofNat 2045715465315698, Int.negSucc 3836924247186709, Int.ofNat 4471078184839657, Int.negSucc 3573585665185537, Int.ofNat 1361801837070287,
    Int.ofNat 1220859687175229, Int.negSucc 2862885919561299, Int.ofNat 2659056330748610, Int.negSucc 859449468070792, Int.negSucc 1122728015625512, Int.ofNat 1787597639052808, Int.negSucc 852167171803587, Int.negSucc 505665762209441,
    Int.ofNat 937983637508161, Int.negSucc 322278044569199, Int.negSucc 365221094777420, Int.ofNat 375845472872726, Int.ofNat 23687018168379, Int.negSucc 203536769363596, Int.ofNat 58676632622036, Int.ofNat 81654635423584,
    Int.negSucc 44218352477462, Int.negSucc 31113753092592, Int.ofNat 19576399538783, Int.ofNat 14418479833543, Int.negSucc 5803342225395, Int.negSucc 8076448296661, Int.ofNat 779661478108, Int.ofNat 4531829323659,
    Int.ofNat 406794514081, Int.negSucc 2326755667888, Int.negSucc 454676703011, Int.ofNat 1103426413135, Int.ofNat 290903295905, Int.negSucc 515142006571, Int.negSucc 132231607898, Int.ofNat 260979428429,
    Int.ofNat 12010904015, Int.negSucc 151825709228, Int.ofNat 58946671518, Int.ofNat 93229639622, Int.negSucc 64134151677, Int.negSucc 49196584000, Int.ofNat 16213546712, Int.ofNat 4656047489,
    Int.ofNat 11546110520, Int.ofNat 16298037639, Int.ofNat 579135891, Int.negSucc 3055100545, Int.negSucc 2750525236, Int.negSucc 2891640073, Int.negSucc 1300502244, Int.negSucc 588466610,
    Int.negSucc 247719405, Int.negSucc 59099035, Int.negSucc 24321398, Int.negSucc 3533264, Int.negSucc 1323577, Int.negSucc 111766, Int.negSucc 23086, Int.ofNat 8930,
    Int.ofNat 4585, Int.ofNat 2282, Int.ofNat 639, Int.ofNat 215, Int.ofNat 38, Int.ofNat 10, Int.ofNat 0, Int.negSucc 0
]
]

private def c2_LL_2_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 1732729793894174, Int.ofNat 3387438749923237, Int.negSucc 3147609208337901, Int.ofNat 2722217665014720, Int.negSucc 2086154786856441, Int.ofNat 1217273724168756, Int.negSucc 126617584919596, Int.negSucc 1127007276239809,
    Int.ofNat 2402304684110816, Int.negSucc 3478034711352897, Int.ofNat 4064685592680233, Int.negSucc 3891148474700322, Int.ofNat 2819739491256947, Int.negSucc 1000459722701246, Int.negSucc 1061507248536021, Int.ofNat 2597687705927547,
    Int.negSucc 2906061483090644, Int.ofNat 1803529535633382, Int.ofNat 98399187960844, Int.negSucc 1616327995244978, Int.ofNat 1787112964954469, Int.negSucc 660632858320453, Int.negSucc 670065637236922, Int.ofNat 1060194968336228,
    Int.negSucc 402300831197853, Int.negSucc 392202914427136, Int.ofNat 500111937662670, Int.negSucc 55343553835887, Int.negSucc 255481652537627, Int.ofNat 143694989690262, Int.ofNat 80769921692584, Int.negSucc 99203321577308,
    Int.negSucc 12890171206521, Int.ofNat 48662166268818, Int.negSucc 3126660678247, Int.negSucc 19656747127831, Int.ofNat 3213927041237, Int.ofNat 7115521981173, Int.negSucc 989051730730, Int.negSucc 2598001922048,
    Int.negSucc 248527906932, Int.ofNat 1095816534745, Int.ofNat 543081548139, Int.negSucc 567494877197, Int.negSucc 453207986867, Int.ofNat 356470591691, Int.ofNat 298224507632, Int.negSucc 257074275709,
    Int.negSucc 171631462403, Int.ofNat 182929359821, Int.ofNat 79374956220, Int.negSucc 94046418853, Int.negSucc 16179196961, Int.ofNat 8031012832, Int.negSucc 23570897019, Int.ofNat 15877541891,
    Int.ofNat 24219179556, Int.ofNat 2716898500, Int.ofNat 252496194, Int.negSucc 2494958190, Int.negSucc 4026539060, Int.negSucc 1856620539, Int.negSucc 1046497099, Int.negSucc 448513181,
    Int.negSucc 119680787, Int.negSucc 51780719, Int.negSucc 7838858, Int.negSucc 3222449, Int.negSucc 306922, Int.negSucc 89086, Int.ofNat 9163, Int.ofNat 6976,
    Int.ofNat 4291, Int.ofNat 1348, Int.ofNat 495, Int.ofNat 96, Int.ofNat 27, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1168871065075129, Int.ofNat 2392707427195815, Int.negSucc 2552321034159613, Int.ofNat 2792470264235695, Int.negSucc 3074337502115540, Int.ofNat 3332575010724805, Int.negSucc 3483369053548958, Int.ofNat 3419518635748044,
    Int.negSucc 3040345789305601, Int.ofNat 2270913202603515, Int.negSucc 1124521195100854, Int.negSucc 266930965496178, Int.ofNat 1614194233194593, Int.negSucc 2530903547497470, Int.ofNat 2648622800018233, Int.negSucc 1831018271344457,
    Int.ofNat 341110246208487, Int.ofNat 1156625889923320, Int.negSucc 1879498791018198, Int.ofNat 1436706608466844, Int.negSucc 181333539851710, Int.negSucc 931263567486409, Int.ofNat 1094087114033608, Int.negSucc 351818047127297,
    Int.negSucc 462244566186671, Int.ofNat 589712457111187, Int.negSucc 116287272365246, Int.negSucc 288628045122307, Int.ofNat 226653428064626, Int.ofNat 57079785811923, Int.negSucc 146537538090361, Int.ofNat 21603359903321,
    Int.ofNat 69099080737686, Int.negSucc 30619527462468, Int.negSucc 28952114666003, Int.ofNat 21907822264438, Int.ofNat 12134582741339, Int.negSucc 12228345780622, Int.negSucc 5517950373197, Int.ofNat 5613095090767,
    Int.ofNat 2799873038213, Int.negSucc 2129474897789, Int.negSucc 1543576579849, Int.ofNat 660626486798, Int.ofNat 886163959308, Int.negSucc 167779433455, Int.negSucc 506242671456, Int.ofNat 52813214660,
    Int.ofNat 259425012625, Int.negSucc 51393965078, Int.negSucc 83037315072, Int.ofNat 62513738014, Int.negSucc 18314891728, Int.negSucc 58063737042, Int.ofNat 23159289725, Int.ofNat 25675480987,
    Int.ofNat 4455387507, Int.ofNat 6945462922, Int.negSucc 1599830964, Int.negSucc 4943493119, Int.negSucc 2366061946, Int.negSucc 1758775757, Int.negSucc 756027531, Int.negSucc 231449461,
    Int.negSucc 104202364, Int.negSucc 16535683, Int.negSucc 7385571, Int.negSucc 738854, Int.negSucc 260800, Int.ofNat 1176, Int.ofNat 8377, Int.ofNat 7402,
    Int.ofNat 2647, Int.ofNat 1066, Int.ofNat 228, Int.ofNat 69, Int.ofNat 8, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1076767087894264, Int.negSucc 2121089951153125, Int.ofNat 2011700703069595, Int.negSucc 1819069084609437, Int.ofNat 1516963507498355, Int.negSucc 1094222246185087, Int.ofNat 535517324917766, Int.ofNat 137371146327603,
    Int.negSucc 878875297300361, Int.ofNat 1583450266091049, Int.negSucc 2110849375400451, Int.ofNat 2291756210924831, Int.negSucc 1996166142128924, Int.ofNat 1203557988264835, Int.negSucc 72686568136894, Int.negSucc 1037497105245023,
    Int.ofNat 1687007350138376, Int.negSucc 1547349305245920, Int.ofNat 671697391501503, Int.ofNat 455553475648018, Int.negSucc 1133593332095357, Int.ofNat 946124974438588, Int.negSucc 132473398417727, Int.negSucc 585219405303683,
    Int.ofNat 626037447773780, Int.negSucc 114178083181558, Int.negSucc 329171414152277, Int.ofNat 295715358106176, Int.ofNat 26062298472962, Int.negSucc 184824286614044, Int.ofNat 69015817979057, Int.ofNat 72214726615530,
    Int.negSucc 62360381016971, Int.negSucc 22279645371781, Int.ofNat 39354091314087, Int.ofNat 7542129016675, Int.negSucc 22273391805066, Int.negSucc 3749725743870, Int.ofNat 11636623617470, Int.ofNat 2302667096586,
    Int.negSucc 5550331310969, Int.negSucc 1411773323229, Int.ofNat 2448326032706, Int.ofNat 811551437812, Int.negSucc 1054999289864, Int.negSucc 411328093122, Int.ofNat 490145938597, Int.ofNat 144723267320,
    Int.negSucc 264656051346, Int.ofNat 18602250533, Int.ofNat 153182090228, Int.negSucc 73427821486, Int.negSucc 77137561194, Int.ofNat 34036271846, Int.ofNat 13144282878, Int.ofNat 6001204821,
    Int.ofNat 17208558503, Int.negSucc 363323231, Int.negSucc 4964839725, Int.negSucc 2612325216, Int.negSucc 2786262059, Int.negSucc 1179618299, Int.negSucc 428117733, Int.negSucc 198161608,
    Int.negSucc 33313376, Int.negSucc 16042517, Int.negSucc 1629871, Int.negSucc 666433, Int.negSucc 26932, Int.ofNat 4762, Int.ofNat 11575, Int.ofNat 4827,
    Int.ofNat 2143, Int.ofNat 507, Int.ofNat 168, Int.ofNat 22, Int.ofNat 5, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 524158063141778, Int.negSucc 1078161331363573, Int.ofNat 1162804797251257, Int.negSucc 1295009489928718, Int.ofNat 1455888841828677, Int.negSucc 1619089851736941, Int.ofNat 1744440803013747, Int.negSucc 1781437280826352,
    Int.ofNat 1675534921873617, Int.negSucc 1377628424594708, Int.ofNat 872613820591776, Int.negSucc 192961325901154, Int.negSucc 546291298407110, Int.ofNat 1169712133963540, Int.negSucc 1462429373030458, Int.ofNat 1279595506628007,
    Int.negSucc 630867932620377, Int.negSucc 240023844293614, Int.ofNat 924998134840082, Int.negSucc 1055537152379812, Int.ofNat 560080069421482, Int.ofNat 206756404637580, Int.negSucc 690759932259344, Int.ofNat 560023827464092,
    Int.negSucc 19130853532429, Int.negSucc 387818942945964, Int.ofNat 327878804879124, Int.ofNat 20382933720755, Int.negSucc 221947039553979, Int.ofNat 116742573803983, Int.ofNat 68170536802901, Int.negSucc 97294640580472,
    Int.negSucc 327501340499, Int.ofNat 52233255791767, Int.negSucc 10672740130864, Int.negSucc 24658519778380, Int.ofNat 6395565153858, Int.ofNat 11931756583870, Int.negSucc 2574962889669, Int.negSucc 6067574471304,
    Int.ofNat 948887165738, Int.ofNat 3103016361301, Int.negSucc 425197212552, Int.negSucc 1562047985645, Int.ofNat 285694139092, Int.ofNat 784489518695, Int.negSucc 256694313579, Int.negSucc 391614739232,
    Int.ofNat 229402939756, Int.ofNat 175433837226, Int.negSucc 151864990486, Int.negSucc 49581181473, Int.ofNat 42790994015, Int.negSucc 19295597097, Int.ofNat 9644006551, Int.ofNat 29385305123,
    Int.ofNat 370246220, Int.negSucc 3027069652, Int.negSucc 2349012263, Int.negSucc 4140837052, Int.negSucc 1687733889, Int.negSucc 758553032, Int.negSucc 355775255, Int.negSucc 64284818,
    Int.negSucc 33145616, Int.negSucc 3365306, Int.negSucc 1560040, Int.negSucc 96753, Int.negSucc 13099, Int.ofNat 16023, Int.ofNat 8125, Int.ofNat 4027,
    Int.ofNat 1063, Int.ofNat 380, Int.ofNat 55, Int.ofNat 15, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 512055512973283, Int.ofNat 1009624776528466, Int.negSucc 964038516457179, Int.ofNat 881051789183905, Int.negSucc 751532628951245, Int.ofNat 566102686010097, Int.negSucc 318274731925974, Int.ofNat 11301316133883,
    Int.ofNat 337572237591938, Int.negSucc 688135083198924, Int.ofNat 979848347333326, Int.negSucc 1133328201413889, Int.ofNat 1076811165282073, Int.negSucc 771278980861789, Int.ofNat 256248254687409, Int.ofNat 336960336006780,
    Int.negSucc 796992397646996, Int.ofNat 918800483263428, Int.negSucc 619566373471505, Int.ofNat 34640714302974, Int.ofNat 505418411944013, Int.negSucc 667872221738848, Int.ofNat 361822663583658, Int.ofNat 145042431371939,
    Int.negSucc 432224786481648, Int.ofNat 296795272370475, Int.ofNat 60392838559565, Int.negSucc 254565281051548, Int.ofNat 141969151960312, Int.ofNat 72655343519586, Int.negSucc 131261145981718, Int.ofNat 23294983779455,
    Int.ofNat 64079382271837, Int.negSucc 36853788560980, Int.negSucc 20320146640249, Int.ofNat 23743484487878, Int.ofNat 4083163813785, Int.negSucc 11786163234184, Int.negSucc 587191459044, Int.ofNat 5496001487900,
    Int.ofNat 398542881943, Int.negSucc 2705433582327, Int.negSucc 456688636696, Int.ofNat 1460314858669, Int.ofNat 343903754171, Int.negSucc 842669177790, Int.negSucc 173090141254, Int.ofNat 477250654082,
    Int.ofNat 30456328213, Int.negSucc 212910215187, Int.ofNat 49986319160, Int.ofNat 32635260364, Int.negSucc 70270395095, Int.ofNat 20342291388, Int.ofNat 38922317655, Int.negSucc 582408380,
    Int.ofNat 2246205235, Int.negSucc 1451741415, Int.negSucc 5722736648, Int.negSucc 2178028128, Int.negSucc 1289229692, Int.negSucc 601997582, Int.negSucc 119080859, Int.negSucc 65266906,
    Int.negSucc 6577567, Int.negSucc 3420837, Int.negSucc 244468, Int.negSucc 63940, Int.ofNat 18566, Int.ofNat 12480, Int.ofNat 7053, Int.ofNat 2096,
    Int.ofNat 809, Int.ofNat 130, Int.ofNat 39, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 248935186529634, Int.ofNat 509932161307208, Int.negSucc 544790361064982, Int.ofNat 599154935172937, Int.negSucc 665518371485278, Int.ofNat 733951216976806, Int.negSucc 786812620598326, Int.ofNat 805776721706811,
    Int.negSucc 763990777847272, Int.ofNat 643963430158863, Int.negSucc 429009488362158, Int.ofNat 133976597941441, Int.ofNat 208142840222972, Int.negSucc 518213539021549, Int.ofNat 708343509749856, Int.negSucc 689754032426175,
    Int.ofNat 438335636820033, Int.negSucc 23945841328776, Int.negSucc 386181395192149, Int.ofNat 583096086658202, Int.negSucc 456593807755921, Int.ofNat 73795660522075, Int.ofNat 304011184543913, Int.negSucc 412195400733012,
    Int.ofNat 195669728985334, Int.ofNat 133534191297824, Int.negSucc 268462649982871, Int.ofNat 128820651891851, Int.ofNat 90529991056057, Int.negSucc 153861940986199, Int.ofNat 35233567215021, Int.ofNat 76913048308013,
    Int.negSucc 59785673760383, Int.negSucc 15512678200852, Int.ofNat 41887814105619, Int.negSucc 7960676947588, Int.negSucc 22155784868362, Int.ofNat 10004031045974, Int.ofNat 10522540858052, Int.negSucc 6178693546483,
    Int.negSucc 4985143411895, Int.ofNat 2920386184396, Int.ofNat 2468270594190, Int.negSucc 1241035720968, Int.negSucc 1244494403682, Int.ofNat 569276764766, Int.ofNat 573910557972, Int.negSucc 329644760009,
    Int.negSucc 175530319405, Int.ofNat 216199436644, Int.negSucc 23260653322, Int.negSucc 124789147959, Int.ofNat 44210925867, Int.ofNat 37884553090, Int.negSucc 3932414070, Int.ofNat 12246645075,
    Int.negSucc 166193407, Int.negSucc 7233388929, Int.negSucc 2453533738, Int.negSucc 2104541946, Int.negSucc 957361751, Int.negSucc 212153411, Int.negSucc 122615948, Int.negSucc 12243551,
    Int.negSucc 7108873, Int.negSucc 527219, Int.negSucc 182831, Int.ofNat 14909, Int.ofNat 17113, Int.ofNat 11463, Int.ofNat 3890, Int.ofNat 1622,
    Int.ofNat 288, Int.ofNat 93, Int.ofNat 6, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 186388808002026, Int.negSucc 364110600100321, Int.ofNat 346162920693417, Int.negSucc 307839752567317, Int.ofNat 254940251468526, Int.negSucc 175111233445470, Int.ofNat 75500050893161, Int.ofNat 51590664960049,
    Int.negSucc 190299753740206, Int.ofNat 333705689555375, Int.negSucc 450510259545411, Int.ofNat 515421687668071, Int.negSucc 493487569513260, Int.ofNat 366709884411806, Int.negSucc 144792717142002, Int.negSucc 129539045000611,
    Int.ofNat 364049639715806, Int.negSucc 470513302503013, Int.ofNat 377110049765010, Int.negSucc 116507428455784, Int.negSucc 190250813739235, Int.ofNat 367043977770249, Int.negSucc 297995553386025, Int.ofNat 43804058763799,
    Int.ofNat 205858567162486, Int.negSucc 249489681590650, Int.ofNat 78728865553336, Int.ofNat 117454026443580, Int.negSucc 157847911611184, Int.ofNat 31669832114392, Int.ofNat 88026489134254, Int.negSucc 72731510477292,
    Int.negSucc 13862090572581, Int.ofNat 54268428927208, Int.negSucc 18095806467407, Int.negSucc 29023460827500, Int.ofNat 20957868039095, Int.ofNat 13229404990903, Int.negSucc 14181097582489, Int.negSucc 5639435870043,
    Int.ofNat 7620914585334, Int.ofNat 2367712916024, Int.negSucc 3644619520916, Int.negSucc 948301019559, Int.ofNat 1695201514847, Int.ofNat 274617213318, Int.negSucc 815212627647, Int.ofNat 53845107928,
    Int.ofNat 388326721319, Int.negSucc 149688064849, Int.negSucc 150616611967, Int.ofNat 83867071767, Int.ofNat 15776997458, Int.negSucc 8462329627, Int.ofNat 27793106161, Int.ofNat 605916840,
    Int.negSucc 8072230352, Int.negSucc 2224047416, Int.negSucc 3303462273, Int.negSucc 1424664804, Int.negSucc 364193817, Int.negSucc 219931752, Int.negSucc 21772036, Int.negSucc 14089106,
    Int.negSucc 1030969, Int.negSucc 431617, Int.negSucc 1979, Int.ofNat 19922, Int.ofNat 17176, Int.ofNat 6785, Int.ofNat 3065, Int.ofNat 605,
    Int.ofNat 209, Int.ofNat 17, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 126162567726026, Int.negSucc 255147680853691, Int.ofNat 266325172666181, Int.negSucc 281382535655818, Int.ofNat 300228743916346, Int.negSucc 316611902167953, Int.ofNat 325891427084414, Int.negSucc 320338676634333,
    Int.ofNat 290730413373942, Int.negSucc 231993961970794, Int.ofNat 136705582457155, Int.negSucc 14048873742304, Int.negSucc 127507569640690, Int.ofNat 252655993417295, Int.negSucc 332533420357478, Int.ofNat 324338189951688,
    Int.negSucc 218179690033226, Int.ofNat 31155933566146, Int.ofNat 171106408187972, Int.negSucc 295215471657629, Int.ofNat 275559500987103, Int.negSucc 106032307780124, Int.negSucc 110179107774694, Int.ofNat 236256753673547,
    Int.negSucc 184566848580656, Int.ofNat 2350050819212, Int.ofNat 145635009396200, Int.negSucc 142535179418466, Int.ofNat 12689103742189, Int.ofNat 96565175783118, Int.negSucc 76545465237761, Int.negSucc 14772867700506,
    Int.ofNat 60314479686889, Int.negSucc 24343608794843, Int.negSucc 30059836282062, Int.ofNat 28161786608649, Int.ofNat 11326473800502, Int.negSucc 19722748366396, Int.negSucc 3200667631085, Int.ofNat 11152826315150,
    Int.ofNat 367381005532, Int.negSucc 5580466780378, Int.ofNat 434386112855, Int.ofNat 2599604161172, Int.negSucc 582173645725, Int.negSucc 1145954059476, Int.ofNat 520082219130, Int.ofNat 441109195749,
    Int.negSucc 346440105216, Int.negSucc 100975625562, Int.ofNat 131192855130, Int.negSucc 37836525842, Int.negSucc 9285463107, Int.ofNat 48283246776, Int.negSucc 891087462, Int.negSucc 7239339297,
    Int.negSucc 1154362178, Int.negSucc 4991148170, Int.negSucc 1969556795, Int.negSucc 603496156, Int.negSucc 376837566, Int.negSucc 37039607, Int.negSucc 26721577, Int.negSucc 1878951,
    Int.negSucc 914230, Int.negSucc 42164, Int.ofNat 16760, Int.ofNat 23469, Int.ofNat 11094, Int.ofNat 5452, Int.ofNat 1205, Int.ofNat 446,
    Int.ofNat 40, Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 40356975399268, Int.ofNat 77144268904255, Int.negSucc 68783000643229, Int.ofNat 52516675755915, Int.negSucc 30360032396788, Int.negSucc 1060105362186, Int.ofNat 38645715016407, Int.negSucc 84200618570631,
    Int.ofNat 131024877850791, Int.negSucc 176436835835875, Int.ofNat 208175346493263, Int.negSucc 218476736666242, Int.ofNat 193988961573361, Int.negSucc 130980917578634, Int.ofNat 31985022689650, Int.ofNat 84085247238362,
    Int.negSucc 183815387925121, Int.ofNat 229438277572961, Int.negSucc 190050788047954, Int.ofNat 71753283962629, Int.ofNat 81438478749498, Int.negSucc 189710574410144, Int.ofNat 187980753265784, Int.negSucc 72849756942060,
    Int.negSucc 80177062005597, Int.ofNat 156882383231722, Int.negSucc 104405710541621, Int.negSucc 22856642938674, Int.ofNat 104402608949265, Int.negSucc 71348615197707, Int.negSucc 19876355967457, Int.ofNat 64914064437373,
    Int.negSucc 28439290028862, Int.negSucc 28256879022933, Int.ofNat 32225604215134, Int.ofNat 5051746568564, Int.negSucc 21051390920540, Int.ofNat 2850818759037, Int.ofNat 11142689981440, Int.negSucc 3831573443507,
    Int.negSucc 5313061438618, Int.ofNat 2952557938192, Int.ofNat 2332071293698, Int.negSucc 1944175837455, Int.negSucc 885147295548, Int.ofNat 1155851982963, Int.ofNat 203477300561, Int.negSucc 564272108660,
    Int.ofNat 74878667702, Int.ofNat 160444100740, Int.negSucc 129199117360, Int.ofNat 3387165136, Int.ofNat 70778772651, Int.negSucc 7217869105, Int.negSucc 3280509460, Int.ofNat 1027909399,
    Int.negSucc 7264898141, Int.negSucc 2497725954, Int.negSucc 966974386, Int.negSucc 617137704, Int.negSucc 60320201, Int.negSucc 48587468, Int.negSucc 3237734, Int.negSucc 1797738,
    Int.negSucc 118669, Int.ofNat 750, Int.ofNat 28654, Int.ofNat 16949, Int.ofNat 9114, Int.ofNat 2278, Int.ofNat 901, Int.ofNat 90,
    Int.ofNat 27, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 58431339944515, Int.ofNat 117319921690699, Int.negSucc 118607014976694, Int.ofNat 119949399233439, Int.negSucc 120699665283691, Int.ofNat 118751001684269, Int.negSucc 113160932017178, Int.ofNat 100264315784989,
    Int.negSucc 79775934447912, Int.ofNat 47617512053559, Int.negSucc 6876431636260, Int.negSucc 43290928070907, Int.ofNat 92391569662608, Int.negSucc 134030551105042, Int.ofNat 151235220881774, Int.negSucc 135339544991278,
    Int.ofNat 79759231949921, Int.ofNat 6075808936197, Int.negSucc 94774250990962, Int.ofNat 152983741623425, Int.negSucc 143770412000449, Int.ofNat 67090663266149, Int.ofNat 45893622848810, Int.negSucc 128865088365567,
    Int.ofNat 124967094758460, Int.negSucc 39761600498485, Int.negSucc 66535982614744, Int.ofNat 105267985281526, Int.negSucc 50533717836138, Int.negSucc 34148891099622, Int.ofNat 69908283978915, Int.negSucc 29088716043781,
    Int.negSucc 30163426076212, Int.ofNat 36688124336611, Int.negSucc 1723996769773, Int.negSucc 20672036130283, Int.ofNat 11414436455532, Int.ofNat 7590714265949, Int.negSucc 9952131569688, Int.negSucc 1834480669420,
    Int.ofNat 6348295597739, Int.ofNat 37115841018, Int.negSucc 3546830567230, Int.ofNat 417223020869, Int.ofNat 1769406334086, Int.negSucc 494026882069, Int.negSucc 697568521401, Int.ofNat 415834399257,
    Int.ofNat 126447329043, Int.negSucc 256119589043, Int.ofNat 44001242857, Int.ofNat 89406534187, Int.negSucc 21332871981, Int.ofNat 5677936436, Int.ofNat 4375733871, Int.negSucc 10195569455,
    Int.negSucc 2834912834, Int.negSucc 1500353045, Int.negSucc 966579636, Int.negSucc 94054359, Int.negSucc 84780279, Int.negSucc 5315020, Int.negSucc 3338446, Int.negSucc 247310,
    Int.negSucc 38190, Int.ofNat 29952, Int.ofNat 24059, Int.ofNat 14281, Int.ofNat 4088, Int.ofNat 1731, Int.ofNat 191, Int.ofNat 63,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8100365124325, Int.ofNat 15228728193769, Int.negSucc 20877388573051, Int.ofNat 24505375933906, Int.negSucc 34838056029985, Int.ofNat 42676010959691, Int.negSucc 56619130888215, Int.ofNat 66459812613035,
    Int.negSucc 79633032088747, Int.ofNat 85090314974527, Int.negSucc 87655028410649, Int.ofNat 77613873266415, Int.negSucc 56974910350333, Int.ofNat 23287322024981, Int.ofNat 21255332678605, Int.negSucc 64236774668067,
    Int.ofNat 100374813460901, Int.negSucc 105918999196965, Int.ofNat 81754032766839, Int.negSucc 21167097929029, Int.negSucc 50518821948115, Int.ofNat 101518249537851, Int.negSucc 106265168901711, Int.ofNat 47733205597719,
    Int.ofNat 33256283524790, Int.negSucc 91493674862808, Int.ofNat 83115131670788, Int.negSucc 10765922205699, Int.negSucc 55354031507732, Int.ofNat 67723387867563, Int.negSucc 19790471164597, Int.negSucc 39089090373477,
    Int.ofNat 41667157161234, Int.negSucc 2999147973090, Int.negSucc 23100766548271, Int.ofNat 19460423034768, Int.ofNat 3658000629332, Int.negSucc 17123368329959, Int.ofNat 4009659549477, Int.ofNat 10286149686467,
    Int.negSucc 4445417176135, Int.negSucc 5090272851672, Int.ofNat 3006737904019, Int.ofNat 2122351311641, Int.negSucc 1756764417790, Int.negSucc 610070363491, Int.ofNat 934420143806, Int.negSucc 27721114371,
    Int.negSucc 405930289700, Int.ofNat 129270140399, Int.ofNat 95574958635, Int.negSucc 45856783405, Int.ofNat 21758327967, Int.ofNat 8562061111, Int.negSucc 13808072769, Int.negSucc 2719097479,
    Int.negSucc 2256799951, Int.negSucc 1448890112, Int.negSucc 140427560, Int.negSucc 142046316, Int.negSucc 8340908, Int.negSucc 5909124, Int.negSucc 446933, Int.negSucc 113509,
    Int.ofNat 23729, Int.ofNat 31457, Int.ofNat 20891, Int.ofNat 6961, Int.ofNat 3157, Int.ofNat 389, Int.ofNat 136, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19572179992036, Int.negSucc 40266301758187, Int.ofNat 37900349089373, Int.negSucc 37235357883412, Int.ofNat 33184234431764, Int.negSucc 29204745739538, Int.ofNat 22247098735791, Int.negSucc 12848489656121,
    Int.ofNat 1803208397436, Int.ofNat 14091941099410, Int.negSucc 28120611109037, Int.ofNat 47016659603239, Int.negSucc 57069327625573, Int.ofNat 67167005062586, Int.negSucc 59837316865482, Int.ofNat 45112489019224,
    Int.negSucc 12780127738117, Int.negSucc 25437430670374, Int.ofNat 59385949881414, Int.negSucc 80276248449494, Int.ofNat 65457321392566, Int.negSucc 28036876310396, Int.negSucc 30454118170949, Int.ofNat 72882468052754,
    Int.negSucc 72700800954084, Int.ofNat 33292905962742, Int.ofNat 33113101632813, Int.negSucc 67354151685996, Int.ofNat 48000987205412, Int.ofNat 2602163424465, Int.negSucc 49394638712263, Int.ofNat 41002253916748,
    Int.ofNat 4980341614506, Int.negSucc 29685230714038, Int.ofNat 22736487238762, Int.ofNat 3690336387112, Int.negSucc 23740085235619, Int.ofNat 9418357717054, Int.ofNat 14489501300250, Int.negSucc 10165383697825,
    Int.negSucc 6476441177263, Int.ofNat 6718517131526, Int.ofNat 2078628428906, Int.negSucc 3570304138022, Int.negSucc 195220987391, Int.ofNat 1610745781725, Int.negSucc 352472566347, Int.negSucc 557817828190,
    Int.ofNat 273759750849, Int.ofNat 79430063822, Int.negSucc 82224960933, Int.ofNat 46998056293, Int.ofNat 12790350204, Int.negSucc 18067062432, Int.negSucc 1815086879, Int.negSucc 3293037956,
    Int.negSucc 2080436327, Int.negSucc 200773169, Int.negSucc 228624896, Int.negSucc 12525200, Int.negSucc 10018562, Int.negSucc 740450, Int.negSucc 241937, Int.ofNat 6261,
    Int.ofNat 37320, Int.ofNat 28363, Int.ofNat 11234, Int.ofNat 5466, Int.ofNat 757, Int.ofNat 280, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14501007367241, Int.negSucc 26299165271839, Int.ofNat 30236924819101, Int.negSucc 28470584866816, Int.ofNat 33461292512151, Int.negSucc 31870712691820, Int.ofNat 36921283952705, Int.negSucc 34061495059900,
    Int.ofNat 36870585706955, Int.negSucc 30493378610863, Int.ofNat 27445880039141, Int.negSucc 15394614280902, Int.ofNat 3539007401943, Int.ofNat 13009027958756, Int.negSucc 30690541604970, Int.ofNat 42311302948159,
    Int.negSucc 51792734243510, Int.ofNat 42270301080138, Int.negSucc 26705318005893, Int.negSucc 6140520024110, Int.ofNat 36715137829598, Int.negSucc 55375223921565, Int.ofNat 54545751529368, Int.negSucc 19956639956184,
    Int.negSucc 19897124530908, Int.ofNat 53637517953817, Int.negSucc 53429269410232, Int.ofNat 12466640529318, Int.ofNat 28560355464802, Int.negSucc 49463702577658, Int.ofNat 28098834052175, Int.ofNat 19387714714901,
    Int.negSucc 35782277638720, Int.ofNat 17976624049059, Int.ofNat 9576580587332, Int.negSucc 27476729260249, Int.ofNat 11005401566094, Int.ofNat 18558984425857, Int.negSucc 15181989015029, Int.negSucc 7890420647583,
    Int.ofNat 10889281751320, Int.ofNat 1738170332630, Int.negSucc 5770648909127, Int.ofNat 550479502941, Int.ofNat 2397587490767, Int.negSucc 867108945280, Int.negSucc 690040262029, Int.ofNat 484501306978,
    Int.ofNat 32624695158, Int.negSucc 130070868163, Int.ofNat 82866347294, Int.ofNat 15857623682, Int.negSucc 22874940469, Int.ofNat 241268293, Int.negSucc 4661943729, Int.negSucc 2864548563,
    Int.negSucc 274876895, Int.negSucc 353636648, Int.negSucc 17989677, Int.negSucc 16309586, Int.negSucc 1156319, Int.negSucc 443372, Int.negSucc 25104, Int.ofNat 39032,
    Int.ofNat 35398, Int.ofNat 17157, Int.ofNat 8980, Int.ofNat 1412, Int.ofNat 553, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1498309018468, Int.ofNat 4656894418462, Int.negSucc 1859180938673, Int.ofNat 2058505012033, Int.ofNat 1693906731263, Int.negSucc 3426608160541, Int.ofNat 7882310431075, Int.negSucc 11894054354157,
    Int.ofNat 16298959889545, Int.negSucc 22115917862893, Int.ofNat 24587951375047, Int.negSucc 29866730043855, Int.ofNat 27087296995910, Int.negSucc 27216619902935, Int.ofNat 15989316641922, Int.negSucc 6824701750039,
    Int.negSucc 10625976193903, Int.ofNat 25307447867571, Int.negSucc 35250265198478, Int.ofNat 39064726134661, Int.negSucc 24053907958973, Int.ofNat 4987252469589, Int.ofNat 24268839355527, Int.negSucc 41635235474075,
    Int.ofNat 37825054252015, Int.negSucc 17558953757099, Int.negSucc 20547205930918, Int.ofNat 40517145943599, Int.negSucc 32802970524350, Int.ofNat 5012440991473, Int.ofNat 31152906623042, Int.negSucc 34082673799145,
    Int.ofNat 5692750411872, Int.ofNat 18490109554376, Int.negSucc 26029236102881, Int.ofNat 6989286170278, Int.ofNat 21636795261064, Int.negSucc 17321495289627, Int.negSucc 9594513183222, Int.ofNat 14467468023902,
    Int.ofNat 1446622256927, Int.negSucc 8050049658307, Int.ofNat 1480670388168, Int.ofNat 3232122708862, Int.negSucc 1538097334877, Int.negSucc 789744092886, Int.ofNat 756301243758, Int.negSucc 48114670802,
    Int.negSucc 187144028839, Int.ofNat 129698846434, Int.ofNat 16416969254, Int.negSucc 28087077628, Int.ofNat 3769403524, Int.negSucc 6401061718, Int.negSucc 3787112059, Int.negSucc 360321570,
    Int.negSucc 525917533, Int.negSucc 24686006, Int.negSucc 25519120, Int.negSucc 1728887, Int.negSucc 740961, Int.negSucc 70789, Int.ofNat 33608, Int.ofNat 39963,
    Int.ofNat 24746, Int.ofNat 13978, Int.ofNat 2524, Int.ofNat 1046, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8713913346769, Int.ofNat 15222101247150, Int.negSucc 17372786787098, Int.ofNat 14858952475863, Int.negSucc 16908073395596, Int.ofNat 13602957931626, Int.negSucc 15120650782611, Int.ofNat 10420961183940,
    Int.negSucc 10568507987108, Int.ofNat 4060811248727, Int.negSucc 1870093577735, Int.negSucc 5944443607364, Int.ofNat 10618354759041, Int.negSucc 17204075436761, Int.ofNat 22088004490423, Int.negSucc 22415364289926,
    Int.ofNat 22277277967803, Int.negSucc 11866542978825, Int.ofNat 2841887935152, Int.ofNat 13738375357177, Int.negSucc 24681564603044, Int.ofNat 28759498605256, Int.negSucc 24359210682150, Int.ofNat 3675650699204,
    Int.ofNat 15022613266956, Int.negSucc 31181460635452, Int.ofNat 29689156567698, Int.negSucc 6370663912286, Int.negSucc 16233572409898, Int.ofNat 31373264067711, Int.negSucc 21642536509928, Int.negSucc 8860417091972,
    Int.ofNat 24392113380456, Int.negSucc 18619184390529, Int.negSucc 1301774142246, Int.ofNat 22404833130486, Int.negSucc 15275915498997, Int.negSucc 11548416384277, Int.ofNat 16329694635382, Int.ofNat 1632051311404,
    Int.negSucc 10000406373284, Int.ofNat 2316401899818, Int.ofNat 4045246534309, Int.negSucc 2271131052767, Int.negSucc 860593756160, Int.ofNat 1069384810225, Int.negSucc 157764575000, Int.negSucc 249832634603,
    Int.ofNat 186171964952, Int.ofNat 13410874781, Int.negSucc 33542940889, Int.ofNat 8951530753, Int.negSucc 8517529058, Int.negSucc 4815160840, Int.negSucc 452056779, Int.negSucc 752306200,
    Int.negSucc 32323039, Int.negSucc 38387103, Int.negSucc 2495149, Int.negSucc 1161194, Int.negSucc 128500, Int.ofNat 18543, Int.ofNat 39555, Int.ofNat 33598,
    Int.ofNat 20581, Int.ofNat 4324, Int.ofNat 1894, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3794426872402, Int.ofNat 6229919788088, Int.negSucc 8101879688299, Int.ofNat 7407293798127, Int.negSucc 9548692720474, Int.ofNat 9598124235934, Int.negSucc 11563410855264, Int.ofNat 12271053620507,
    Int.negSucc 13266063139859, Int.ofNat 14178987326813, Int.negSucc 13019492798301, Int.ofNat 13140001781273, Int.negSucc 8635523383965, Int.ofNat 6672564014147, Int.ofNat 1129969705870, Int.negSucc 5482626276747,
    Int.ofNat 13314100180217, Int.negSucc 17288332511000, Int.ofNat 18194408455998, Int.negSucc 16095526529126, Int.ofNat 5294532210293, Int.ofNat 4290182620715, Int.negSucc 17584363628771, Int.ofNat 22728772578741,
    Int.negSucc 17623066889202, Int.ofNat 6083777717903, Int.ofNat 13963624299946, Int.negSucc 23319399818121, Int.ofNat 18913950669756, Int.negSucc 3705147122689, Int.negSucc 18323646071186, Int.ofNat 22513384527822,
    Int.negSucc 7230756979709, Int.negSucc 9885388912596, Int.ofNat 19728737494111, Int.negSucc 9435544329349, Int.negSucc 13175356108077, Int.ofNat 15712707986628, Int.ofNat 2536985256329, Int.negSucc 11193287614382,
    Int.ofNat 2737786291245, Int.ofNat 4762113801842, Int.negSucc 2924643625094, Int.negSucc 923090208870, Int.ofNat 1390377407363, Int.negSucc 281600361810, Int.negSucc 314035772690, Int.ofNat 248974488750,
    Int.ofNat 6554190669, Int.negSucc 39103006642, Int.ofNat 15742103770, Int.negSucc 10971598521, Int.negSucc 5899630950, Int.negSucc 542389982, Int.negSucc 1035555004, Int.negSucc 40334500,
    Int.negSucc 55512013, Int.negSucc 3485891, Int.negSucc 1733187, Int.negSucc 194008, Int.negSucc 7092, Int.ofNat 31864, Int.ofNat 42725, Int.ofNat 28589,
    Int.ofNat 7108, Int.ofNat 3291, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r2_e0_p5 : List (List Int) := [
  [
    Int.ofNat 3010801076497, Int.negSucc 4835485324092, Int.ofNat 5699139894502, Int.negSucc 4049211577367, Int.ofNat 4624880900017, Int.negSucc 2312592207083, Int.ofNat 2522286456809, Int.ofNat 587737787817,
    Int.negSucc 879509876525, Int.ofNat 4621922371152, Int.negSucc 5438034554092, Int.ofNat 8997130479701, Int.negSucc 9934148892138, Int.ofNat 11598799388819, Int.negSucc 11554455659451, Int.ofNat 9200449412574,
    Int.negSucc 6782914710025, Int.negSucc 88239081243, Int.ofNat 4680226375513, Int.negSucc 11857308491744, Int.ofNat 14530491536316, Int.negSucc 13554323854893, Int.ofNat 8832229838380, Int.ofNat 2597701589852,
    Int.negSucc 11008970334151, Int.ofNat 17420997877280, Int.negSucc 14749659151006, Int.ofNat 1868551576151, Int.ofNat 9945772220179, Int.negSucc 18172442347049, Int.ofNat 13170518288040, Int.ofNat 3801511987618,
    Int.negSucc 14466420717441, Int.ofNat 13626191064710, Int.negSucc 1886735044903, Int.negSucc 13547678492380, Int.ofNat 12582343108836, Int.ofNat 4009305462394, Int.negSucc 11290291154176, Int.ofNat 2518917310611,
    Int.ofNat 5296855302904, Int.negSucc 3344738123079, Int.negSucc 1005317539907, Int.ofNat 1676750482429, Int.negSucc 396825752649, Int.negSucc 375911087500, Int.ofNat 312832192835, Int.negSucc 3320719418,
    Int.negSucc 44673962233, Int.ofNat 23805891284, Int.negSucc 13662863488, Int.negSucc 6982167004, Int.negSucc 621557033, Int.negSucc 1372219138, Int.negSucc 47913075, Int.negSucc 77168397,
    Int.negSucc 4711577, Int.negSucc 2485727, Int.negSucc 263253, Int.negSucc 41670, Int.ofNat 15716, Int.ofNat 50493, Int.ofNat 37309, Int.ofNat 11216,
    Int.ofNat 5485, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3604717060638, Int.negSucc 6428432091737, Int.ofNat 7314911628707, Int.negSucc 6692380147488, Int.ofNat 7531590688482, Int.negSucc 7039457884066, Int.ofNat 7541126306093, Int.negSucc 7063499623562,
    Int.ofNat 6782819844108, Int.negSucc 6107661440166, Int.ofNat 4538656350050, Int.negSucc 3415195043535, Int.ofNat 325796110801, Int.ofNat 1304778415795, Int.negSucc 5243968721402, Int.ofNat 6810235817524,
    Int.negSucc 9466523713712, Int.ofNat 9488687061232, Int.negSucc 7933108790991, Int.ofNat 4956240175380, Int.ofNat 1336441961177, Int.negSucc 5921079276271, Int.ofNat 11174171379767, Int.negSucc 11626318788871,
    Int.ofNat 7377072673268, Int.negSucc 641639846966, Int.negSucc 9096446316550, Int.ofNat 12908980555345, Int.negSucc 9991792118351, Int.ofNat 1605590761949, Int.ofNat 10104510145540, Int.negSucc 13102890156562,
    Int.ofNat 5742103725215, Int.ofNat 4542808437596, Int.negSucc 11952023887861, Int.ofNat 7742014362664, Int.ofNat 5507216677227, Int.negSucc 10161474209665, Int.ofNat 1642925070584, Int.ofNat 5553268029157,
    Int.negSucc 3412090859063, Int.negSucc 1127024794192, Int.ofNat 1884093792426, Int.negSucc 477507499625, Int.negSucc 432084009302, Int.ofNat 370990534199, Int.negSucc 14240161990, Int.negSucc 50204101969,
    Int.ofNat 32509413978, Int.negSucc 16424640566, Int.negSucc 8004311253, Int.negSucc 678927327, Int.negSucc 1751030149, Int.negSucc 54118697, Int.negSucc 103121138, Int.negSucc 6146938,
    Int.negSucc 3440678, Int.negSucc 335045, Int.negSucc 80635, Int.negSucc 7948, Int.ofNat 54721, Int.ofNat 45461, Int.ofNat 16990, Int.ofNat 8777,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 89058329904, Int.negSucc 323106213409, Int.ofNat 71777467851, Int.negSucc 881397723209, Int.ofNat 832320117247, Int.negSucc 1995147556176, Int.ofNat 2101602085839, Int.negSucc 3580413025743,
    Int.ofNat 3756407446096, Int.negSucc 5317798770260, Int.ofNat 5375486786744, Int.negSucc 6473908080240, Int.ofNat 6079862675384, Int.negSucc 5888960157275, Int.ofNat 4654737182042, Int.negSucc 2509560191659,
    Int.ofNat 387465494951, Int.ofNat 3220972469483, Int.negSucc 5267616167233, Int.ofNat 7800476007032, Int.negSucc 7662969021174, Int.ofNat 5749910868822, Int.negSucc 2184990042165, Int.negSucc 3624813668695,
    Int.ofNat 7301934718781, Int.negSucc 9364571015040, Int.ofNat 6871205740608, Int.negSucc 81410286181, Int.negSucc 6017811217694, Int.ofNat 9958536724519, Int.negSucc 7283370579534, Int.negSucc 1261622710816,
    Int.ofNat 7694525607673, Int.negSucc 8454903816397, Int.ofNat 2575959752548, Int.ofNat 6348538579307, Int.negSucc 7967567059846, Int.ofNat 333947557703, Int.ofNat 5443085771332, Int.negSucc 3084355184698,
    Int.negSucc 1284639059152, Int.ofNat 1975010582538, Int.negSucc 501726814888, Int.negSucc 479257528433, Int.ofNat 416161032048, Int.negSucc 23477506598, Int.negSucc 55640599688, Int.ofNat 40980044556,
    Int.negSucc 19031785619, Int.negSucc 8916221908, Int.negSucc 704734807, Int.negSucc 2152313529, Int.negSucc 58043811, Int.negSucc 132484897, Int.negSucc 7721148, Int.negSucc 4602545,
    Int.negSucc 412847, Int.negSucc 117162, Int.negSucc 35525, Int.ofNat 53030, Int.ofNat 51196, Int.ofNat 24722, Int.ofNat 13486, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2196801489901, Int.ofNat 4023736584204, Int.negSucc 4339954520364, Int.ofNat 3929971436688, Int.negSucc 4119436598922, Int.ofNat 3635207335803, Int.negSucc 3559536784804, Int.ofNat 2936704334520,
    Int.negSucc 2412354938313, Int.ofNat 1593601021864, Int.negSucc 476269437177, Int.negSucc 510178879811, Int.ofNat 2141092798341, Int.negSucc 3059076615180, Int.ofNat 4656302336436, Int.negSucc 4972746727394,
    Int.ofNat 5460030717398, Int.negSucc 4516519463917, Int.ofNat 2882554678451, Int.negSucc 607762356697, Int.negSucc 2633451431785, Int.ofNat 4730032325776, Int.negSucc 6505096722291, Int.ofNat 5728971098406,
    Int.negSucc 2909766055356, Int.negSucc 954555180815, Int.ofNat 5482716770043, Int.negSucc 6994448740805, Int.ofNat 5242581666817, Int.negSucc 682869758015, Int.negSucc 5135137402215, Int.ofNat 7107124517257,
    Int.negSucc 4027690842824, Int.negSucc 1493170508369, Int.ofNat 6071053668158, Int.negSucc 5154260718436, Int.negSucc 1019733065816, Int.ofNat 4921624437593, Int.negSucc 2416697338354, Int.negSucc 1445839088270,
    Int.ofNat 1927928879423, Int.negSucc 458660998275, Int.negSucc 513612098999, Int.ofNat 441804356566, Int.negSucc 28287560093, Int.negSucc 60858963862, Int.ofNat 48230222988, Int.negSucc 21224822459,
    Int.negSucc 9681950175, Int.negSucc 692033995, Int.negSucc 2548908136, Int.negSucc 58997332, Int.negSucc 163678442, Int.negSucc 9320203, Int.negSucc 5946186, Int.negSucc 504148,
    Int.negSucc 143923, Int.negSucc 61038, Int.ofNat 43397, Int.ofNat 52321, Int.ofNat 34562, Int.ofNat 19909, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 821902569000, Int.ofNat 1830916559976, Int.negSucc 1781165579338, Int.ofNat 2124596415502, Int.negSucc 2174993492986, Int.ofNat 2665417730646, Int.negSucc 2752737541381, Int.ofNat 3322671732763,
    Int.negSucc 3339587931741, Int.ofNat 3822051547327, Int.negSucc 3606267164318, Int.ofNat 3715925737590, Int.negSucc 3082820305043, Int.ofNat 2493285215942, Int.negSucc 1363111472021, Int.negSucc 32850340632,
    Int.ofNat 1400025982580, Int.negSucc 3083661820856, Int.ofNat 3902551349833, Int.negSucc 4578349664153, Int.ofNat 3846414139900, Int.negSucc 2318117620981, Int.ofNat 21078057958, Int.ofNat 2809394902459,
    Int.negSucc 4469776864504, Int.ofNat 5012718567307, Int.negSucc 3290485298151, Int.negSucc 141523206044, Int.ofNat 3367361521475, Int.negSucc 5287746647685, Int.ofNat 4047384010327, Int.negSucc 90302149516,
    Int.negSucc 3577476901049, Int.ofNat 4686637506026, Int.negSucc 2333789304031, Int.negSucc 2020306785394, Int.ofNat 4024402543740, Int.negSucc 1549952762889, Int.negSucc 1558313071740, Int.ofNat 1743645151507,
    Int.negSucc 352912987227, Int.negSucc 530631287422, Int.ofNat 443490578041, Int.negSucc 26762839595, Int.negSucc 65594626333, Int.ofNat 53325670450, Int.negSucc 22748771209, Int.negSucc 10279537981,
    Int.negSucc 638426311, Int.negSucc 2908768624, Int.negSucc 56660790, Int.negSucc 194509457, Int.negSucc 10803835, Int.negSucc 7407005, Int.negSucc 616788, Int.negSucc 155519,
    Int.negSucc 77505, Int.ofNat 24835, Int.ofNat 46748, Int.ofNat 46434, Int.ofNat 28243, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1116883527272, Int.negSucc 2058270753067, Int.ofNat 2151717178308, Int.negSucc 1896190506547, Int.ofNat 1877093747397, Int.negSucc 1521895947986, Int.ofNat 1334686849305, Int.negSucc 855898997356,
    Int.ofNat 441359505004, Int.ofNat 155420213360, Int.negSucc 807957216968, Int.ofNat 1434925716830, Int.negSucc 2202268251202, Int.ofNat 2637577864368, Int.negSucc 3186580777990, Int.ofNat 3090395252077,
    Int.negSucc 2935340491731, Int.ofNat 2044564702339, Int.negSucc 903899196677, Int.negSucc 555169900087, Int.ofNat 2152056337471, Int.negSucc 3142378512447, Int.ofNat 3683993905098, Int.negSucc 2926306320557,
    Int.ofNat 1297006410881, Int.ofNat 890251202943, Int.negSucc 3033146395825, Int.ofNat 3788532051195, Int.negSucc 2945938843662, Int.ofNat 588820893464, Int.ofNat 2236266740554, Int.negSucc 3632131060737,
    Int.ofNat 2673995835370, Int.negSucc 85826639064, Int.negSucc 2418558508695, Int.ofNat 2880458655488, Int.negSucc 668560792569, Int.negSucc 1570007732172, Int.ofNat 1447291980022, Int.negSucc 204164938584,
    Int.negSucc 525821191803, Int.ofNat 419991587376, Int.negSucc 18505085844, Int.negSucc 69415996524, Int.ofNat 55561814062, Int.negSucc 23399688243, Int.negSucc 10696397675, Int.negSucc 547064442,
    Int.negSucc 3199023303, Int.negSucc 51176789, Int.negSucc 222398108, Int.negSucc 12032577, Int.negSucc 8879000, Int.negSucc 753342, Int.negSucc 150709, Int.negSucc 79123,
    Int.negSucc 2005, Int.ofNat 33082, Int.ofNat 59969, Int.ofNat 38514, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 851686809284, Int.negSucc 1767869387260, Int.ofNat 1769125285755, Int.negSucc 1905001010851, Int.ofNat 1946692721955, Int.negSucc 2136221264205, Int.ofNat 2169335794503, Int.negSucc 2360099881550,
    Int.ofNat 2305949589841, Int.negSucc 2399298334340, Int.ofNat 2154804949568, Int.negSucc 2013732734133, Int.ofNat 1489578774157, Int.negSucc 998053603018, Int.ofNat 208755278251, Int.ofNat 595471927613,
    Int.negSucc 1410421491883, Int.ofNat 2182012269614, Int.negSucc 2525404162449, Int.ofNat 2640639697328, Int.negSucc 2030174544966, Int.ofNat 1077134959497, Int.ofNat 305731036702, Int.negSucc 1705248826397,
    Int.ofNat 2586140822154, Int.negSucc 2771187486664, Int.ofNat 1828782589468, Int.negSucc 172690640878, Int.negSucc 1603915155408, Int.ofNat 2668922145478, Int.negSucc 2346476014846, Int.ofNat 722066950165,
    Int.ofNat 1237661689047, Int.negSucc 2198855852834, Int.ofNat 1686720491008, Int.ofNat 56463680567, Int.negSucc 1451665031302, Int.ofNat 1084178219676, Int.negSucc 41947684221, Int.negSucc 496259825612,
    Int.ofNat 373769917004, Int.negSucc 4847429644, Int.negSucc 71768949466, Int.ofNat 54606667159, Int.negSucc 23067725197, Int.negSucc 10922626715, Int.negSucc 426569408, Int.negSucc 3390826813,
    Int.negSucc 43146632, Int.negSucc 244714066, Int.negSucc 12895261, Int.negSucc 10224643, Int.negSucc 906157, Int.negSucc 133405, Int.negSucc 63598, Int.negSucc 34552,
    Int.ofNat 11233, Int.ofNat 74464, Int.ofNat 50496, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 560758505732, Int.ofNat 1020648997492, Int.negSucc 1055401417725, Int.ofNat 887486433568, Int.negSucc 844190300266, Int.ofNat 599407225610, Int.negSucc 457124684501, Int.ofNat 128936221477,
    Int.ofNat 127786732218, Int.negSucc 520311444934, Int.ofNat 872953205389, Int.negSucc 1254989970587, Int.ofNat 1613133807435, Int.negSucc 1833272200232, Int.ofNat 2014385685943, Int.negSucc 1874376056235,
    Int.ofNat 1659535225582, Int.negSucc 1045860478378, Int.ofNat 366676682037, Int.ofNat 527832081814, Int.negSucc 1337450058758, Int.ofNat 1900122017263, Int.negSucc 2112698232460, Int.ofNat 1681894372241,
    Int.negSucc 849352359048, Int.negSucc 370745160336, Int.ofNat 1449651450211, Int.negSucc 2013621318193, Int.ofNat 1767070333886, Int.negSucc 708651854456, Int.negSucc 610675906424, Int.ofNat 1610807976834,
    Int.negSucc 1555079541832, Int.ofNat 649162857772, Int.ofNat 517301432446, Int.negSucc 1210718097302, Int.ofNat 709786290280, Int.ofNat 102732563827, Int.negSucc 442323544620, Int.ofNat 310656646157,
    Int.ofNat 11477647784, Int.negSucc 72095149963, Int.ofNat 50573700191, Int.negSucc 21764546614, Int.negSucc 10945979068, Int.negSucc 289768731, Int.negSucc 3464033331, Int.negSucc 33534273,
    Int.negSucc 259170569, Int.negSucc 13326794, Int.negSucc 11296672, Int.negSucc 1056045, Int.negSucc 111783, Int.negSucc 33639, Int.negSucc 68496, Int.negSucc 17179,
    Int.ofNat 88913, Int.ofNat 63669, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 636030124189, Int.ofNat 1285584385058, Int.negSucc 1305119183191, Int.ofNat 1354211471360, Int.negSucc 1390201576098, Int.ofNat 1462093126471, Int.negSucc 1481710334838, Int.ofNat 1544117584298,
    Int.negSucc 1496454932790, Int.ofNat 1494931312829, Int.negSucc 1317517194989, Int.ofNat 1184682135536, Int.negSucc 830155461380, Int.ofNat 520722065626, Int.negSucc 11092343516, Int.negSucc 432808547636,
    Int.ofNat 942394236249, Int.negSucc 1329411388821, Int.ofNat 1547102021968, Int.negSucc 1574612325175, Int.ofNat 1234942036221, Int.negSucc 731849435099, Int.negSucc 64949431482, Int.ofNat 784769709893,
    Int.negSucc 1371414461073, Int.ofNat 1540651371559, Int.negSucc 1189619007212, Int.ofNat 472600058027, Int.ofNat 487043868664, Int.negSucc 1121434700035, Int.ofNat 1291319569229, Int.negSucc 780393952707,
    Int.negSucc 83278304062, Int.ofNat 692879888315, Int.negSucc 889872004267, Int.ofNat 376552566845, Int.ofNat 205898607907, Int.negSucc 368669953528, Int.ofNat 238737417102, Int.ofNat 27117289404,
    Int.negSucc 69992132464, Int.ofNat 44004222921, Int.negSucc 19626227957, Int.negSucc 10751515595, Int.negSucc 151497656, Int.negSucc 3410648319, Int.negSucc 23493543, Int.negSucc 264198737,
    Int.negSucc 13311187, Int.negSucc 11966944, Int.negSucc 1176297, Int.negSucc 95599, Int.ofNat 3187, Int.negSucc 98525, Int.negSucc 48803, Int.ofNat 102106,
    Int.ofNat 77216, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 340299032837, Int.negSucc 611375268636, Int.ofNat 637467695346, Int.negSucc 522834665101, Int.ofNat 501343381374, Int.negSucc 334689335688, Int.ofNat 256843485418, Int.negSucc 34789834444,
    Int.negSucc 104248739768, Int.ofNat 368304121019, Int.negSucc 554466836791, Int.ofNat 812870854377, Int.negSucc 995050789464, Int.ofNat 1155004376252, Int.negSucc 1238179365575, Int.ofNat 1180419167809,
    Int.negSucc 1057144417342, Int.ofNat 710221326946, Int.negSucc 351662175294, Int.negSucc 187740599795, Int.ofNat 618469292272, Int.negSucc 1022136345653, Int.ofNat 1179612528162, Int.negSucc 1064770958529,
    Int.ofNat 717235545972, Int.negSucc 96097919955, Int.negSucc 451439938665, Int.ofNat 924708337236, Int.negSucc 969571112085, Int.ofNat 669056103932, Int.negSucc 134933195218, Int.negSucc 460855733841,
    Int.ofNat 639446161691, Int.negSucc 551468837719, Int.ofNat 121700907561, Int.ofNat 256251972331, Int.negSucc 283809934661, Int.ofNat 166717203117, Int.ofNat 39046161711, Int.negSucc 65358752913,
    Int.ofNat 35761625272, Int.negSucc 16889540784, Int.negSucc 10326722111, Int.negSucc 25979236, Int.negSucc 3236245719, Int.negSucc 14153673, Int.negSucc 259221922, Int.negSucc 12872508,
    Int.negSucc 12153891, Int.negSucc 1241082, Int.negSucc 92629, Int.ofNat 36472, Int.negSucc 119448, Int.negSucc 79017, Int.ofNat 112784, Int.ofNat 90085,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 403481652813, Int.negSucc 792679801456, Int.ofNat 828263320206, Int.negSucc 837163485057, Int.ofNat 883690807477, Int.negSucc 908991603951, Int.ofNat 946008925245, Int.negSucc 970385983074,
    Int.ofNat 965948415970, Int.negSucc 960443272507, Int.ofNat 874565380703, Int.negSucc 803469248888, Int.ofNat 603075202852, Int.negSucc 441436223622, Int.ofNat 131101333323, Int.ofNat 103437339028,
    Int.negSucc 444065219502, Int.ofNat 661293748860, Int.negSucc 869144695463, Int.ofNat 921752674766, Int.negSucc 826473887774, Int.ofNat 617183347456, Int.negSucc 214107047975, Int.negSucc 143465198478,
    Int.ofNat 560334718363, Int.negSucc 729571384840, Int.ofNat 743853194109, Int.negSucc 506596393873, Int.ofNat 91462268417, Int.ofNat 243369540537, Int.negSucc 533312367451, Int.ofNat 456200977350,
    Int.negSucc 255516028392, Int.negSucc 39735889410, Int.ofNat 256277238072, Int.negSucc 198255312470, Int.ofNat 102211585119, Int.ofNat 45351592339, Int.negSucc 58469062483, Int.ofNat 26863056384,
    Int.negSucc 13847447908, Int.negSucc 9670163266, Int.ofNat 75584038, Int.negSucc 2959009864, Int.negSucc 6411911, Int.negSucc 244765974, Int.negSucc 12061722, Int.negSucc 11839814,
    Int.negSucc 1234832, Int.negSucc 105658, Int.ofNat 56278, Int.negSucc 127434, Int.negSucc 102838, Int.ofNat 119835, Int.ofNat 101116, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 264321919200, Int.ofNat 482931885551, Int.negSucc 505274255017, Int.ofNat 432818551368, Int.negSucc 430613565136, Int.ofNat 324841194791, Int.negSucc 293531987267, Int.ofNat 148926192649,
    Int.negSucc 84703575881, Int.negSucc 95321677612, Int.ofNat 187938428092, Int.negSucc 380253106539, Int.ofNat 478892991185, Int.negSucc 632132642135, Int.ofNat 691659935437, Int.negSucc 732081164119,
    Int.ofNat 696888822161, Int.negSucc 563772378719, Int.ofNat 407986360889, Int.negSucc 118709724189, Int.negSucc 99316358430, Int.ofNat 398620593338, Int.negSucc 527572458104, Int.ofNat 615743729763,
    Int.negSucc 522643202336, Int.ofNat 304645596459, Int.negSucc 62972721352, Int.negSucc 249511267691, Int.ofNat 353758897317, Int.negSucc 413020082149, Int.ofNat 243653243607, Int.negSucc 41391876036,
    Int.negSucc 114635151194, Int.ofNat 219016163989, Int.negSucc 121915737533, Int.ofNat 50435030867, Int.ofNat 45607177655, Int.negSucc 49942731990, Int.ofNat 18290503846, Int.negSucc 10795684142,
    Int.negSucc 8799859783, Int.ofNat 146649179, Int.negSucc 2606634634, Int.negSucc 785588, Int.negSucc 222375432, Int.negSucc 10947087, Int.negSucc 11072656, Int.negSucc 1158306,
    Int.negSucc 131278, Int.ofNat 56554, Int.negSucc 120965, Int.negSucc 116052, Int.ofNat 122486, Int.ofNat 109205, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 202503302256, Int.ofNat 371932094581, Int.negSucc 421791666400, Int.ofNat 406617548501, Int.negSucc 467952337961, Int.ofNat 467843829537, Int.negSucc 529599716798, Int.ofNat 536771195207,
    Int.negSucc 580308802403, Int.ofNat 580917579293, Int.negSucc 580310598865, Int.ofNat 555710945311, Int.negSucc 484045045540, Int.ofNat 417790140475, Int.negSucc 262917865782, Int.ofNat 155187072367,
    Int.ofNat 57340348655, Int.negSucc 173643269486, Int.ofNat 365970401956, Int.negSucc 425639875988, Int.ofNat 490175736592, Int.negSucc 435161307388, Int.ofNat 312106317532, Int.negSucc 162937806311,
    Int.negSucc 70465952642, Int.ofNat 185495911650, Int.negSucc 332705653144, Int.ofNat 286248722610, Int.negSucc 223086582616, Int.ofNat 72361204184, Int.ofNat 79881431112, Int.negSucc 125165329351,
    Int.ofNat 162325022308, Int.negSucc 61757873932, Int.ofNat 13609452217, Int.ofNat 40760903138, Int.negSucc 40619564224, Int.ofNat 10827236347, Int.negSucc 7984240768, Int.negSucc 7757443015,
    Int.ofNat 185876394, Int.negSucc 2211809983, Int.ofNat 2637246, Int.negSucc 194350560, Int.negSucc 9610547, Int.negSucc 9952479, Int.negSucc 1028415, Int.negSucc 161054,
    Int.ofNat 37272, Int.negSucc 101238, Int.negSucc 116237, Int.ofNat 120437, Int.ofNat 113488, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 209763801109, Int.negSucc 402809121433, Int.ofNat 411111905881, Int.negSucc 382122848419, Int.ofNat 382560846818, Int.negSucc 334640675681, Int.ofNat 324976700349, Int.negSucc 250539695305,
    Int.ofNat 227474247921, Int.negSucc 122015308724, Int.ofNat 84562102919, Int.ofNat 46912379336, Int.negSucc 92635046761, Int.ofNat 228493896829, Int.negSucc 265420058950, Int.ofNat 365177749300,
    Int.negSucc 367802299013, Int.ofNat 383651096179, Int.negSucc 332833593095, Int.ofNat 240143182865, Int.negSucc 147871982183, Int.negSucc 18105427717, Int.ofNat 95487011764, Int.negSucc 235647468092,
    Int.ofNat 229494151453, Int.negSucc 247028903131, Int.ofNat 153280578720, Int.negSucc 55452988932, Int.negSucc 28530794485, Int.ofNat 121851083239, Int.negSucc 99123754015, Int.ofNat 103041869158,
    Int.negSucc 20570041318, Int.negSucc 8839261542, Int.ofNat 32647299165, Int.negSucc 31380959368, Int.ofNat 4955758031, Int.negSucc 5584904305, Int.negSucc 6605781391, Int.ofNat 196559569,
    Int.negSucc 1807303665, Int.ofNat 4139375, Int.negSucc 163363770, Int.negSucc 8146590, Int.negSucc 8608085, Int.negSucc 871874, Int.negSucc 184560, Int.ofNat 4429,
    Int.negSucc 71856, Int.negSucc 103381, Int.ofNat 113921, Int.ofNat 113488, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 46248577838, Int.negSucc 52812656913, Int.ofNat 104830619011, Int.negSucc 77091531378, Int.ofNat 140517665260, Int.negSucc 123386345994, Int.ofNat 194683027164, Int.negSucc 185376602112,
    Int.ofNat 256486181764, Int.negSucc 249871839557, Int.ofNat 306721408523, Int.negSucc 295009346316, Int.ofNat 318436400573, Int.negSucc 293059820837, Int.ofNat 264745811458, Int.negSucc 221769976190,
    Int.ofNat 136232300886, Int.negSucc 84099518625, Int.negSucc 37723769091, Int.ofNat 74580851467, Int.negSucc 182819538294, Int.ofNat 174890680387, Int.negSucc 213856408034, Int.ofNat 154766424774,
    Int.negSucc 107789884600, Int.ofNat 37580105112, Int.ofNat 46559997770, Int.negSucc 64374058228, Int.ofNat 111565839814, Int.negSucc 61153103083, Int.ofNat 53006736378, Int.ofNat 2869429863,
    Int.negSucc 19483863551, Int.ofNat 23347318613, Int.negSucc 22976938951, Int.ofNat 833377381, Int.negSucc 3680089959, Int.negSucc 5420365191, Int.ofNat 185212935, Int.negSucc 1421641279,
    Int.ofNat 4235131, Int.negSucc 132042671, Int.negSucc 6657702, Int.negSucc 7171662, Int.negSucc 715696, Int.negSucc 193046, Int.negSucc 32096, Int.negSucc 37916,
    Int.negSucc 79882, Int.ofNat 103656, Int.ofNat 109205, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 184268503557, Int.ofNat 394019686872, Int.negSucc 365644365814, Int.ofNat 385763051895, Int.negSucc 354404517675, Int.ofNat 363925426502, Int.negSucc 327614605158, Int.ofNat 319066801187,
    Int.negSucc 275279850323, Int.ofNat 240821018995, Int.negSucc 188767973071, Int.ofNat 124000465263, Int.negSucc 67820330582, Int.negSucc 22727536856, Int.ofNat 71160808174, Int.negSucc 169325634296,
    Int.ofNat 191128919095, Int.negSucc 266279769217, Int.ofNat 243689182731, Int.negSucc 265027317133, Int.ofNat 197028322730, Int.negSucc 155389097187, Int.ofNat 70849792098, Int.ofNat 5574121239,
    Int.negSucc 56472392888, Int.ofNat 115554851300, Int.negSucc 100127058013, Int.ofNat 109845957247, Int.negSucc 51150239682, Int.ofNat 30212023011, Int.ofNat 11287069740, Int.negSucc 23781222651,
    Int.ofNat 20905609503, Int.negSucc 19254687015, Int.ofNat 1588359488, Int.negSucc 3168299690, Int.negSucc 3652922898, Int.ofNat 83104632, Int.negSucc 1021041565, Int.ofNat 2309318,
    Int.negSucc 99801075, Int.negSucc 4957036, Int.negSucc 5699866, Int.negSucc 569468, Int.negSucc 115678, Int.negSucc 127000, Int.ofNat 60723, Int.negSucc 127151,
    Int.ofNat 90722, Int.ofNat 101116, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r2_e0_M : List (List Int) := c2_LL_2_r2_e0_p0 ++ c2_LL_2_r2_e0_p1 ++ c2_LL_2_r2_e0_p2 ++ c2_LL_2_r2_e0_p3 ++ c2_LL_2_r2_e0_p4 ++ c2_LL_2_r2_e0_p5 ++ c2_LL_2_r2_e0_p6
private def c2_LL_2_r2_e0 : List (List Int) × Nat := (c2_LL_2_r2_e0_M, 3864817810771470)
private def c2_LL_2_r2 : List (List (List Int) × Nat) := [c2_LL_2_r2_e0]

private def c2_LL_2_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 1257176890917210668, Int.ofNat 1199868423777996453, Int.negSucc 9076233035040340627, Int.ofNat 14450968171315263693, Int.negSucc 13332645584339995045, Int.ofNat 7281633306075906211, Int.negSucc 955348442564842988, Int.negSucc 2275668284272501656,
    Int.ofNat 2291060664573810948, Int.negSucc 943060677226250661, Int.negSucc 131531547669295910, Int.ofNat 462819964073087549, Int.negSucc 349466726229541326, Int.ofNat 162602592270070593, Int.negSucc 52446274336707168, Int.ofNat 11991565825864031,
    Int.negSucc 1900249582949536, Int.ofNat 200132275640246, Int.negSucc 11399726351119, Int.negSucc 36874164056567, Int.ofNat 18720284418681, Int.ofNat 44460936630486, Int.negSucc 39948263019378, Int.negSucc 21622950331181,
    Int.ofNat 34840357159455, Int.ofNat 3052976068596, Int.negSucc 18793296925456, Int.ofNat 1695978555803, Int.ofNat 8439623243814, Int.negSucc 475608409839, Int.negSucc 4279948040295, Int.negSucc 104854943109,
    Int.ofNat 1922359814296, Int.negSucc 549769422132, Int.negSucc 149488138412, Int.ofNat 1063633999487, Int.negSucc 649279741230, Int.negSucc 985998015556, Int.ofNat 635691096432, Int.ofNat 630895792723,
    Int.negSucc 348627396450, Int.negSucc 306238074106, Int.ofNat 122828995068, Int.ofNat 105709997143, Int.negSucc 21775363103, Int.negSucc 8413675461, Int.negSucc 1409375871, Int.negSucc 28069715384,
    Int.negSucc 5506149128, Int.ofNat 34614364789, Int.ofNat 19369249533, Int.negSucc 26721535673, Int.negSucc 31093009390, Int.ofNat 9636554069, Int.ofNat 33091667945, Int.ofNat 11982789737,
    Int.negSucc 17286464771, Int.negSucc 22946995213, Int.negSucc 9680295660, Int.ofNat 6084980987, Int.ofNat 12583194834, Int.ofNat 9206305274, Int.ofNat 3226459073, Int.negSucc 887432418,
    Int.negSucc 2402068204, Int.negSucc 2131365223, Int.negSucc 1370299789, Int.negSucc 716363674, Int.negSucc 315872610, Int.negSucc 123944963, Int.negSucc 42286379, Int.negSucc 13278769,
    Int.negSucc 3659550, Int.negSucc 939512, Int.negSucc 209696, Int.negSucc 42425, Int.negSucc 6762, Int.negSucc 657, Int.ofNat 96, Int.ofNat 81
],
  [
    Int.ofNat 8752667507172596269, Int.negSucc 21667477419995118920, Int.ofNat 29494937305457400738, Int.negSucc 31860189038600856019, Int.ofNat 24328449263986775219, Int.negSucc 10915614894881949438, Int.negSucc 521220362913318952, Int.ofNat 5294334497914909232,
    Int.negSucc 4353288579571056362, Int.ofNat 1483948057829380012, Int.ofNat 478214928215201854, Int.negSucc 958396068780431292, Int.ofNat 662277510594989953, Int.negSucc 290800767043078274, Int.ofNat 88500889476837471, Int.negSucc 18794490835939942,
    Int.ofNat 2652407143795843, Int.negSucc 222546319140708, Int.negSucc 687192860200, Int.ofNat 79538696611010, Int.negSucc 35664177952068, Int.negSucc 91019843206259, Int.ofNat 73427601171982, Int.ofNat 46459048479112,
    Int.negSucc 65385204981728, Int.negSucc 12618680266927, Int.ofNat 40948551304615, Int.negSucc 985337312644, Int.negSucc 18883003209651, Int.ofNat 3847281303016, Int.ofNat 5496378195186, Int.negSucc 1642098904467,
    Int.negSucc 1138891194259, Int.negSucc 1382885161745, Int.ofNat 1212559281083, Int.ofNat 2676918428342, Int.negSucc 1581189394542, Int.negSucc 2301670725600, Int.ofNat 1202826077275, Int.ofNat 1373466199265,
    Int.negSucc 588477158034, Int.negSucc 614080364016, Int.ofNat 174655968952, Int.ofNat 178874444799, Int.negSucc 8545283775, Int.ofNat 16999450942, Int.negSucc 18318620949, Int.negSucc 82404321889,
    Int.negSucc 3047838345, Int.ofNat 87986892739, Int.ofNat 31939369045, Int.negSucc 65531156756, Int.negSucc 54767677367, Int.ofNat 24764061590, Int.ofNat 59869705131, Int.ofNat 23856518393,
    Int.negSucc 31669461460, Int.negSucc 47968199015, Int.negSucc 19222589916, Int.ofNat 13381162847, Int.ofNat 24495447515, Int.ofNat 18468856145, Int.ofNat 6514570723, Int.negSucc 1974522563,
    Int.negSucc 4734166120, Int.negSucc 4274982324, Int.negSucc 2734123794, Int.negSucc 1416735546, Int.negSucc 632906870, Int.negSucc 243221812, Int.negSucc 84861585, Int.negSucc 25917700,
    Int.negSucc 7344950, Int.negSucc 1825883, Int.negSucc 420361, Int.negSucc 82089, Int.negSucc 13476, Int.negSucc 1254, Int.ofNat 203, Int.ofNat 158
],
  [
    Int.negSucc 26030872269258677174, Int.ofNat 49560115063529933239, Int.negSucc 41596277436223685593, Int.ofNat 28295219347849879985, Int.negSucc 12608336664200858058, Int.negSucc 327520095318286068, Int.ofNat 6678386775918736203, Int.negSucc 6573758661058257983,
    Int.ofNat 3296372817364676842, Int.negSucc 274100083334864638, Int.negSucc 1032708048920421722, Int.ofNat 998730430135272100, Int.negSucc 537631340202354323, Int.ofNat 191236404076912472, Int.negSucc 44518648294650780, Int.ofNat 5797197373488162,
    Int.negSucc 5076907521195, Int.negSucc 134081824396500, Int.ofNat 37099597903154, Int.negSucc 80600643466995, Int.ofNat 12251204786930, Int.ofNat 104899047219268, Int.negSucc 61390818889024, Int.negSucc 61819937734757,
    Int.ofNat 62701243056758, Int.ofNat 18903344966892, Int.negSucc 36587336891907, Int.negSucc 3057263235322, Int.ofNat 17379546886294, Int.ofNat 1607331641627, Int.negSucc 8950571658871, Int.negSucc 1037940676157,
    Int.ofNat 3888727642452, Int.negSucc 831460151656, Int.negSucc 155070384562, Int.ofNat 1996184737672, Int.negSucc 1461279323509, Int.negSucc 1890966591429, Int.ofNat 1379710777948, Int.ofNat 1220407752503,
    Int.negSucc 749775427723, Int.negSucc 598248014774, Int.ofNat 263801168116, Int.ofNat 209624789889, Int.negSucc 45721240808, Int.negSucc 18166876452, Int.negSucc 6286044476, Int.negSucc 55315279454,
    Int.negSucc 6524500986, Int.ofNat 69641456466, Int.ofNat 35051213106, Int.negSucc 54864435561, Int.negSucc 60111513835, Int.ofNat 21176983806, Int.ofNat 66062825563, Int.ofNat 22468814606,
    Int.negSucc 35890605701, Int.negSucc 45724141217, Int.negSucc 18246198711, Int.ofNat 12897234753, Int.ofNat 25231935302, Int.ofNat 18129851827, Int.ofNat 6119058758, Int.negSucc 1953284187,
    Int.negSucc 4837152876, Int.negSucc 4232937403, Int.negSucc 2696864873, Int.negSucc 1401479893, Int.negSucc 614654191, Int.negSucc 239934593, Int.negSucc 81525960, Int.negSucc 25462050,
    Int.negSucc 6992641, Int.negSucc 1783827, Int.negSucc 396509, Int.negSucc 79411, Int.negSucc 12496, Int.negSucc 1136, Int.ofNat 209, Int.ofNat 161
],
  [
    Int.ofNat 21962256026169122350, Int.negSucc 37431454329088052988, Int.ofNat 21041405098080325194, Int.negSucc 2265531271797381083, Int.negSucc 11195559822868481352, Int.ofNat 15547205876659905610, Int.negSucc 12233423306831727088, Int.ofNat 5867322036762138463,
    Int.negSucc 705168101141838804, Int.negSucc 1571100168716622859, Int.ofNat 1629709035838072779, Int.negSucc 896465650210055368, Int.ofNat 299101891823671717, Int.negSucc 43036749985764127, Int.negSucc 11609983766945579, Int.ofNat 8294157719725875,
    Int.negSucc 2255129964185408, Int.ofNat 319242969258231, Int.negSucc 51672713310675, Int.ofNat 82467581472834, Int.ofNat 17350139701302, Int.negSucc 117517306261120, Int.ofNat 32187486983066, Int.ofNat 81219006674870,
    Int.negSucc 48315323381871, Int.negSucc 37330702690467, Int.ofNat 37415378014585, Int.ofNat 11460203454083, Int.negSucc 18883525585784, Int.negSucc 1435072525032, Int.ofNat 5622526541688, Int.ofNat 428644721082,
    Int.negSucc 1163541658945, Int.negSucc 2018581856810, Int.ofNat 1318151467291, Int.ofNat 2696040923450, Int.negSucc 1742398830917, Int.negSucc 2152349616518, Int.ofNat 1340132308818, Int.ofNat 1251043401005,
    Int.negSucc 672355705757, Int.negSucc 554144356295, Int.ofNat 214217991306, Int.ofNat 159075062528, Int.negSucc 21906019151, Int.ofNat 20967989560, Int.negSucc 17274050148, Int.negSucc 83243693830,
    Int.ofNat 274160381, Int.ofNat 90119617736, Int.ofNat 28156301485, Int.negSucc 69707600008, Int.negSucc 52455177349, Int.ofNat 30002129663, Int.ofNat 60061983837, Int.ofNat 19792187010,
    Int.negSucc 34004979363, Int.negSucc 47209395224, Int.negSucc 17304842388, Int.ofNat 14864642647, Int.ofNat 24691532735, Int.ofNat 17811637332, Int.ofNat 5876665464, Int.negSucc 2317827575,
    Int.negSucc 4808008397, Int.negSucc 4205992844, Int.negSucc 2649155883, Int.negSucc 1354749687, Int.negSucc 598753255, Int.negSucc 227997659, Int.negSucc 78716702, Int.negSucc 23863892,
    Int.negSucc 6684818, Int.negSucc 1650007, Int.negSucc 374147, Int.negSucc 72167, Int.negSucc 11415, Int.negSucc 936, Int.ofNat 236, Int.ofNat 154
],
  [
    Int.ofNat 5405089525413160889, Int.negSucc 15742868742115141966, Int.ofNat 26556653027894707133, Int.negSucc 34619411389544394502, Int.ofNat 33572724710319643692, Int.negSucc 23763286966006818853, Int.ofNat 10896294065615304255, Int.negSucc 1042316647876130960,
    Int.negSucc 3283501441588497208, Int.ofNat 3337662330059421318, Int.negSucc 1787065297793651978, Int.ofNat 497949841806756462, Int.ofNat 42729409805531024, Int.negSucc 114199521476922108, Int.ofNat 57012540957599105, Int.negSucc 15829252075632971,
    Int.ofNat 2538026562975353, Int.negSucc 154929612270541, Int.ofNat 38439542230735, Int.negSucc 70306211542942, Int.negSucc 71485105878919, Int.ofNat 130715908628944, Int.ofNat 8405034699434, Int.negSucc 105185077648513,
    Int.ofNat 29236546675246, Int.ofNat 53360736415920, Int.negSucc 26392509125877, Int.negSucc 21844608839951, Int.ofNat 15704479653874, Int.ofNat 9361895468458, Int.negSucc 8916400116484, Int.negSucc 3570135059810,
    Int.ofNat 3613927301294, Int.negSucc 17491502714, Int.ofNat 377164958946, Int.ofNat 1589964810228, Int.negSucc 1946756372939, Int.negSucc 1630257574555, Int.ofNat 1682534715195, Int.ofNat 1081819313226,
    Int.negSucc 891882049911, Int.negSucc 546967647274, Int.ofNat 311399871475, Int.ofNat 200260952375, Int.negSucc 50092777210, Int.negSucc 20847346795, Int.negSucc 17200074767, Int.negSucc 52987516329,
    Int.ofNat 7203708249, Int.ofNat 70633308582, Int.ofNat 23557985406, Int.negSucc 58876397059, Int.negSucc 53291699659, Int.ofNat 26811424868, Int.ofNat 65138177601, Int.ofNat 17838213551,
    Int.negSucc 39558646455, Int.negSucc 45001454572, Int.negSucc 14872264731, Int.ofNat 14997884352, Int.ofNat 25319526679, Int.ofNat 17239983006, Int.ofNat 5134367313, Int.negSucc 2462279287,
    Int.negSucc 4916940509, Int.negSucc 4136146912, Int.negSucc 2566129296, Int.negSucc 1309975884, Int.negSucc 565446726, Int.negSucc 217285204, Int.negSucc 72942163, Int.negSucc 22407958,
    Int.negSucc 6089804, Int.negSucc 1523554, Int.negSucc 334401, Int.negSucc 64867, Int.negSucc 9779, Int.negSucc 684, Int.ofNat 249, Int.ofNat 153
],
  [
    Int.negSucc 30281206434068067789, Int.ofNat 60837685453383109968, Int.negSucc 59136958927320526966, Int.ofNat 50851242322339249971, Int.negSucc 34900097093738370197, Int.ofNat 15891396709058800664, Int.negSucc 743816611385310946, Int.negSucc 6498758137082735810,
    Int.ofNat 6752587467651365090, Int.negSucc 3832647582896014447, Int.ofNat 1099136944286284103, Int.ofNat 194111233570015986, Int.negSucc 394082942848364494, Int.ofNat 220090860535693977, Int.negSucc 70675947132236488, Int.ofNat 13009749544340447,
    Int.negSucc 896872008689654, Int.negSucc 135851631219118, Int.negSucc 55814533856745, Int.ofNat 50511174047501, Int.ofNat 131343491636729, Int.negSucc 122899624934829, Int.negSucc 73155289583361, Int.ofNat 122112491769027,
    Int.ofNat 8300608482619, Int.negSucc 76055449188002, Int.ofNat 16511130479699, Int.ofNat 33872998566046, Int.negSucc 12556959439657, Int.negSucc 11744543062100, Int.ofNat 3557264394331, Int.ofNat 4544048804336,
    Int.negSucc 486592423109, Int.negSucc 3172563398457, Int.ofNat 1299637509817, Int.ofNat 2595383500728, Int.negSucc 1973529920483, Int.negSucc 1755990586901, Int.ofNat 1573286541938, Int.ofNat 956373895291,
    Int.negSucc 824106841495, Int.negSucc 415435528646, Int.ofNat 289537903087, Int.ofNat 115422359010, Int.negSucc 48938020062, Int.ofNat 27509069908, Int.negSucc 14384459301, Int.negSucc 82228577462,
    Int.ofNat 6646591722, Int.ofNat 91934615987, Int.ofNat 20305469911, Int.negSucc 76391155823, Int.negSucc 47200788276, Int.ofNat 39786249142, Int.ofNat 59777632875, Int.ofNat 11484278125,
    Int.negSucc 38340536914, Int.negSucc 45180640070, Int.negSucc 13365935501, Int.ofNat 17593683002, Int.ofNat 24889016069, Int.ofNat 16430103999, Int.ofNat 4623127212, Int.negSucc 2945751314,
    Int.negSucc 4917996837, Int.negSucc 4055525471, Int.negSucc 2479386286, Int.negSucc 1235742979, Int.negSucc 534476050, Int.negSucc 199884788, Int.negSucc 67548303, Int.negSucc 20181004,
    Int.negSucc 5520296, Int.negSucc 1343178, Int.negSucc 295050, Int.negSucc 55397, Int.negSucc 8035, Int.negSucc 434, Int.ofNat 278, Int.ofNat 144
],
  [
    Int.ofNat 30657565542580607882, Int.negSucc 58219862948487497188, Int.ofNat 48460873689020100500, Int.negSucc 32246389634091775458, Int.ofNat 12979586878922040312, Int.ofNat 3274200393595353530, Int.negSucc 11622982316907304414, Int.ofNat 11672197519198550717,
    Int.negSucc 7099181978015827976, Int.ofNat 2329054776593707326, Int.ofNat 307648337161955500, Int.negSucc 908075696519709672, Int.ofNat 595866717139486589, Int.negSucc 224766257555843884, Int.ofNat 48408800198300459, Int.negSucc 3528116729753560,
    Int.negSucc 810896371474781, Int.ofNat 155905210957607, Int.ofNat 118806197986945, Int.ofNat 3396206863017, Int.negSucc 207348379483261, Int.ofNat 89082881322392, Int.ofNat 148400981329077, Int.negSucc 122112044293830,
    Int.negSucc 57103143670447, Int.ofNat 87380521496619, Int.ofNat 11202301899650, Int.negSucc 46039536291797, Int.ofNat 2946280049044, Int.ofNat 20458355788038, Int.negSucc 4886622648667, Int.negSucc 7255608776978,
    Int.ofNat 1823173610910, Int.ofNat 1167007995614, Int.ofNat 1555386279182, Int.ofNat 930314559308, Int.negSucc 2709206163377, Int.negSucc 1157190332848, Int.ofNat 2091759891457, Int.ofNat 809627008789,
    Int.negSucc 1068061349801, Int.negSucc 434659054637, Int.ofNat 365290272192, Int.ofNat 171464039963, Int.negSucc 50124517938, Int.negSucc 20588438880, Int.negSucc 36499369805, Int.negSucc 49760129395,
    Int.ofNat 30327977646, Int.ofNat 71492108302, Int.ofNat 3439142024, Int.negSucc 64655323682, Int.negSucc 40197475356, Int.ofNat 35841648006, Int.ofNat 61779353377, Int.ofNat 9731586237,
    Int.negSucc 44660740931, Int.negSucc 43102021066, Int.negSucc 9213862046, Int.ofNat 18202828465, Int.ofNat 25117790378, Int.ofNat 15635437466, Int.ofNat 3559487521, Int.negSucc 3221667735,
    Int.negSucc 4989455943, Int.negSucc 3953012793, Int.negSucc 2351092711, Int.negSucc 1165228724, Int.negSucc 490117737, Int.negSucc 183382419, Int.negSucc 60355499, Int.negSucc 18024296,
    Int.negSucc 4814324, Int.negSucc 1164387, Int.negSucc 249948, Int.negSucc 45691, Int.negSucc 6286, Int.negSucc 146, Int.ofNat 284, Int.ofNat 138
],
  [
    Int.negSucc 11126158998283064066, Int.ofNat 19036693650030092778, Int.negSucc 10106909250148614274, Int.negSucc 1995632878565967150, Int.ofNat 12894227672831259607, Int.negSucc 18264663138822006938, Int.ofNat 16646353186913336791, Int.negSucc 10405812491530697600,
    Int.ofNat 3726073381392818573, Int.ofNat 424183316434606254, Int.negSucc 1650864495262303100, Int.ofNat 1240559418378675141, Int.negSucc 539963201798172351, Int.ofNat 135382409251247224, Int.negSucc 10619167671707975, Int.negSucc 3652824167821586,
    Int.ofNat 777410230931726, Int.ofNat 134028127056481, Int.negSucc 154076290034936, Int.negSucc 103951767533066, Int.ofNat 262514941505386, Int.negSucc 1635626161324, Int.negSucc 235801964053829, Int.ofNat 90660967860745,
    Int.ofNat 122714307024356, Int.negSucc 89636025989542, Int.negSucc 40092396449779, Int.ofNat 51621092216720, Int.ofNat 10308921523967, Int.negSucc 22509052469543, Int.negSucc 4767292556465, Int.ofNat 9222849829480,
    Int.ofNat 2182032160929, Int.negSucc 4197353551041, Int.ofNat 751267176128, Int.ofNat 2028038985386, Int.negSucc 2100469868813, Int.negSucc 937327335809, Int.ofNat 1811881874103, Int.ofNat 415532296586,
    Int.negSucc 1002858545100, Int.negSucc 174377283911, Int.ofNat 387225912200, Int.ofNat 45107475526, Int.negSucc 87452199978, Int.ofNat 32441057103, Int.negSucc 9066738679, Int.negSucc 73713078519,
    Int.ofNat 15718539777, Int.ofNat 88349564499, Int.ofNat 7897611069, Int.negSucc 81896177326, Int.negSucc 37829850624, Int.ofNat 52298506868, Int.ofNat 57655377165, Int.negSucc 1091882548,
    Int.negSucc 43890137508, Int.negSucc 40974344491, Int.negSucc 7296213374, Int.ofNat 21055541824, Int.ofNat 24713651487, Int.ofNat 14231835187, Int.ofNat 2818923815, Int.negSucc 3742031127,
    Int.negSucc 4994833154, Int.negSucc 3804459823, Int.negSucc 2227852895, Int.negSucc 1069945873, Int.negSucc 447799791, Int.negSucc 163120229, Int.negSucc 53330367, Int.negSucc 15594241,
    Int.negSucc 4110072, Int.negSucc 978351, Int.negSucc 204071, Int.negSucc 36523, Int.negSucc 4440, Int.ofNat 57, Int.ofNat 298, Int.ofNat 126
]
]

private def c2_LL_2_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 7554859738925592472, Int.ofNat 16473111845500054523, Int.negSucc 19764798816546747582, Int.ofNat 22801372677929671704, Int.negSucc 22952060873550757831, Int.ofNat 18831091868178139900, Int.negSucc 11536353647481542047, Int.ofNat 4044503766545546284,
    Int.ofNat 917863702079995277, Int.negSucc 2592370726887141820, Int.ofNat 2092185421709089315, Int.negSucc 1015587313364668698, Int.ofNat 289674569572619914, Int.negSucc 24868368709413718, Int.negSucc 12083062349520830, Int.ofNat 2806066340557900,
    Int.ofNat 559504392815112, Int.negSucc 278879213225324, Int.ofNat 68935499876840, Int.ofNat 247435830810508, Int.negSucc 276171704188378, Int.negSucc 137313900327876, Int.ofNat 296611206894793, Int.negSucc 10634018488684,
    Int.negSucc 187971555622603, Int.ofNat 62524042300454, Int.ofNat 85611854087129, Int.negSucc 50382799033696, Int.negSucc 29225018667826, Int.ofNat 25713409121963, Int.ofNat 7280780821032, Int.negSucc 9058810478347,
    Int.negSucc 2884467947539, Int.ofNat 1804372192529, Int.ofNat 3533746998457, Int.ofNat 236605972583, Int.negSucc 3531167743668, Int.negSucc 481160496981, Int.ofNat 2396768868958, Int.ofNat 367980670060,
    Int.negSucc 1162827320225, Int.negSucc 229682329413, Int.ofNat 381566395187, Int.ofNat 105162671166, Int.negSucc 35737468514, Int.negSucc 10071327606, Int.negSucc 63449515158, Int.negSucc 46947565255,
    Int.ofNat 60896911522, Int.ofNat 71056514734, Int.negSucc 25007061025, Int.negSucc 70601337090, Int.negSucc 19259906624, Int.ofNat 47362710393, Int.ofNat 53574323454, Int.negSucc 2138881978,
    Int.negSucc 49525921267, Int.negSucc 39062951951, Int.negSucc 1442836962, Int.ofNat 21990752372, Int.ofNat 24169378158, Int.ofNat 13195192578, Int.ofNat 1523748069, Int.negSucc 4096098607,
    Int.negSucc 4977559545, Int.negSucc 3660576007, Int.negSucc 2059974102, Int.negSucc 979603447, Int.negSucc 397914045, Int.negSucc 143269201, Int.negSucc 45902027, Int.negSucc 13153760,
    Int.negSucc 3429732, Int.negSucc 788531, Int.negSucc 163519, Int.negSucc 27026, Int.negSucc 3034, Int.ofNat 280, Int.ofNat 289, Int.ofNat 115
],
  [
    Int.ofNat 12476475238082226624, Int.negSucc 24679542713712439533, Int.ofNat 23498957415563331335, Int.negSucc 20602907515639697294, Int.ofNat 15489198212979051510, Int.negSucc 8770730989581712274, Int.ofNat 2238693012329993338, Int.ofNat 2159920877255267775,
    Int.negSucc 3634959247840800907, Int.ofNat 2935305288441134991, Int.negSucc 1526470846472769772, Int.ofNat 479235589001503247, Int.negSucc 43320350303578400, Int.negSucc 29111978252142975, Int.ofNat 8076874514351293, Int.ofNat 2157163968324398,
    Int.negSucc 908202796781956, Int.negSucc 19660340657315, Int.ofNat 79625298563236, Int.negSucc 379908099235558, Int.ofNat 188895729609753, Int.ofNat 327863287221956, Int.negSucc 307016803224766, Int.negSucc 116910416039506,
    Int.ofNat 235942743309868, Int.negSucc 5363128131666, Int.negSucc 120987289513018, Int.ofNat 28885690256687, Int.ofNat 51054684715245, Int.negSucc 19553936461497, Int.negSucc 21019981446454, Int.ofNat 9419880865920,
    Int.ofNat 7428655711716, Int.negSucc 3344434578103, Int.negSucc 543491800820, Int.ofNat 416186002147, Int.negSucc 1952177626112, Int.ofNat 463008773488, Int.ofNat 1921594693911, Int.negSucc 397303626681,
    Int.negSucc 1131053186632, Int.ofNat 163086239219, Int.ofNat 474057254964, Int.negSucc 42167980010, Int.negSucc 127137078937, Int.ofNat 26832931341, Int.negSucc 3177700990, Int.negSucc 49550546682,
    Int.ofNat 27533201276, Int.ofNat 72049212656, Int.negSucc 9584088228, Int.negSucc 80315661576, Int.negSucc 22866562961, Int.ofNat 63955169715, Int.ofNat 51677876202, Int.negSucc 17170055979,
    Int.negSucc 49232303625, Int.negSucc 33569355648, Int.ofNat 823497002, Int.ofNat 24429806482, Int.ofNat 23660359074, Int.ofNat 11177341767, Int.ofNat 605230709, Int.negSucc 4540525817,
    Int.negSucc 4951336876, Int.negSucc 3437509679, Int.negSucc 1904792159, Int.negSucc 872901611, Int.negSucc 349298159, Int.negSucc 123017148, Int.negSucc 38409626, Int.negSucc 10921503,
    Int.negSucc 2731020, Int.negSucc 630482, Int.negSucc 121520, Int.negSucc 19959, Int.negSucc 1571, Int.ofNat 388, Int.ofNat 279, Int.ofNat 101
],
  [
    Int.negSucc 6903583020427092078, Int.ofNat 13063862232362429224, Int.negSucc 10838576578391321863, Int.ofNat 7272505173379778518, Int.negSucc 2914581515618767842, Int.negSucc 1181860565863369008, Int.ofNat 3838040186592075605, Int.negSucc 4457944052922873547,
    Int.ofNat 3440861663542346685, Int.negSucc 1847366470995451710, Int.ofNat 615470462945655430, Int.negSucc 52997211556894266, Int.negSucc 52671870251113818, Int.ofNat 16677466849692768, Int.ofNat 5393214575453833, Int.negSucc 3094108856586810,
    Int.negSucc 465061452364937, Int.ofNat 253885648775768, Int.negSucc 160225659695309, Int.ofNat 453758156302928, Int.ofNat 16670795037577, Int.negSucc 512034001842727, Int.ofNat 205963416077535, Int.ofNat 285525023138722,
    Int.negSucc 233384187549681, Int.negSucc 87917513967850, Int.ofNat 149281373863619, Int.ofNat 6299330074408, Int.negSucc 68246596505255, Int.ofNat 6716704658919, Int.ofNat 25077890913421, Int.negSucc 2374240540538,
    Int.negSucc 9743618865330, Int.negSucc 102909522935, Int.ofNat 5611795453726, Int.ofNat 32994343028, Int.negSucc 3806019363411, Int.ofNat 286970406927, Int.ofNat 2217078790403, Int.negSucc 240815512562,
    Int.negSucc 999126237125, Int.ofNat 88021474868, Int.ofNat 301672500323, Int.negSucc 15307696200, Int.ofNat 1296754129, Int.ofNat 18772563776, Int.negSucc 91555258145, Int.negSucc 46056181997,
    Int.ofNat 91624461549, Int.ofNat 67509913456, Int.negSucc 57830435828, Int.negSucc 73997434536, Int.ofNat 9400971969, Int.ofNat 59390651361, Int.ofNat 38111761388, Int.negSucc 17529863299,
    Int.negSucc 51727710266, Int.negSucc 31781281207, Int.ofNat 7805858721, Int.ofNat 25525879690, Int.ofNat 21987777810, Int.ofNat 9871477896, Int.negSucc 749941309, Int.negSucc 4901966284,
    Int.negSucc 4801074266, Int.negSucc 3244625455, Int.negSucc 1710112284, Int.negSucc 770836360, Int.negSucc 300045319, Int.negSucc 102604611, Int.negSucc 31797561, Int.negSucc 8613932,
    Int.negSucc 2177302, Int.negSucc 465736, Int.negSucc 91534, Int.negSucc 12618, Int.negSucc 711, Int.ofNat 491, Int.ofNat 256, Int.ofNat 86
],
  [
    Int.ofNat 346197576269821095, Int.negSucc 247753498292304329, Int.negSucc 973187854705704309, Int.ofNat 2621250678851481103, Int.negSucc 4133433875755624138, Int.ofNat 4897180868285159144, Int.negSucc 4567651392236742568, Int.ofNat 3325485577450348737,
    Int.negSucc 1793028622967080074, Int.ofNat 611257033036183244, Int.negSucc 40805461878628093, Int.negSucc 72841939698173979, Int.ofNat 23996166557095965, Int.ofNat 10103242468418362, Int.negSucc 7066130625290255, Int.negSucc 1030771154202389,
    Int.ofNat 1329697116344009, Int.ofNat 109681766878498, Int.ofNat 270820653367210, Int.negSucc 437808085231458, Int.negSucc 352023902013307, Int.ofNat 612817606296968, Int.ofNat 20674607988140, Int.negSucc 434336730172232,
    Int.ofNat 147376641699047, Int.ofNat 199233664655167, Int.negSucc 134257738844443, Int.negSucc 65443545526658, Int.ofNat 76400337791393, Int.ofNat 14959044977817, Int.negSucc 34424086824666, Int.negSucc 2279124888045,
    Int.ofNat 11877497805802, Int.ofNat 1748676755827, Int.negSucc 1692719457042, Int.negSucc 2662072356608, Int.negSucc 1589317148769, Int.ofNat 2323101065585, Int.ofNat 1767386237841, Int.negSucc 1321826376038,
    Int.negSucc 1092246125008, Int.ofNat 507569499442, Int.ofNat 487792706124, Int.negSucc 110388028441, Int.negSucc 143105616339, Int.negSucc 2670895852, Int.negSucc 3858567301, Int.negSucc 2342693030,
    Int.ofNat 43097841347, Int.ofNat 35984748888, Int.negSucc 32270709860, Int.negSucc 64502197699, Int.negSucc 1115218569, Int.ofNat 69138062652, Int.ofNat 39452892585, Int.negSucc 34424813327,
    Int.negSucc 52172657383, Int.negSucc 22336716499, Int.ofNat 10443285231, Int.ofNat 26635289445, Int.ofNat 21204990465, Int.ofNat 7377188625, Int.negSucc 1770286791, Int.negSucc 5147594699,
    Int.negSucc 4705089683, Int.negSucc 2955415007, Int.negSucc 1531494211, Int.negSucc 664434540, Int.negSucc 250848871, Int.negSucc 84872556, Int.negSucc 24933198, Int.negSucc 6852152,
    Int.negSucc 1595140, Int.negSucc 353011, Int.negSucc 60148, Int.negSucc 8252, Int.ofNat 145, Int.ofNat 507, Int.ofNat 225, Int.ofNat 73
],
  [
    Int.ofNat 2282053505860089423, Int.negSucc 4637617907836103356, Int.ofNat 4786486989318498207, Int.negSucc 4820651916993417130, Int.ofNat 4513518228119859993, Int.negSucc 3737175399305406453, Int.ofNat 2586868778899933889, Int.negSucc 1377670678291041703,
    Int.ofNat 464488001715727179, Int.negSucc 12411868069255244, Int.negSucc 76181355435013219, Int.ofNat 23111093729852549, Int.ofNat 15212803859744435, Int.negSucc 11011738697755168, Int.negSucc 1717519201187849, Int.ofNat 3295522842556125,
    Int.ofNat 35625234586213, Int.negSucc 461515012977396, Int.negSucc 616477995475675, Int.ofNat 202075691142500, Int.ofNat 753359370412150, Int.negSucc 502892334756930, Int.negSucc 366628941171614, Int.ofNat 497138118657792,
    Int.ofNat 31926160059873, Int.negSucc 289939207306772, Int.ofNat 73006633741137, Int.ofNat 121745054239612, Int.negSucc 58999840391607, Int.negSucc 44691887422623, Int.ofNat 28859444785451, Int.ofNat 17138488683003,
    Int.negSucc 12043223494263, Int.negSucc 5942805047248, Int.ofNat 5240262681843, Int.ofNat 724981111642, Int.negSucc 2443661350716, Int.ofNat 980616601957, Int.ofNat 1095255599765, Int.negSucc 938380804282,
    Int.negSucc 415126213932, Int.ofNat 491529790513, Int.ofNat 89235790252, Int.negSucc 186021638126, Int.ofNat 53613653597, Int.ofNat 66838534924, Int.negSucc 103472658751, Int.negSucc 46198197754,
    Int.ofNat 106935324857, Int.ofNat 57665873328, Int.negSucc 84732004017, Int.negSucc 70615828497, Int.ofNat 41576087141, Int.ofNat 68268408210, Int.ofNat 14502686788, Int.negSucc 34967139487,
    Int.negSucc 48487456494, Int.negSucc 20431579440, Int.ofNat 17210700137, Int.ofNat 27672561721, Int.ofNat 18243365986, Int.ofNat 5797158920, Int.negSucc 2943107638, Int.negSucc 5432640757,
    Int.negSucc 4403224214, Int.negSucc 2712846227, Int.negSucc 1329533453, Int.negSucc 560522135, Int.negSucc 207776526, Int.negSucc 66470681, Int.negSucc 19814547, Int.negSucc 4984142,
    Int.negSucc 1211467, Int.negSucc 233730, Int.negSucc 41890, Int.negSucc 3780, Int.ofNat 507, Int.ofNat 498, Int.ofNat 197, Int.ofNat 56
],
  [
    Int.negSucc 1882772047128511116, Int.ofNat 3688836278230914925, Int.negSucc 3442951596219136740, Int.ofNat 2997389733864178397, Int.negSucc 2350409463424022170, Int.ofNat 1574772100793151857, Int.negSucc 823711907071494571, Int.ofNat 267394715575936566,
    Int.ofNat 9104924952235560, Int.negSucc 57749795676136040, Int.ofNat 12927234106523463, Int.ofNat 17971605486814667, Int.negSucc 11733924211510362, Int.negSucc 3031949800747692, Int.ofNat 5377050565482805, Int.negSucc 303792514584962,
    Int.negSucc 1510799752552573, Int.negSucc 296453254931427, Int.ofNat 902171913173080, Int.ofNat 423318601125629, Int.negSucc 1021628848458296, Int.ofNat 87825322517150, Int.ofNat 708214807496352, Int.negSucc 365591710338327,
    Int.negSucc 280279592963231, Int.ofNat 309963452090949, Int.ofNat 46060205058220, Int.negSucc 166426432557318, Int.ofNat 18594498229019, Int.ofNat 67537515029746, Int.negSucc 17158534339544, Int.negSucc 24008590928736,
    Int.ofNat 6059014870530, Int.ofNat 10285031300168, Int.negSucc 69018186888, Int.negSucc 6178544534952, Int.negSucc 1474591950463, Int.ofNat 3780075254944, Int.ofNat 1273518883812, Int.negSucc 1860960756282,
    Int.negSucc 754176236022, Int.ofNat 649356168328, Int.ofNat 343378372119, Int.negSucc 97164109799, Int.negSucc 96232661817, Int.negSucc 65173568559, Int.negSucc 23814981840, Int.ofNat 65988000884,
    Int.ofNat 63901714359, Int.negSucc 20403063788, Int.negSucc 58819773465, Int.negSucc 29578703779, Int.ofNat 27130775502, Int.ofNat 61274021029, Int.ofNat 19030654596, Int.negSucc 48535307364,
    Int.negSucc 49879995996, Int.negSucc 7717375067, Int.ofNat 20263855790, Int.ofNat 26540161793, Int.ofNat 17000048212, Int.ofNat 3169918589, Int.negSucc 3951882222, Int.negSucc 5384055851,
    Int.negSucc 4207953395, Int.negSucc 2384210625, Int.negSucc 1141012165, Int.negSucc 465953340, Int.negSucc 163436948, Int.negSucc 52851956, Int.negSucc 14351512, Int.negSucc 3788693,
    Int.negSucc 800604, Int.negSucc 166463, Int.negSucc 22806, Int.negSucc 1702, Int.ofNat 811, Int.ofNat 459, Int.ofNat 156, Int.ofNat 46
],
  [
    Int.ofNat 840717283834966517, Int.negSucc 1611732958247412746, Int.ofNat 1409437869899549184, Int.negSucc 1099146476690586548, Int.ofNat 730892523681694500, Int.negSucc 378642262310159320, Int.ofNat 118140716754185588, Int.ofNat 10884054912791618,
    Int.negSucc 29417576839759137, Int.ofNat 1722671698829179, Int.ofNat 15171168186984788, Int.negSucc 7695220928785131, Int.negSucc 4840516265779064, Int.ofNat 6224999202768520, Int.negSucc 191123324125020, Int.negSucc 2574476840993342,
    Int.ofNat 299580430000342, Int.ofNat 1509823996448905, Int.negSucc 282479048052785, Int.negSucc 1283524660376335, Int.ofNat 800386607586516, Int.ofNat 588668508829730, Int.negSucc 842692025789587, Int.ofNat 17314164350504,
    Int.ofNat 492912465072137, Int.negSucc 199843299430785, Int.negSucc 189654829702508, Int.ofNat 154706048267715, Int.ofNat 50402031596991, Int.negSucc 81204506406008, Int.negSucc 8456485908232, Int.ofNat 34839449493507,
    Int.ofNat 844524446380, Int.negSucc 11317769133004, Int.negSucc 1005333116071, Int.ofNat 1264276231465, Int.ofNat 1392520880201, Int.ofNat 1615578578414, Int.negSucc 1044652720567, Int.negSucc 1553142106816,
    Int.ofNat 518640234262, Int.ofNat 859834501140, Int.negSucc 192643914047, Int.negSucc 351487370218, Int.ofNat 80134550914, Int.ofNat 113472276162, Int.negSucc 70628028718, Int.negSucc 39156092382,
    Int.ofNat 84736240939, Int.ofNat 35963044227, Int.negSucc 88974094012, Int.negSucc 54702132452, Int.ofNat 67169799820, Int.ofNat 68373787633, Int.negSucc 14573623780, Int.negSucc 50995566985,
    Int.negSucc 37720435513, Int.negSucc 5144014767, Int.ofNat 24782389386, Int.ofNat 27185757478, Int.ofNat 12984760977, Int.ofNat 1375277547, Int.negSucc 4685438638, Int.negSucc 5508025299,
    Int.negSucc 3776679674, Int.negSucc 2103315600, Int.negSucc 954391756, Int.negSucc 370564840, Int.negSucc 130218077, Int.negSucc 38277109, Int.negSucc 10921410, Int.negSucc 2493424,
    Int.negSucc 575923, Int.negSucc 94873, Int.negSucc 13879, Int.ofNat 296, Int.ofNat 859, Int.ofNat 383, Int.ofNat 130, Int.ofNat 32
],
  [
    Int.negSucc 242237115404510553, Int.ofNat 454110838541092466, Int.negSucc 370183131324410396, Int.ofNat 253326093652532675, Int.negSucc 133745854272334191, Int.ofNat 42057678261444225, Int.ofNat 4077177697200492, Int.negSucc 9670363288526655,
    Int.negSucc 1883856896566605, Int.ofNat 7526651806069949, Int.negSucc 1686447061355160, Int.negSucc 5413822273444353, Int.ofNat 4716115790892841, Int.ofNat 890742410169286, Int.negSucc 3238934827471107, Int.ofNat 546630668661566,
    Int.ofNat 2059781531875555, Int.negSucc 1078100039774733, Int.negSucc 1279769677566137, Int.ofNat 1548780831329360, Int.ofNat 134192824106798, Int.negSucc 1188881027221213, Int.ofNat 547399730230048, Int.ofNat 469542442117259,
    Int.negSucc 539211731624163, Int.negSucc 33029729599527, Int.ofNat 293397114644109, Int.negSucc 78229484454233, Int.negSucc 116917764797476, Int.ofNat 58811714930333, Int.ofNat 41560931920503, Int.negSucc 28221624454076,
    Int.negSucc 15604820965451, Int.ofNat 12590775382111, Int.ofNat 5916806153544, Int.negSucc 6172098946742, Int.negSucc 1844858273521, Int.ofNat 3048349116319, Int.ofNat 381236614325, Int.negSucc 1268839123377,
    Int.negSucc 29981378850, Int.ofNat 342061044847, Int.negSucc 20648385673, Int.ofNat 40774751762, Int.ofNat 44480104287, Int.negSucc 142750121680, Int.negSucc 72213670458, Int.ofNat 130925989113,
    Int.ofNat 87977762299, Int.negSucc 81931109750, Int.negSucc 83979390071, Int.ofNat 20655933412, Int.ofNat 58005745496, Int.ofNat 36199720758, Int.negSucc 9453261872, Int.negSucc 53854697741,
    Int.negSucc 39618651427, Int.ofNat 8210298767, Int.ofNat 28141080783, Int.ofNat 23363743712, Int.ofNat 11131984597, Int.negSucc 875022322, Int.negSucc 5530474383, Int.negSucc 5141075589,
    Int.negSucc 3474048119, Int.negSucc 1776239506, Int.negSucc 773572819, Int.negSucc 296306041, Int.negSucc 94796389, Int.negSucc 29183569, Int.negSucc 7165870, Int.negSucc 1803452,
    Int.negSucc 332744, Int.negSucc 61974, Int.negSucc 4807, Int.ofNat 946, Int.ofNat 817, Int.ofNat 329, Int.ofNat 92, Int.ofNat 25
]
]

private def c2_LL_2_r3_e0_p2 : List (List Int) := [
  [
    Int.ofNat 46349098377207090, Int.negSucc 84306997818808975, Int.ofNat 62203576015714805, Int.negSucc 34447192478571364, Int.ofNat 10793949702041213, Int.ofNat 1951164512536132, Int.negSucc 3616124831371457, Int.ofNat 287080888461265,
    Int.ofNat 1077987475547275, Int.ofNat 1203140073406984, Int.negSucc 3163169588258075, Int.ofNat 1352852990568248, Int.ofNat 2195768452485706, Int.negSucc 2839131596788505, Int.negSucc 139350533530232, Int.ofNat 2652340679305217,
    Int.negSucc 1577237132442259, Int.negSucc 1296740546105304, Int.ofNat 2217049287071842, Int.negSucc 477373545839123, Int.negSucc 1328638991835096, Int.ofNat 1163055252095839, Int.ofNat 186630734712426, Int.negSucc 818816727603558,
    Int.ofNat 299169529707012, Int.ofNat 321084550588570, Int.negSucc 287532299195887, Int.negSucc 61057524804697, Int.ofNat 154693651030438, Int.negSucc 11427036654190, Int.negSucc 63308018950176, Int.ofNat 13448002000611,
    Int.ofNat 24163190133436, Int.negSucc 3917516681855, Int.negSucc 11009963324843, Int.negSucc 1399727324786, Int.ofNat 5987623301016, Int.ofNat 2453636106107, Int.negSucc 3054169944322, Int.negSucc 1792870905824,
    Int.ofNat 1223022841967, Int.ofNat 945242648104, Int.negSucc 318325847136, Int.negSucc 382724467037, Int.ofNat 10059908169, Int.ofNat 106004075258, Int.ofNat 29828246455, Int.negSucc 6587731045,
    Int.ofNat 10052592876, Int.negSucc 4744599448, Int.negSucc 54559569529, Int.negSucc 20591028685, Int.ofNat 71846513647, Int.ofNat 53032830834, Int.negSucc 41509564831, Int.negSucc 59922627252,
    Int.negSucc 19604813600, Int.ofNat 12203617346, Int.ofNat 28331753330, Int.ofNat 23150061859, Int.ofNat 6796882999, Int.negSucc 2716042830, Int.negSucc 5651036626, Int.negSucc 5041216882,
    Int.negSucc 2977794272, Int.negSucc 1482096753, Int.negSucc 621759960, Int.negSucc 218201978, Int.negSucc 72480694, Int.negSucc 19149192, Int.negSucc 5203197, Int.negSucc 1044562,
    Int.negSucc 223717, Int.negSucc 27396, Int.negSucc 1554, Int.ofNat 1401, Int.ofNat 737, Int.ofNat 239, Int.ofNat 73, Int.ofNat 15
],
  [
    Int.negSucc 4931551548584704, Int.ofNat 8351718339149247, Int.negSucc 4633706268474858, Int.ofNat 679553239389426, Int.ofNat 1606283050716384, Int.negSucc 1625512460157189, Int.ofNat 420352064613358, Int.ofNat 404528579357850,
    Int.negSucc 338019028319305, Int.ofNat 342190943522063, Int.negSucc 1214261038258172, Int.ofNat 1968815318485570, Int.negSucc 903488295244751, Int.negSucc 1665721514840322, Int.ofNat 3033396975683047, Int.negSucc 1364323061680405,
    Int.negSucc 1680939077562284, Int.ofNat 2772532279223948, Int.negSucc 962321834913966, Int.negSucc 1387961110470843, Int.ofNat 1741219600787727, Int.negSucc 261149578247637, Int.negSucc 958009170460654, Int.ofNat 727438510112582,
    Int.ofNat 168794175625593, Int.negSucc 486653869362624, Int.ofNat 117074128381664, Int.ofNat 203216786457637, Int.negSucc 122555988161547, Int.negSucc 62252880187647, Int.ofNat 69892761820777, Int.ofNat 15321113813596,
    Int.negSucc 30293493524234, Int.negSucc 3798593103123, Int.ofNat 9454441611323, Int.ofNat 1643209485532, Int.negSucc 1034587049667, Int.negSucc 1101739674642, Int.negSucc 1099542334514, Int.ofNat 687690328514,
    Int.ofNat 993149332742, Int.negSucc 379256024317, Int.negSucc 532905715933, Int.ofNat 223043399736, Int.ofNat 244987405914, Int.negSucc 164118611788, Int.negSucc 130987231632, Int.ofNat 138921328791,
    Int.ofNat 101230865633, Int.negSucc 112770545546, Int.negSucc 95057328409, Int.ofNat 67656502429, Int.ofNat 81583236182, Int.negSucc 2638179749, Int.negSucc 41424814274, Int.negSucc 45835540798,
    Int.negSucc 20322557102, Int.ofNat 21802278737, Int.ofNat 31457885563, Int.ofNat 17158419971, Int.ofNat 4335420839, Int.negSucc 4076965213, Int.negSucc 6165726469, Int.negSucc 4429549279,
    Int.negSucc 2591484344, Int.negSucc 1199623929, Int.negSucc 466730680, Int.negSucc 167465655, Int.negSucc 47774773, Int.negSucc 13955765, Int.negSucc 3011220, Int.negSucc 712666,
    Int.negSucc 106166, Int.negSucc 14823, Int.ofNat 1387, Int.ofNat 1411, Int.ofNat 564, Int.ofNat 195, Int.ofNat 45, Int.ofNat 11
],
  [
    Int.ofNat 989252219867970, Int.negSucc 1838045780854501, Int.ofNat 1553205113722963, Int.negSucc 1408847718648612, Int.ofNat 1562855447683978, Int.negSucc 1865219916071356, Int.ofNat 1970614859573626, Int.negSucc 1679095989281381,
    Int.ofNat 1109500898442678, Int.negSucc 433478190265113, Int.negSucc 482862360678854, Int.ofNat 1786395397310898, Int.negSucc 2876413445561481, Int.ofNat 2474036181025818, Int.negSucc 140449743949792, Int.negSucc 2531795453159235,
    Int.ofNat 3115182086690614, Int.negSucc 1038584238022736, Int.negSucc 1578086111719969, Int.ofNat 2221390588541417, Int.negSucc 691213791063916, Int.negSucc 995965338985261, Int.ofNat 1149608085175538, Int.negSucc 121471832361001,
    Int.negSucc 606967363279068, Int.ofNat 385449158994297, Int.ofNat 145926866830621, Int.negSucc 256576123286305, Int.ofNat 16260564488883, Int.ofNat 116329022255949, Int.negSucc 32657933122302, Int.negSucc 45942622072094,
    Int.ofNat 19956940669158, Int.ofNat 18164746669010, Int.negSucc 10555855048746, Int.negSucc 7324713371629, Int.ofNat 5410445593282, Int.ofNat 2906533172546, Int.negSucc 2402019025012, Int.negSucc 1138468516563,
    Int.ofNat 746558854322, Int.ofNat 432676273056, Int.negSucc 22214161976, Int.negSucc 124810265644, Int.negSucc 182219849662, Int.negSucc 16427843556, Int.ofNat 170467934497, Int.ofNat 68040140917,
    Int.negSucc 97008984710, Int.negSucc 65790264242, Int.ofNat 16718177308, Int.ofNat 31930390735, Int.ofNat 45173900145, Int.ofNat 18012503316, Int.negSucc 55313648914, Int.negSucc 55061567876,
    Int.ofNat 2159349585, Int.ofNat 27578242147, Int.ofNat 26404728031, Int.ofNat 15605768312, Int.ofNat 756305028, Int.negSucc 5673762987, Int.negSucc 5680689765, Int.negSucc 4095044881,
    Int.negSucc 2117772762, Int.negSucc 926618782, Int.negSucc 359855575, Int.negSucc 111514075, Int.negSucc 34958636, Int.negSucc 8074005, Int.negSucc 2072915, Int.negSucc 346851,
    Int.negSucc 63924, Int.negSucc 2377, Int.ofNat 2037, Int.ofNat 1198, Int.ofNat 473, Int.ofNat 122, Int.ofNat 35, Int.ofNat 5
],
  [
    Int.negSucc 769428068053271, Int.ofNat 1472428366060968, Int.negSucc 1283274573605642, Int.ofNat 982270296906409, Int.negSucc 550653430870879, Int.negSucc 54621421898718, Int.ofNat 836447580543303, Int.negSucc 1700023506958169,
    Int.ofNat 2464134549777354, Int.negSucc 2940610135287060, Int.ofNat 2925790550498640, Int.negSucc 2147009517762095, Int.ofNat 411409065916536, Int.ofNat 1865224143150499, Int.negSucc 3414677085251490, Int.ofNat 2914988266133541,
    Int.negSucc 463314637816210, Int.negSucc 2054695786942621, Int.ofNat 2575681756633526, Int.negSucc 923186452025484, Int.negSucc 1051244505355231, Int.ofNat 1506821265622776, Int.negSucc 446768973668108, Int.negSucc 637127253967260,
    Int.ofNat 666848600451148, Int.negSucc 11919693121100, Int.negSucc 361021571114355, Int.ofNat 165485695710193, Int.ofNat 117222923343517, Int.negSucc 115880368576937, Int.negSucc 22156568614194, Int.ofNat 55250528741706,
    Int.ofNat 2416652671713, Int.negSucc 24177103619785, Int.negSucc 2682928410472, Int.ofNat 11440631350165, Int.ofNat 3722437818527, Int.negSucc 5594531668247, Int.negSucc 3020749886524, Int.ofNat 2425750667034,
    Int.ofNat 1789128554324, Int.negSucc 818483992892, Int.negSucc 851766292770, Int.ofNat 183877614239, Int.ofNat 343282478184, Int.negSucc 26453944122, Int.negSucc 131332772841, Int.ofNat 35217458771,
    Int.ofNat 71420616399, Int.negSucc 71720697616, Int.negSucc 71464571002, Int.ofNat 81152882369, Int.ofNat 81541334765, Int.negSucc 40776196371, Int.negSucc 66131195551, Int.negSucc 24703453152,
    Int.ofNat 5276877979, Int.ofNat 29044307850, Int.ofNat 28181829084, Int.ofNat 9087807203, Int.negSucc 2025288818, Int.negSucc 5878609941, Int.negSucc 5743262057, Int.negSucc 3393446724,
    Int.negSucc 1703398019, Int.negSucc 718232898, Int.negSucc 243763522, Int.negSucc 81969433, Int.negSucc 20274484, Int.negSucc 5595510, Int.negSucc 1017138, Int.negSucc 218099,
    Int.negSucc 19980, Int.ofNat 899, Int.ofNat 2223, Int.ofNat 1042, Int.ofNat 304, Int.ofNat 95, Int.ofNat 18, Int.ofNat 4
],
  [
    Int.negSucc 1438879779309916, Int.ofNat 2922786900031113, Int.negSucc 3050623743941781, Int.ofNat 3227261401178582, Int.negSucc 3404248503801064, Int.ofNat 3498675091751708, Int.negSucc 3402803147316222, Int.ofNat 2984713532099622,
    Int.negSucc 2147181427566639, Int.ofNat 867427845139530, Int.ofNat 738072384493482, Int.negSucc 2368506869591139, Int.ofNat 3469903071727691, Int.negSucc 3365397176654372, Int.ofNat 1728777508307241, Int.ofNat 813759223666317,
    Int.negSucc 2728010503318131, Int.ofNat 2670665505556469, Int.negSucc 779991994937832, Int.negSucc 1267683848252482, Int.ofNat 1796505494329625, Int.negSucc 698056062388378, Int.negSucc 634931237943747, Int.ofNat 913118664703920,
    Int.negSucc 224946451856153, Int.negSucc 399613078025039, Int.ofNat 340702488551858, Int.ofNat 53768402622172, Int.negSucc 198087411713477, Int.ofNat 45156362419569, Int.ofNat 81524730405874, Int.negSucc 41165027962366,
    Int.negSucc 28338436109010, Int.ofNat 19733889038760, Int.ofNat 9788393758581, Int.negSucc 5706865650708, Int.negSucc 3979136750391, Int.ofNat 164848068529, Int.ofNat 1930783737280, Int.ofNat 962532497882,
    Int.negSucc 1003801161633, Int.negSucc 735096690539, Int.ofNat 548312152592, Int.ofNat 406934094933, Int.negSucc 334245149017, Int.negSucc 231795015440, Int.ofNat 228843558184, Int.ofNat 161275078134,
    Int.negSucc 159154569131, Int.negSucc 125704234492, Int.ofNat 87499874588, Int.ofNat 87921567729, Int.negSucc 6230076531, Int.negSucc 31806818558, Int.negSucc 47659199968, Int.negSucc 32462701974,
    Int.ofNat 20842628619, Int.ofNat 35604115765, Int.ofNat 19290059199, Int.ofNat 6046456519, Int.negSucc 3900991563, Int.negSucc 6885042460, Int.negSucc 4868614304, Int.negSucc 2887228868,
    Int.negSucc 1328241584, Int.negSucc 499128551, Int.negSucc 180064411, Int.negSucc 47860614, Int.negSucc 14135990, Int.negSucc 2750142, Int.negSucc 653999, Int.negSucc 79502,
    Int.negSucc 7944, Int.ofNat 3343, Int.ofNat 2061, Int.ofNat 700, Int.ofNat 243, Int.ofNat 50, Int.ofNat 13, Int.ofNat 1
],
  [
    Int.ofNat 1192888988114833, Int.negSucc 2318084081569390, Int.ofNat 2106113923716509, Int.negSucc 1733485285527185, Int.ofNat 1175359661499989, Int.negSucc 418882291394389, Int.negSucc 525206126527500, Int.ofNat 1588512908939991,
    Int.negSucc 2628377966223575, Int.ofNat 3414054725557821, Int.negSucc 3662125984063166, Int.ofNat 3108763449998169, Int.negSucc 1661114997364403, Int.negSucc 405587695542689, Int.ofNat 2334526992522137, Int.negSucc 3128434690045197,
    Int.ofNat 2226172887462677, Int.negSucc 139808837811147, Int.negSucc 1685643938008583, Int.ofNat 1977560329969414, Int.negSucc 753847669708030, Int.negSucc 704402858944231, Int.ofNat 1121570163829252, Int.negSucc 425857018771916,
    Int.negSucc 394906915224985, Int.ofNat 508221130313803, Int.negSucc 66785343121947, Int.negSucc 245087978543853, Int.ofNat 144233685209343, Int.ofNat 71258640544529, Int.negSucc 94085667018539, Int.negSucc 9682178712093,
    Int.ofNat 45998900528533, Int.negSucc 4265307573169, Int.negSucc 19884136600733, Int.ofNat 4856453670202, Int.ofNat 8019604989216, Int.negSucc 2779037062872, Int.negSucc 3113645936936, Int.ofNat 964532448949,
    Int.ofNat 1188327649392, Int.negSucc 15143410978, Int.negSucc 421693668689, Int.negSucc 278630129050, Int.ofNat 104415064621, Int.ofNat 261841857378, Int.ofNat 13868934280, Int.negSucc 153728109665,
    Int.negSucc 32089057099, Int.ofNat 41413883754, Int.ofNat 2511057444, Int.ofNat 40569104008, Int.ofNat 42387243569, Int.negSucc 57525122380, Int.negSucc 68683129197, Int.ofNat 2222839562,
    Int.ofNat 29394721634, Int.ofNat 27679577426, Int.ofNat 18401190058, Int.ofNat 1176946313, Int.negSucc 6383942012, Int.negSucc 6097553351, Int.negSucc 4479740367, Int.negSucc 2266891629,
    Int.negSucc 956929891, Int.negSucc 370567105, Int.negSucc 106443034, Int.negSucc 33573647, Int.negSucc 6949329, Int.negSucc 1792504, Int.negSucc 252099, Int.negSucc 41560,
    Int.ofNat 2952, Int.ofNat 3530, Int.ofNat 1484, Int.ofNat 570, Int.ofNat 130, Int.ofNat 38, Int.ofNat 5, Int.ofNat 1
],
  [
    Int.ofNat 1333335394502784, Int.negSucc 2723729328745020, Int.ofNat 2883082276101289, Int.negSucc 3122137751751096, Int.ofNat 3389269901780786, Int.negSucc 3614061151431176, Int.ofNat 3691754688749043, Int.negSucc 3505675426380191,
    Int.ofNat 2937017577603100, Int.negSucc 1923085233852983, Int.ofNat 506072154835783, Int.ofNat 1096358777632481, Int.negSucc 2478959617999729, Int.ofNat 3122548359924610, Int.negSucc 2627473874677963, Int.ofNat 1052998011032375,
    Int.ofNat 896938727969355, Int.negSucc 2129375473053950, Int.ofNat 1912082809082181, Int.negSucc 513011146105597, Int.negSucc 909904452551686, Int.ofNat 1278020177637016, Int.negSucc 533255452779990, Int.negSucc 410011779340508,
    Int.ofNat 653801404154798, Int.negSucc 201113723299180, Int.negSucc 259631903385603, Int.ofNat 257135059033515, Int.ofNat 17615999852660, Int.negSucc 139582475968991, Int.ofNat 39427014113469, Int.ofNat 55847044725395,
    Int.negSucc 32037853088400, Int.negSucc 22148120624814, Int.ofNat 18675025721027, Int.ofNat 10943004466638, Int.negSucc 9843477128362, Int.negSucc 6235593323589, Int.ofNat 4589851719739, Int.ofNat 3420835480579,
    Int.negSucc 1748195844162, Int.negSucc 1683079126782, Int.ofNat 496855650567, Int.ofNat 748646568508, Int.negSucc 100956585356, Int.negSucc 326609248734, Int.ofNat 47246035910, Int.ofNat 171858088499,
    Int.negSucc 79800793231, Int.negSucc 127662551565, Int.ofNat 94330347896, Int.ofNat 110787836745, Int.negSucc 52324299183, Int.negSucc 76014525495, Int.negSucc 20996277843, Int.ofNat 3506413700,
    Int.ofNat 29819745143, Int.ofNat 32208205598, Int.ofNat 9335294600, Int.negSucc 2752900726, Int.negSucc 6304629590, Int.negSucc 6280728491, Int.negSucc 3547732507, Int.negSucc 1715864722,
    Int.negSucc 713880875, Int.negSucc 223316233, Int.negSucc 75143278, Int.negSucc 16532497, Int.negSucc 4574613, Int.negSucc 705369, Int.negSucc 143854, Int.negSucc 4123,
    Int.ofNat 4763, Int.ofNat 2873, Int.ofNat 1241, Int.ofNat 315, Int.ofNat 100, Int.ofNat 16, Int.ofNat 3, Int.ofNat 0
],
  [
    Int.negSucc 1380484553333711, Int.ofNat 2712615300145137, Int.negSucc 2563301000474373, Int.ofNat 2291657249501828, Int.negSucc 1873703321578347, Int.ofNat 1283020819732520, Int.negSucc 512968015449379, Int.negSucc 410011039762791,
    Int.ofNat 1401224373666978, Int.negSucc 2305066093276344, Int.ofNat 2904012920891799, Int.negSucc 2959330473701955, Int.ofNat 2314025815854834, Int.negSucc 1009147701803869, Int.negSucc 598978618390627, Int.ofNat 1891953706568685,
    Int.negSucc 2237655911906340, Int.ofNat 1431524926456317, Int.ofNat 40268084383807, Int.negSucc 1212364038049465, Int.ofNat 1330285110563642, Int.negSucc 481846543469879, Int.negSucc 491642812563449, Int.ofNat 765654561290570,
    Int.negSucc 295062343291564, Int.negSucc 268139609666793, Int.ofNat 359454426373163, Int.negSucc 55970103803126, Int.negSucc 171382973617152, Int.ofNat 108937695603469, Int.ofNat 43880802301813, Int.negSucc 69339431874097,
    Int.negSucc 2975163125712, Int.ofNat 33032928454996, Int.negSucc 1019853799330, Int.negSucc 14589151696771, Int.negSucc 1333209183833, Int.ofNat 6575500139606, Int.ofNat 2042266415666, Int.negSucc 3025453155366,
    Int.negSucc 1491866497275, Int.ofNat 1406881903732, Int.ofNat 835952276911, Int.negSucc 695400899371, Int.negSucc 445269955130, Int.ofNat 392161372500, Int.ofNat 264017530804, Int.negSucc 246039564664,
    Int.negSucc 173653975773, Int.ofNat 139229721985, Int.ofNat 105029850861, Int.negSucc 32797815210, Int.negSucc 31871204150, Int.negSucc 41635584586, Int.negSucc 39347146869, Int.ofNat 23168733802,
    Int.ofNat 41297533163, Int.ofNat 18952452610, Int.ofNat 5353229350, Int.negSucc 4522355725, Int.negSucc 7757471183, Int.negSucc 5038053127, Int.negSucc 2871507628, Int.negSucc 1285322488,
    Int.negSucc 442304574, Int.negSucc 158676317, Int.negSucc 37183938, Int.negSucc 10977086, Int.negSucc 1810016, Int.negSucc 419132, Int.negSucc 31566, Int.ofNat 3048,
    Int.ofNat 5005, Int.ofNat 2488, Int.ofNat 709, Int.ofNat 245, Int.ofNat 42, Int.ofNat 11, Int.ofNat 0, Int.negSucc 0
]
]

private def c2_LL_2_r3_e0_p3 : List (List Int) := [
  [
    Int.negSucc 741568163563695, Int.ofNat 1534247067183715, Int.negSucc 1682287848991313, Int.ofNat 1912814524144564, Int.negSucc 2196083542077154, Int.ofNat 2486001312127644, Int.negSucc 2713260822631870, Int.ofNat 2791582522997991,
    Int.negSucc 2623450667444196, Int.ofNat 2131265724456964, Int.negSucc 1289468839021170, Int.ofNat 178511087656885, Int.ofNat 992096881588430, Int.negSucc 1891653619362978, Int.ofNat 2175022912963686, Int.negSucc 1655096411500400,
    Int.ofNat 493259159306517, Int.ofNat 769184975286402, Int.negSucc 1453256117878177, Int.ofNat 1187369860545112, Int.negSucc 236833349398111, Int.negSucc 650090478782315, Int.ofNat 829564588054657, Int.negSucc 312561391657092,
    Int.negSucc 297051539699825, Int.ofNat 436299137225619, Int.negSucc 119898881737844, Int.negSucc 188201024291064, Int.ofNat 177044049775786, Int.ofNat 16681983507660, Int.negSucc 104360492702866, Int.ofNat 30817027516436,
    Int.ofNat 42531153551590, Int.negSucc 25752481536884, Int.negSucc 13366206983962, Int.ofNat 13062635860319, Int.ofNat 3598256224639, Int.negSucc 5208743493686, Int.negSucc 1293373111594, Int.ofNat 1823175219445,
    Int.ofNat 911844169100, Int.negSucc 592574393448, Int.negSucc 746231906303, Int.ofNat 158361745260, Int.ofNat 528753942641, Int.negSucc 9480881434, Int.negSucc 308315786920, Int.negSucc 16087894156,
    Int.ofNat 123358488739, Int.negSucc 14352557083, Int.ofNat 9387499716, Int.ofNat 59343522455, Int.negSucc 57584237464, Int.negSucc 82876406256, Int.ofNat 9394468800, Int.ofNat 37153406797,
    Int.ofNat 26873127923, Int.ofNat 18253983871, Int.ofNat 11209913, Int.negSucc 7953517686, Int.negSucc 6372119097, Int.negSucc 4468786681, Int.negSucc 2157131786, Int.negSucc 827405964,
    Int.negSucc 316271406, Int.negSucc 79262640, Int.negSucc 24898739, Int.negSucc 4339265, Int.negSucc 1099799, Int.negSucc 111658, Int.negSucc 9266, Int.ofNat 7586,
    Int.ofNat 4564, Int.ofNat 1490, Int.ofNat 563, Int.ofNat 107, Int.ofNat 31, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1098801909252901, Int.negSucc 2175450806134612, Int.ofNat 2103623779552454, Int.negSucc 1967876156871659, Int.ofNat 1746567183442644, Int.negSucc 1415692699632418, Int.ofNat 957519056408506, Int.negSucc 370485211962152,
    Int.negSucc 313198773888708, Int.ofNat 1019571142805005, Int.negSucc 1621714314187787, Int.ofNat 1963919643948804, Int.negSucc 1894538741544884, Int.ofNat 1350212218328430, Int.negSucc 420178178835087, Int.negSucc 606284824150196,
    Int.ofNat 1320873750956370, Int.negSucc 1381656346074278, Int.ofNat 754999506474196, Int.ofNat 181515154666034, Int.negSucc 836042172711673, Int.ofNat 807099071402938, Int.negSucc 223405967813529, Int.negSucc 368345081605045,
    Int.ofNat 488208994771632, Int.negSucc 152425054924649, Int.negSucc 201231476386765, Int.ofNat 231778960560483, Int.negSucc 18309352757662, Int.negSucc 126613332554184, Int.ofNat 68710952308579, Int.ofNat 40898969752792,
    Int.negSucc 51358100987357, Int.negSucc 4405656336219, Int.ofNat 28747619246575, Int.negSucc 4788275611711, Int.negSucc 14529446521553, Int.ofNat 4250534898436, Int.ofNat 6993306913813, Int.negSucc 2007805511345,
    Int.negSucc 3223965736092, Int.ofNat 554428661788, Int.ofNat 1424829876627, Int.negSucc 19354282664, Int.negSucc 626564475996, Int.negSucc 43242962543, Int.ofNat 310762050685, Int.negSucc 33347119310,
    Int.negSucc 199327679970, Int.ofNat 92894614451, Int.ofNat 151128622444, Int.negSucc 73238140917, Int.negSucc 98725287869, Int.negSucc 6283195961, Int.ofNat 12233223724, Int.ofNat 29724457774,
    Int.ofNat 34150511822, Int.ofNat 7251891282, Int.negSucc 5523260485, Int.negSucc 6915274987, Int.negSucc 6427099472, Int.negSucc 3360390330, Int.negSucc 1462195576, Int.negSucc 594987964,
    Int.negSucc 160385935, Int.negSucc 53545746, Int.negSucc 9815334, Int.negSucc 2674799, Int.negSucc 314754, Int.negSucc 50681, Int.ofNat 9118, Int.ofNat 7541,
    Int.ofNat 2916, Int.ofNat 1207, Int.ofNat 253, Int.ofNat 80, Int.ofNat 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 284407601483658, Int.negSucc 601652842193832, Int.ofNat 702783566450006, Int.negSucc 861242882758426, Int.ofNat 1068662455859632, Int.negSucc 1297350919636624, Int.ofNat 1516879193751059, Int.negSucc 1672661878861371,
    Int.ofNat 1710244837299302, Int.negSucc 1564462844296215, Int.ofNat 1200228834392111, Int.negSucc 619050260654210, Int.negSucc 96853671644067, Int.ofNat 790576718357461, Int.negSucc 1248642335420782, Int.ofNat 1282261041916017,
    Int.negSucc 840344733176796, Int.ofNat 83390851829672, Int.ofNat 624274203375793, Int.negSucc 911212489212023, Int.ofNat 629673635408636, Int.negSucc 12574479904398, Int.negSucc 474962210073783, Int.ofNat 499256429015093,
    Int.negSucc 128751508679996, Int.negSucc 233453062196234, Int.ofNat 272548585934768, Int.negSucc 46851472389113, Int.negSucc 140525658284085, Int.ofNat 107068303207152, Int.ofNat 26823553029809, Int.negSucc 71140326427932,
    Int.ofNat 13444748083840, Int.ofNat 35840934580529, Int.negSucc 17168985942430, Int.negSucc 17738841829699, Int.ofNat 11649142121295, Int.ofNat 9199576195757, Int.negSucc 6270274669011, Int.negSucc 4705474769232,
    Int.ofNat 2920339593040, Int.ofNat 2277755341091, Int.negSucc 1279081538531, Int.negSucc 1076093677084, Int.ofNat 608196506897, Int.ofNat 539654251694, Int.negSucc 352770510465, Int.negSucc 299712779018,
    Int.ofNat 218244647738, Int.ofNat 164442369129, Int.negSucc 89200108070, Int.negSucc 57795595432, Int.negSucc 20157649735, Int.negSucc 34730086472, Int.ofNat 26274925934, Int.ofNat 48267840105,
    Int.ofNat 15824194690, Int.ofNat 1018717231, Int.negSucc 5855728850, Int.negSucc 8447316744, Int.negSucc 4826227239, Int.negSucc 2441003422, Int.negSucc 1055924193, Int.negSucc 308425577,
    Int.negSucc 109365136, Int.negSucc 21063873, Int.negSucc 6117612, Int.negSucc 784974, Int.negSucc 161796, Int.ofNat 5441, Int.ofNat 10855, Int.ofNat 5303,
    Int.ofNat 2418, Int.ofNat 562, Int.ofNat 193, Int.ofNat 25, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 664517849482597, Int.ofNat 1322073982395159, Int.negSucc 1295017392355447, Int.ofNat 1242638485839477, Int.negSucc 1148807319986538, Int.ofNat 1000598906981694, Int.negSucc 780690325804716, Int.ofNat 482851253992838,
    Int.negSucc 111553472673331, Int.negSucc 304123071294263, Int.ofNat 707638390977461, Int.negSucc 1017520273153477, Int.ofNat 1138657663223127, Int.negSucc 1002298151464023, Int.ofNat 597740477877522, Int.negSucc 23023505861106,
    Int.negSucc 531673085217144, Int.ofNat 831415978520552, Int.negSucc 730207158688569, Int.ofNat 278033523603480, Int.ofNat 261312855131156, Int.negSucc 550507351783068, Int.ofNat 426974233434669, Int.negSucc 31186900552181,
    Int.negSucc 288469187180546, Int.ofNat 288868394369087, Int.negSucc 45250509581089, Int.negSucc 160047392334453, Int.ofNat 140489601957464, Int.ofNat 10825038334771, Int.negSucc 88851018250091, Int.ofNat 38247129740915,
    Int.ofNat 34015273889524, Int.negSucc 32787967395902, Int.negSucc 10268331962249, Int.ofNat 18568627200750, Int.ofNat 3649354774315, Int.negSucc 9273411031263, Int.negSucc 1862332210071, Int.ofNat 4596025028042,
    Int.ofNat 1018559668316, Int.negSucc 2360127312925, Int.negSucc 526242256802, Int.ofNat 1255171901624, Int.ofNat 272444454291, Int.negSucc 669050825193, Int.negSucc 132292129936, Int.ofNat 317836398226,
    Int.ofNat 29994298744, Int.negSucc 83656580106, Int.ofNat 49964006790, Int.negSucc 37125444058, Int.negSucc 93273271352, Int.ofNat 19470178999, Int.ofNat 52855131538, Int.ofNat 23043573026,
    Int.ofNat 12787518031, Int.negSucc 2487025778, Int.negSucc 9925199442, Int.negSucc 6318011389, Int.negSucc 3848196473, Int.negSucc 1765946119, Int.negSucc 564221579, Int.negSucc 212372702,
    Int.negSucc 43020655, Int.negSucc 13261781, Int.negSucc 1802022, Int.negSucc 425792, Int.negSucc 12757, Int.ofNat 12430, Int.ofNat 8906, Int.ofNat 4519,
    Int.ofNat 1172, Int.ofNat 436, Int.ofNat 62, Int.ofNat 18, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 92222212391470, Int.ofNat 202544041416533, Int.negSucc 255547720479056, Int.ofNat 341860561720472, Int.negSucc 455915323204406, Int.ofNat 588896330624595, Int.negSucc 724862801420154, Int.ofNat 841140651810043,
    Int.negSucc 907688619404821, Int.ofNat 891117159752213, Int.negSucc 763104576873924, Int.ofNat 511614835718452, Int.negSucc 157808919529034, Int.negSucc 236943510626609, Int.ofNat 569996019712720, Int.negSucc 728742923743140,
    Int.ofNat 634236528654707, Int.negSucc 302827392964285, Int.negSucc 132729812779242, Int.ofNat 460561046470182, Int.negSucc 504341106340831, Int.ofNat 250871107826267, Int.ofNat 117236923107659, Int.negSucc 332560371271742,
    Int.ofNat 258085464001862, Int.negSucc 1041497963815, Int.negSucc 187455545583257, Int.ofNat 155118103380199, Int.ofNat 8976188738105, Int.negSucc 107535829163326, Int.ofNat 61472284204976, Int.ofNat 31698160560074,
    Int.negSucc 50505226624895, Int.ofNat 3457054291533, Int.ofNat 24743736985530, Int.negSucc 9377218064533, Int.negSucc 9477343059572, Int.ofNat 6444801711391, Int.ofNat 3656889074236, Int.negSucc 3349553279231,
    Int.negSucc 1826973631092, Int.ofNat 1576701994034, Int.ofNat 1085851369970, Int.negSucc 733290116110, Int.negSucc 597279199104, Int.ofNat 379755452289, Int.ofNat 234819898155, Int.negSucc 250483552765,
    Int.negSucc 3534095343, Int.ofNat 195545256137, Int.negSucc 73097038510, Int.negSucc 138704024244, Int.ofNat 15954087007, Int.ofNat 38618607863, Int.ofNat 25930855105, Int.ofNat 29800334683,
    Int.ofNat 3328530653, Int.negSucc 9908228475, Int.negSucc 7383418282, Int.negSucc 5724349437, Int.negSucc 2778202561, Int.negSucc 982843155, Int.negSucc 392373968, Int.negSucc 83777310,
    Int.negSucc 27368723, Int.negSucc 3881533, Int.negSucc 1003951, Int.negSucc 63909, Int.ofNat 7244, Int.ofNat 13675, Int.ofNat 7853, Int.ofNat 2304,
    Int.ofNat 927, Int.ofNat 144, Int.ofNat 45, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 331425481466491, Int.negSucc 659642504549143, Int.ofNat 650741983756871, Int.negSucc 630197824453921, Int.ofNat 593522521056811, Int.negSucc 531335347185394, Int.ofNat 436659392144451, Int.negSucc 303007068127053,
    Int.ofNat 129878268138071, Int.ofNat 72733112248044, Int.negSucc 284417662288364, Int.ofNat 466366916054690, Int.negSucc 576421828898653, Int.ofNat 566952571291213, Int.negSucc 420972319734805, Int.ofNat 154528601055139,
    Int.ofNat 154181714608221, Int.negSucc 394360471499702, Int.ofNat 457370241675117, Int.negSucc 304119335972051, Int.ofNat 14174047844433, Int.ofNat 249521283814720, Int.negSucc 320551316194011, Int.ofNat 169459410601449,
    Int.ofNat 72005714882713, Int.negSucc 207423316278635, Int.ofNat 140015852117105, Int.ofNat 27826113204454, Int.negSucc 122379418149099, Int.ofNat 72309537710174, Int.ofNat 34858919859352, Int.negSucc 66295364293424,
    Int.ofNat 14655729618731, Int.ofNat 30833676303888, Int.negSucc 23855244267060, Int.negSucc 7808752740337, Int.ofNat 17413217162667, Int.negSucc 97315728345, Int.negSucc 9774521142426, Int.ofNat 1082954060694,
    Int.ofNat 4815908943938, Int.negSucc 578413600556, Int.negSucc 2248127346634, Int.ofNat 260160619377, Int.ofNat 1074477673619, Int.negSucc 206758189552, Int.negSucc 559401306766, Int.ofNat 211313157808,
    Int.ofNat 303773417275, Int.negSucc 145333200637, Int.negSucc 135807454645, Int.ofNat 21396973152, Int.negSucc 2195728660, Int.ofNat 23266102587, Int.ofNat 50183986118, Int.ofNat 10652435532,
    Int.negSucc 7133673299, Int.negSucc 7370205921, Int.negSucc 8022908868, Int.negSucc 4099396780, Int.negSucc 1631931497, Int.negSucc 690133001, Int.negSucc 155742476, Int.negSucc 53903887,
    Int.negSucc 7925481, Int.negSucc 2193924, Int.negSucc 181640, Int.negSucc 14833, Int.ofNat 18845, Int.ofNat 12615, Int.ofNat 4258, Int.ofNat 1858,
    Int.ofNat 319, Int.ofNat 107, Int.ofNat 7, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 44828735642069, Int.negSucc 98797830717679, Int.ofNat 121136128940140, Int.negSucc 160806179514873, Int.ofNat 210714855369033, Int.negSucc 272664571047514, Int.ofNat 334528321256895, Int.negSucc 392962569752550,
    Int.ofNat 428576030495212, Int.negSucc 432973330952191, Int.ofNat 385196612920686, Int.negSucc 282921648943955, Int.ofNat 124478431407664, Int.ofNat 64130276959908, Int.negSucc 243527129905561, Int.ofNat 359645954122248,
    Int.negSucc 362052824021668, Int.ofNat 239864621367157, Int.negSucc 24822661445142, Int.negSucc 185148764537621, Int.ofNat 290177213456764, Int.negSucc 228164867106955, Int.ofNat 39557648552503, Int.ofNat 144168166985290,
    Int.negSucc 200534114190086, Int.ofNat 95678087013246, Int.ofNat 60885481979359, Int.negSucc 127873968133127, Int.ofNat 66232585862398, Int.ofNat 42515696215031, Int.negSucc 75531965157006, Int.ofNat 19160380412955,
    Int.ofNat 36084359791796, Int.negSucc 33607231804992, Int.negSucc 5957533796146, Int.ofNat 25974009924385, Int.negSucc 4948493105987, Int.negSucc 15190966065581, Int.ofNat 5541722978287, Int.ofNat 7590405112399,
    Int.negSucc 3545126343199, Int.negSucc 3455616930248, Int.ofNat 1921723117520, Int.ofNat 1522968264802, Int.negSucc 1034660916639, Int.negSucc 672530378586, Int.ofNat 564661407254, Int.ofNat 270075515244,
    Int.negSucc 249325982895, Int.negSucc 50239870742, Int.ofNat 32217915794, Int.negSucc 71486595013, Int.ofNat 18026254891, Int.ofNat 69554083935, Int.ofNat 17185271128, Int.negSucc 168392237,
    Int.negSucc 5550464603, Int.negSucc 10567148128, Int.negSucc 5646243195, Int.negSucc 2585842934, Int.negSucc 1156157821, Int.negSucc 276639180, Int.negSucc 101471600, Int.negSucc 15426262,
    Int.negSucc 4518820, Int.negSucc 423789, Int.negSucc 72082, Int.ofNat 22398, Int.ofNat 18557, Int.ofNat 7386, Int.ofNat 3505, Int.ofNat 668,
    Int.ofNat 242, Int.ofNat 18, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 140526818051064, Int.ofNat 278486337989911, Int.negSucc 274845750685701, Int.ofNat 264067438012759, Int.negSucc 247972851014910, Int.ofNat 219435521082249, Int.negSucc 178739421569693, Int.ofNat 120468655465424,
    Int.negSucc 46337450097729, Int.negSucc 41515063353165, Int.ofNat 134616012801166, Int.negSucc 217131171282152, Int.ofNat 272541490968183, Int.negSucc 276858611997018, Int.ofNat 222059031699366, Int.negSucc 105192513876551,
    Int.negSucc 42161141899363, Int.ofNat 177265972859760, Int.negSucc 242129307896422, Int.ofNat 202406406335752, Int.negSucc 71922363234149, Int.negSucc 87705441495321, Int.ofNat 179882122310599, Int.negSucc 152975552650017,
    Int.ofNat 28295758417341, Int.ofNat 96188751696932, Int.negSucc 121522470984399, Int.ofNat 44843838529650, Int.ofNat 53493309046361, Int.negSucc 77467077922145, Int.ofNat 18364767689164, Int.ofNat 39610698004516,
    Int.negSucc 38064570611449, Int.negSucc 4271915479233, Int.ofNat 29346922996156, Int.negSucc 9251489831334, Int.negSucc 16565466661839, Int.ofNat 9753047347813, Int.ofNat 7795120232746, Int.negSucc 6604703986009,
    Int.negSucc 3189562789882, Int.ofNat 3763156961440, Int.ofNat 1149720410690, Int.negSucc 1963887633437, Int.negSucc 332099349643, Int.ofNat 930647209987, Int.ofNat 469802283, Int.negSucc 331899459593,
    Int.ofNat 134651242283, Int.ofNat 27382465946, Int.negSucc 160926480675, Int.ofNat 18908697639, Int.ofNat 80820500985, Int.ofNat 19511032499, Int.ofNat 12363284191, Int.negSucc 1373424300,
    Int.negSucc 13022452922, Int.negSucc 7200193853, Int.negSucc 3915202628, Int.negSucc 1845699672, Int.negSucc 469897868, Int.negSucc 182753936, Int.negSucc 28709108, Int.negSucc 8851571,
    Int.negSucc 885454, Int.negSucc 195107, Int.ofNat 20525, Int.ofNat 24582, Int.ofNat 11991, Int.ofNat 6222, Int.ofNat 1329, Int.ofNat 516,
    Int.ofNat 44, Int.ofNat 13, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 35708318414786, Int.ofNat 74606732092924, Int.negSucc 83099593811007, Int.ofNat 97500509986181, Int.negSucc 115818446614976, Int.ofNat 137776611283835, Int.negSucc 159336475393032, Int.ofNat 178454085942689,
    Int.negSucc 188182135892047, Int.ofNat 184886811660507, Int.negSucc 160658729717716, Int.ofNat 114466259980790, Int.negSucc 45049242764477, Int.negSucc 37258537804606, Int.ofNat 117960788486181, Int.negSucc 173452309914493,
    Int.ofNat 182103340339937, Int.negSucc 132897505179753, Int.ofNat 34627203681573, Int.ofNat 75779103751840, Int.negSucc 150278680719905, Int.ofNat 146670246546343, Int.negSucc 65011497600977, Int.negSucc 47024033420607,
    Int.ofNat 116802734771667, Int.negSucc 96454583039993, Int.ofNat 9883542750176, Int.ofNat 68277601859917, Int.negSucc 72949036345949, Int.ofNat 11765232433797, Int.ofNat 43268342726280, Int.negSucc 40580049694804,
    Int.negSucc 2898602034288, Int.ofNat 29921174565798, Int.negSucc 13027064856871, Int.negSucc 13724232671511, Int.ofNat 12762437552509, Int.ofNat 4249347806118, Int.negSucc 8417083621120, Int.negSucc 491898047236,
    Int.ofNat 4746268167661, Int.negSucc 543633912263, Int.negSucc 2401992648843, Int.ofNat 650426533401, Int.ofNat 1029999159608, Int.negSucc 542767772469, Int.negSucc 279251495394, Int.ofNat 402398170214,
    Int.negSucc 34206403243, Int.negSucc 249357865342, Int.ofNat 39590630029, Int.ofNat 74616293185, Int.ofNat 14037994573, Int.ofNat 31516333899, Int.ofNat 5186446638, Int.negSucc 14900349202,
    Int.negSucc 8376337597, Int.negSucc 5673047385, Int.negSucc 2809093153, Int.negSucc 763909055, Int.negSucc 315171910, Int.negSucc 51166758, Int.negSucc 16568672, Int.negSucc 1716870,
    Int.negSucc 432621, Int.ofNat 7344, Int.ofNat 28319, Int.ofNat 18138, Int.ofNat 10370, Int.ofNat 2508, Int.ofNat 1043, Int.ofNat 98,
    Int.ofNat 32, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 47446287773410, Int.negSucc 94219242715203, Int.ofNat 90853807646917, Int.negSucc 85417635624054, Int.ofNat 76098909695915, Int.negSucc 62824074512964, Int.ofNat 44017157619806, Int.negSucc 19497664845324,
    Int.negSucc 10483235694182, Int.ofNat 44722159669665, Int.negSucc 78764788890458, Int.ofNat 108469775653776, Int.negSucc 124492630556680, Int.ofNat 121826914552668, Int.negSucc 92601139264679, Int.ofNat 40579017040989,
    Int.ofNat 26936641135014, Int.negSucc 89134105866138, Int.ofNat 122895332478103, Int.negSucc 110925980131636, Int.ofNat 50336144806838, Int.ofNat 31171426245050, Int.negSucc 95094848515477, Int.ofNat 101359202168902,
    Int.negSucc 45552715837379, Int.negSucc 32593787000284, Int.ofNat 79318495424727, Int.negSucc 58085572546701, Int.negSucc 4976343195854, Int.ofNat 49190877882112, Int.negSucc 40937574608922, Int.negSucc 4403366278601,
    Int.ofNat 32482828592365, Int.negSucc 16645608665692, Int.negSucc 10339006807655, Int.ofNat 15409092472268, Int.negSucc 1963500899886, Int.negSucc 8825282520972, Int.ofNat 4722514906486, Int.ofNat 4166063746726,
    Int.negSucc 3747743678804, Int.negSucc 1727219005994, Int.ofNat 2320880388020, Int.ofNat 508680536774, Int.negSucc 1318108671140, Int.ofNat 62480224819, Int.ofNat 699036531477, Int.negSucc 206521449861,
    Int.negSucc 303999408349, Int.ofNat 95234550531, Int.ofNat 40439488732, Int.negSucc 1524141936, Int.ofNat 57804364945, Int.ofNat 13288073371, Int.negSucc 15606118102, Int.negSucc 8625903574,
    Int.negSucc 7880546476, Int.negSucc 4077863447, Int.negSucc 1189656287, Int.negSucc 520878571, Int.negSucc 87402647, Int.negSucc 29708823, Int.negSucc 3145629, Int.negSucc 859385,
    Int.negSucc 24887, Int.ofNat 25918, Int.ofNat 25381, Int.ofNat 16179, Int.ofNat 4493, Int.ofNat 2003, Int.ofNat 210, Int.ofNat 73,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26196175261833, Int.negSucc 52177462223137, Int.ofNat 55681725751372, Int.negSucc 58331405462716, Int.ofNat 64294847175282, Int.negSucc 67931485662441, Int.ofNat 73590219271506, Int.negSucc 74040857767281,
    Int.ofNat 73824716049658, Int.negSucc 64500102170009, Int.ofNat 51160256112761, Int.negSucc 26666734327967, Int.negSucc 2125621971692, Int.ofNat 36180679699436, Int.negSucc 66267287035741, Int.ofNat 84289735238365,
    Int.negSucc 84059894698531, Int.ofNat 56492883502367, Int.negSucc 12172372701147, Int.negSucc 42419814900184, Int.ofNat 78909673410951, Int.negSucc 81795721016503, Int.ofNat 45504641517622, Int.ofNat 16931373265136,
    Int.negSucc 62963318888333, Int.ofNat 69573004867041, Int.negSucc 27881384300527, Int.negSucc 30046115400016, Int.ofNat 53217610980909, Int.negSucc 32821796363741, Int.negSucc 12259583223995, Int.ofNat 37792673338834,
    Int.negSucc 18155322771928, Int.negSucc 11339215614432, Int.ofNat 18919224192059, Int.negSucc 7406478530687, Int.negSucc 9250299180655, Int.ofNat 11226579865015, Int.ofNat 2411499380081, Int.negSucc 8183816714528,
    Int.ofNat 255063421374, Int.ofNat 4574477005424, Int.negSucc 881808381655, Int.negSucc 2225255170519, Int.ofNat 830557706367, Int.ofNat 947536247896, Int.negSucc 539685892327, Int.negSucc 286954820314,
    Int.ofNat 197262308038, Int.negSucc 31523612532, Int.negSucc 26707271969, Int.ofNat 91093722803, Int.ofNat 21044834124, Int.negSucc 14531544889, Int.negSucc 7288454629, Int.negSucc 10516540401,
    Int.negSucc 5648963317, Int.negSucc 1776520874, Int.negSucc 825660633, Int.negSucc 143167746, Int.negSucc 51087420, Int.negSucc 5499755, Int.negSucc 1586548, Int.negSucc 84885,
    Int.ofNat 12297, Int.ofNat 32444, Int.ofNat 23517, Int.ofNat 7637, Int.ofNat 3654, Int.ofNat 425, Int.ofNat 158, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8562005827144, Int.ofNat 18452511773621, Int.negSucc 14795805149727, Int.ofNat 13515118293106, Int.negSucc 7266596953209, Int.ofNat 2628413819776, Int.ofNat 6526643904447, Int.negSucc 14974892394248,
    Int.ofNat 26130016162137, Int.negSucc 36809348730070, Int.ofNat 45825383875363, Int.negSucc 52969654244284, Int.ofNat 51507743294175, Int.negSucc 45799268789654, Int.ofNat 26190095077874, Int.negSucc 3665181139032,
    Int.negSucc 27131982813270, Int.ofNat 50107352092171, Int.negSucc 61376447838352, Int.ofNat 52850707385809, Int.negSucc 20404194824880, Int.negSucc 17646792029275, Int.ofNat 53546154612319, Int.negSucc 58727959669421,
    Int.ofNat 32378398349815, Int.ofNat 10328483931106, Int.negSucc 48393744710428, Int.ofNat 45461478009218, Int.negSucc 12010934094439, Int.negSucc 24927652023446, Int.ofNat 39806705556266, Int.negSucc 13643766142447,
    Int.negSucc 18240696599721, Int.ofNat 22412066694506, Int.negSucc 8067759552297, Int.negSucc 11420579639882, Int.ofNat 16623042612887, Int.ofNat 1011416647959, Int.negSucc 13043983876759, Int.ofNat 2972763611862,
    Int.ofNat 7192341870264, Int.negSucc 3079343166795, Int.negSucc 3162204850344, Int.ofNat 2070063710175, Int.ofNat 1080634819874, Int.negSucc 1059154450448, Int.negSucc 166947353702, Int.ofNat 348704667014,
    Int.negSucc 148045530362, Int.negSucc 57638285821, Int.ofNat 130643962287, Int.ofNat 25665090252, Int.negSucc 11181195363, Int.negSucc 3698020743, Int.negSucc 13514959522, Int.negSucc 7471521686,
    Int.negSucc 2546528480, Int.negSucc 1256423641, Int.negSucc 224970263, Int.negSucc 84294815, Int.negSucc 9223611, Int.negSucc 2773283, Int.negSucc 180937, Int.negSucc 17985,
    Int.ofNat 37011, Int.ofNat 31607, Int.ofNat 12305, Int.ofNat 6329, Int.ofNat 826, Int.ofNat 326, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14368261732514, Int.ofNat 27515599966500, Int.negSucc 29081807554315, Int.ofNat 27830674641352, Int.negSucc 29520648083292, Int.ofNat 27276816015025, Int.negSucc 28140650873900, Int.ofNat 23359197632480,
    Int.negSucc 21687972479111, Int.ofNat 12709857314008, Int.negSucc 6756902625494, Int.negSucc 6488126039885, Int.ofNat 16215549116702, Int.negSucc 29124697181352, Int.ofNat 36686192065066, Int.negSucc 38582790378497,
    Int.ofNat 33665922314463, Int.negSucc 15719898867076, Int.negSucc 3753828868756, Int.ofNat 29630267592070, Int.negSucc 42215730996410, Int.ofNat 41300903317789, Int.negSucc 22269449053406, Int.negSucc 11741548324654,
    Int.ofNat 35072475777882, Int.negSucc 43352998415197, Int.ofNat 22036887296132, Int.ofNat 14038242431582, Int.negSucc 33519446441180, Int.ofNat 31113547978491, Int.negSucc 1787283659150, Int.negSucc 26652923013361,
    Int.ofNat 22463753878674, Int.negSucc 2224594504361, Int.negSucc 15357756718428, Int.ofNat 18259610914236, Int.ofNat 1675457123808, Int.negSucc 17074270685619, Int.ofNat 5179719310051, Int.ofNat 9864492144837,
    Int.negSucc 5606325909526, Int.negSucc 4080239112844, Int.ofNat 3672407470157, Int.ofNat 1079647912651, Int.negSucc 1748861624980, Int.ofNat 66259878593, Int.ofNat 542487622802, Int.negSucc 310271229694,
    Int.negSucc 87839829226, Int.ofNat 175264031884, Int.ofNat 23994126570, Int.negSucc 5308963783, Int.ofNat 2670666938, Int.negSucc 16772130748, Int.negSucc 9441666649, Int.negSucc 3507890819,
    Int.negSucc 1837192493, Int.negSucc 339274990, Int.negSucc 133496811, Int.negSucc 14873612, Int.negSucc 4636143, Int.negSucc 319477, Int.negSucc 69280, Int.ofNat 35747,
    Int.ofNat 38792, Int.ofNat 18768, Int.ofNat 10401, Int.ofNat 1537, Int.ofNat 643, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3564272055702, Int.ofNat 5142959435493, Int.negSucc 8139079528050, Int.ofNat 7271697892188, Int.negSucc 11111282011460, Int.ofNat 11426129323878, Int.negSucc 15653201188645, Int.ofNat 16948446115794,
    Int.negSucc 20406933709273, Int.ofNat 21768701434080, Int.negSucc 22235034544112, Int.ofNat 21686367894990, Int.negSucc 16313430025627, Int.ofNat 11553319609227, Int.ofNat 565868250409, Int.negSucc 9106030793584,
    Int.ofNat 22279269910202, Int.negSucc 27611783457910, Int.ofNat 28606688272152, Int.negSucc 20780100173030, Int.ofNat 2466136669417, Int.ofNat 14129169958143, Int.negSucc 31376591659170, Int.ofNat 30899201304394,
    Int.negSucc 16561753438573, Int.negSucc 5888298301575, Int.ofNat 29303280230858, Int.negSucc 28940242316342, Int.ofNat 11817404903542, Int.ofNat 12374581946702, Int.negSucc 29122504233398, Int.ofNat 16081724261231,
    Int.ofNat 7694803977469, Int.negSucc 18627282672545, Int.ofNat 14668210332276, Int.ofNat 4905221937451, Int.negSucc 18876762175130, Int.ofNat 5554937475432, Int.ofNat 12172533601152, Int.negSucc 7666534932773,
    Int.negSucc 4989435974049, Int.ofNat 5362166769707, Int.ofNat 997761530232, Int.negSucc 2544848855150, Int.ofNat 389854725736, Int.ofNat 763502546997, Int.negSucc 511391325635, Int.negSucc 110520492360,
    Int.ofNat 223497112776, Int.ofNat 13396500671, Int.ofNat 2964842683, Int.ofNat 12047710829, Int.negSucc 20162469554, Int.negSucc 11410346662, Int.negSucc 4649194811, Int.negSucc 2583949462,
    Int.negSucc 491297175, Int.negSucc 202972691, Int.negSucc 23078377, Int.negSucc 7449441, Int.negSucc 504303, Int.negSucc 143319, Int.ofNat 24752, Int.ofNat 42477,
    Int.ofNat 27046, Int.ofNat 16198, Int.ofNat 2739, Int.ofNat 1216, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5288208311479, Int.negSucc 9660136652926, Int.ofNat 10221304311110, Int.negSucc 8693609252324, Int.ofNat 8944872595662, Int.negSucc 6379504769937, Int.ofNat 6161093336479, Int.negSucc 2106725444167,
    Int.ofNat 1154326260837, Int.ofNat 4478430833488, Int.negSucc 6202293393185, Int.ofNat 12406468428054, Int.negSucc 14074596297694, Int.ofNat 17975471164541, Int.negSucc 17410193765101, Int.ofNat 14818047396123,
    Int.negSucc 9683917805551, Int.negSucc 897786473381, Int.ofNat 8866356737158, Int.negSucc 19870900394975, Int.ofNat 21665163278531, Int.negSucc 18470478121113, Int.ofNat 7233996475900, Int.ofNat 10367430765781,
    Int.negSucc 20334278191890, Int.ofNat 24328811120571, Int.negSucc 12094000834533, Int.negSucc 8187257363003, Int.ofNat 20066465137177, Int.negSucc 21536646330717, Int.ofNat 4443423571754, Int.ofNat 16132684190600,
    Int.negSucc 17970208125658, Int.ofNat 6731014577357, Int.ofNat 9293990009669, Int.negSucc 17453232686046, Int.ofNat 3508687868726, Int.ofNat 13585517027916, Int.negSucc 8446252179594, Int.negSucc 5897912555217,
    Int.ofNat 6751078701673, Int.ofNat 948230790936, Int.negSucc 3341619573568, Int.ofNat 744679619822, Int.ofNat 993026925737, Int.negSucc 735288813956, Int.negSucc 121578498431, Int.ofNat 273726266673,
    Int.negSucc 7245391313, Int.ofNat 13085616601, Int.ofNat 24247068927, Int.negSucc 23557446168, Int.negSucc 13206078648, Int.negSucc 5935790403, Int.negSucc 3499070414, Int.negSucc 683522939,
    Int.negSucc 296376095, Int.negSucc 34451147, Int.negSucc 11527806, Int.negSucc 736982, Int.negSucc 238327, Int.ofNat 466, Int.ofNat 39434, Int.ofNat 36710,
    Int.ofNat 23869, Int.ofNat 4679, Int.ofNat 2202, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4729407195928, Int.negSucc 7909959106426, Int.ofNat 9722385138769, Int.negSucc 8464060315880, Int.ofNat 10375598898064, Int.negSucc 9332846188510, Int.ofNat 10952020969982, Int.negSucc 9928243192219,
    Int.ofNat 10544553336632, Int.negSucc 9190960592191, Int.ofNat 7833302101664, Int.negSucc 5739322082984, Int.ofNat 1676829425060, Int.ofNat 1189031010132, Int.negSucc 7257470310099, Int.ofNat 9693612910129,
    Int.negSucc 14316178521437, Int.ofNat 13521855218741, Int.negSucc 11458544260788, Int.ofNat 5462836099019, Int.ofNat 4152752064619, Int.negSucc 10916292656846, Int.ofNat 17683579859428, Int.negSucc 14767540225275,
    Int.ofNat 6350994198778, Int.ofNat 5330373324114, Int.negSucc 17258010691976, Int.ofNat 16424763445404, Int.negSucc 7243238684501, Int.negSucc 6807477191721, Int.ofNat 18065488990844, Int.negSucc 12146093930081,
    Int.negSucc 2377151659835, Int.ofNat 12245785701820, Int.negSucc 12807521022670, Int.negSucc 331814284079, Int.ofNat 13565034808059, Int.negSucc 7495877641840, Int.negSucc 6723251762823, Int.ofNat 7451382579131,
    Int.ofNat 1053980709483, Int.negSucc 4009623197007, Int.ofNat 1045334808045, Int.ofNat 1212597775145, Int.negSucc 956991062256, Int.negSucc 121936969164, Int.ofNat 324126072287, Int.negSucc 36752564038,
    Int.ofNat 24069891455, Int.ofNat 38616634852, Int.negSucc 26840817320, Int.negSucc 14669610630, Int.negSucc 7309675791, Int.negSucc 4566475463, Int.negSucc 914221967, Int.negSucc 415782917,
    Int.negSucc 49453507, Int.negSucc 17183201, Int.negSucc 1018254, Int.negSucc 349523, Int.negSucc 39103, Int.ofNat 26552, Int.ofNat 46718, Int.ofNat 33190,
    Int.ofNat 7669, Int.ofNat 3825, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 584526650702, Int.ofNat 796456227120, Int.negSucc 841427633656, Int.ofNat 9007922475, Int.ofNat 175599421901, Int.negSucc 1609119200150, Int.ofNat 1935363662051, Int.negSucc 4022762869402,
    Int.ofNat 4345599999228, Int.negSucc 6855793428858, Int.ofNat 6869663097760, Int.negSucc 9034579278606, Int.ofNat 8200746332840, Int.negSucc 8644016828709, Int.ofNat 6367330264579, Int.negSucc 3746670837599,
    Int.ofNat 139270574387, Int.ofNat 5066547115038, Int.negSucc 7977631834782, Int.ofNat 11676042019664, Int.negSucc 10188928421756, Int.ofNat 6921648307925, Int.negSucc 328323857337, Int.negSucc 8023635927778,
    Int.ofNat 11773291466708, Int.negSucc 12468657841439, Int.ofNat 5262715894429, Int.ofNat 5356185810520, Int.negSucc 11702070463721, Int.ofNat 12621156569539, Int.negSucc 3403884327342, Int.negSucc 8768852419102,
    Int.ofNat 11720916561213, Int.negSucc 6215976327501, Int.negSucc 4345606523087, Int.ofNat 11807976507321, Int.negSucc 4992242305958, Int.negSucc 7251890682463, Int.ofNat 7212783559721, Int.ofNat 1378799202087,
    Int.negSucc 4420661162805, Int.ofNat 1203540946884, Int.ofNat 1405032042782, Int.negSucc 1145583622979, Int.negSucc 117859600410, Int.ofNat 372468139704, Int.negSucc 71423413999, Int.ofNat 34598290054,
    Int.ofNat 54078994652, Int.negSucc 29914258846, Int.negSucc 15692133904, Int.negSucc 8693473711, Int.negSucc 5748744142, Int.negSucc 1176313345, Int.negSucc 560680333, Int.negSucc 68227153,
    Int.negSucc 24654674, Int.negSucc 1349465, Int.negSucc 471184, Int.negSucc 93227, Int.ofNat 1950, Int.ofNat 55349, Int.ofNat 43380, Int.ofNat 12062,
    Int.ofNat 6376, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2960031661694, Int.ofNat 5081788773793, Int.negSucc 5885496141313, Int.ofNat 5006733219679, Int.negSucc 5694396725085, Int.ofNat 4707642757507, Int.negSucc 5086328785631, Int.ofNat 3892925626872,
    Int.negSucc 3663909668836, Int.ofNat 2194268126935, Int.negSucc 1055450038264, Int.negSucc 604778837472, Int.ofNat 2675693293210, Int.negSucc 4089438591601, Int.ofNat 6391098362746, Int.negSucc 6647092811394,
    Int.ofNat 7536579585212, Int.negSucc 5630884067990, Int.ofNat 3426920118943, Int.ofNat 366741068564, Int.negSucc 4860007980302, Int.ofNat 7427592501922, Int.negSucc 9258829864795, Int.ofNat 6472568780510,
    Int.negSucc 1528458109124, Int.negSucc 4435189086361, Int.ofNat 9708557745959, Int.negSucc 8785157668865, Int.ofNat 3633820377435, Int.ofNat 3929798640940, Int.negSucc 10082463263126, Int.ofNat 7700490799136,
    Int.ofNat 167953208541, Int.negSucc 6779389521928, Int.ofNat 8509524532543, Int.negSucc 1717450492589, Int.negSucc 7203172861036, Int.ofNat 6029399549604, Int.ofNat 1877032857427, Int.negSucc 4477544554480,
    Int.ofNat 1158125375047, Int.ofNat 1552746578130, Int.negSucc 1269643246938, Int.negSucc 118695736526, Int.ofNat 415890963579, Int.negSucc 105553150480, Int.ofNat 43195847837, Int.ofNat 69257622859,
    Int.negSucc 32691680909, Int.negSucc 16245187747, Int.negSucc 9998117244, Int.negSucc 6987262334, Int.negSucc 1456958156, Int.negSucc 727124945, Int.negSucc 90429630, Int.negSucc 34019548,
    Int.negSucc 1732527, Int.negSucc 599573, Int.negSucc 157884, Int.negSucc 33850, Int.ofNat 60327, Int.ofNat 52978, Int.ofNat 18215, Int.ofNat 10202,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 994400561442, Int.ofNat 2033931036059, Int.negSucc 2164954930544, Int.ofNat 2434957936379, Int.negSucc 2671594253367, Int.ofNat 3184323618408, Int.negSucc 3417990346911, Int.ofNat 4119042605126,
    Int.negSucc 4174912847324, Int.ofNat 4869396221651, Int.negSucc 4494846826840, Int.ofNat 4796356211344, Int.negSucc 3725098712597, Int.ofNat 3137820946743, Int.negSucc 1311594378122, Int.negSucc 391572887671,
    Int.ofNat 2436279178727, Int.negSucc 4555118982990, Int.ofNat 5451934730806, Int.negSucc 6085312795162, Int.ofNat 4380551895323, Int.negSucc 1907329285906, Int.negSucc 1703054200920, Int.ofNat 5372716430609,
    Int.negSucc 6658993102112, Int.ofNat 6018593312821, Int.negSucc 1993459391150, Int.negSucc 3388175943577, Int.ofNat 6612371353399, Int.negSucc 6821452145356, Int.ofNat 2216025262866, Int.ofNat 4300199189219,
    Int.negSucc 6717713491922, Int.ofNat 4438035118076, Int.ofNat 1264865562591, Int.negSucc 6382161171663, Int.ofNat 4165767623427, Int.ofNat 2394849664930, Int.negSucc 4142625978266, Int.ofNat 900073555223,
    Int.ofNat 1636123062047, Int.negSucc 1304298269850, Int.negSucc 132762174620, Int.ofNat 450818324907, Int.negSucc 132650549914, Int.ofNat 48480241216, Int.ofNat 82661774449, Int.negSucc 35085987691,
    Int.negSucc 16390838245, Int.negSucc 11132932978, Int.negSucc 8205964229, Int.negSucc 1738157645, Int.negSucc 907326689, Int.negSucc 115122606, Int.negSucc 45106223, Int.negSucc 2167267,
    Int.negSucc 735138, Int.negSucc 226232, Int.negSucc 77181, Int.ofNat 59187, Int.ofNat 59874, Int.ofNat 26416, Int.ofNat 15677, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1330043053956, Int.negSucc 2347612481659, Int.ofNat 2558998430183, Int.negSucc 2133054871619, Int.ofNat 2217573410268, Int.negSucc 1640262949900, Int.ofNat 1534397090579, Int.negSucc 770437397076,
    Int.ofNat 396466366849, Int.ofNat 533658932385, Int.negSucc 1201200015613, Int.ofNat 2141094960892, Int.negSucc 2957078873270, Int.ofNat 3543868953245, Int.negSucc 4077841542518, Int.ofNat 3796330028221,
    Int.negSucc 3409437291786, Int.ofNat 1948829682309, Int.negSucc 330053583377, Int.negSucc 1742777058481, Int.ofNat 3674879114233, Int.negSucc 4579045976541, Int.ofNat 4608673976681, Int.negSucc 2745109774592,
    Int.negSucc 118573904457, Int.ofNat 3081503110366, Int.negSucc 5284875480972, Int.ofNat 4665175465775, Int.negSucc 1788929449839, Int.negSucc 2065324627452, Int.ofNat 5266250270483, Int.negSucc 4534177183030,
    Int.ofNat 691949889747, Int.ofNat 3079136981103, Int.negSucc 4830091061524, Int.ofNat 2079284125619, Int.ofNat 2730080200167, Int.negSucc 3456602855474, Int.ofNat 481044056448, Int.ofNat 1635281334390,
    Int.negSucc 1238067429151, Int.negSucc 163141279676, Int.ofNat 473206232091, Int.negSucc 147047259225, Int.ofNat 49435682246, Int.ofNat 92893088406, Int.negSucc 36996229949, Int.negSucc 16265833345,
    Int.negSucc 12016245334, Int.negSucc 9318510977, Int.negSucc 1998439804, Int.negSucc 1089876876, Int.negSucc 140760181, Int.negSucc 57436043, Int.negSucc 2646417, Int.negSucc 882330,
    Int.negSucc 290214, Int.negSucc 121439, Int.ofNat 49869, Int.ofNat 61563, Int.ofNat 36802, Int.ofNat 23142, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1130288619085, Int.negSucc 2206831642694, Int.ofNat 2331869375409, Int.negSucc 2356891676303, Int.ofNat 2518144990984, Int.negSucc 2600170254507, Int.ofNat 2727250906824, Int.negSucc 2803704993935,
    Int.ofNat 2782803213719, Int.negSucc 2738285026972, Int.ofNat 2424157633681, Int.negSucc 2103971864556, Int.ofNat 1384515938458, Int.negSucc 677015808366, Int.negSucc 385287323719, Int.ofNat 1369844463579,
    Int.negSucc 2367416764782, Int.ofNat 3108388490546, Int.negSucc 3300460616532, Int.ofNat 2986854933992, Int.negSucc 1829260624968, Int.ofNat 178315097401, Int.ofNat 1664672287735, Int.negSucc 3287535523812,
    Int.ofNat 3716619322757, Int.negSucc 2939314372594, Int.ofNat 846283225230, Int.ofNat 1926701510538, Int.negSucc 3568676261291, Int.ofNat 3662557950013, Int.negSucc 1554081861671, Int.negSucc 1773278173734,
    Int.ofNat 3403199086403, Int.negSucc 2865462918923, Int.ofNat 262670170757, Int.ofNat 2723519067521, Int.negSucc 2537529406324, Int.negSucc 275713588, Int.ofNat 1536443976820, Int.negSucc 1077167582711,
    Int.negSucc 205430129929, Int.ofNat 479193158474, Int.negSucc 145423146867, Int.ofNat 45650601555, Int.ofNat 98839137429, Int.negSucc 38303749617, Int.negSucc 16041972598, Int.negSucc 12584612284,
    Int.negSucc 10237994079, Int.negSucc 2215461217, Int.negSucc 1260727888, Int.negSucc 165306976, Int.negSucc 70220178, Int.negSucc 3150288, Int.negSucc 1046246, Int.negSucc 342896,
    Int.negSucc 158494, Int.ofNat 31422, Int.ofNat 55655, Int.ofNat 49271, Int.ofNat 32829, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 447812999048, Int.ofNat 855613908198, Int.negSucc 808466821141, Int.ofNat 672978695893, Int.negSucc 534734660825, Int.ofNat 287503080186, Int.negSucc 48575839095, Int.negSucc 318152167501,
    Int.ofNat 653243349647, Int.negSucc 1107664170679, Int.ofNat 1485436074465, Int.negSucc 1915921354716, Int.ofNat 2194100659621, Int.negSucc 2388461899830, Int.ofNat 2332428359262, Int.negSucc 2039943744172,
    Int.ofNat 1434225319551, Int.negSucc 576610589788, Int.negSucc 495241189269, Int.ofNat 1522485366048, Int.negSucc 2390687725730, Int.ofNat 2689898463698, Int.negSucc 2347141488007, Int.ofNat 1297455465400,
    Int.ofNat 355300877882, Int.negSucc 1806580828312, Int.ofNat 2855572428344, Int.negSucc 2569829528556, Int.ofNat 1086137302736, Int.ofNat 794606526710, Int.negSucc 2573790368409, Int.ofNat 2537913943550,
    Int.negSucc 972372646075, Int.negSucc 927956532124, Int.ofNat 2334174020299, Int.negSucc 1554447198641, Int.negSucc 429901057742, Int.ofNat 1340395069135, Int.negSucc 845420586432, Int.negSucc 248683096876,
    Int.ofNat 466047851889, Int.negSucc 127759341903, Int.ofNat 37451342374, Int.ofNat 99828364123, Int.negSucc 38882441512, Int.negSucc 15873815502, Int.negSucc 12799298848, Int.negSucc 10887668602,
    Int.negSucc 2369103302, Int.negSucc 1404864147, Int.negSucc 186484683, Int.negSucc 82425759, Int.negSucc 3644270, Int.negSucc 1227134, Int.negSucc 380679, Int.negSucc 181076,
    Int.ofNat 4601, Int.ofNat 40559, Int.ofNat 63399, Int.ofNat 44768, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 852064075606, Int.ofNat 1664826008625, Int.negSucc 1727565978882, Int.ofNat 1704251704278, Int.negSucc 1777761234241, Int.ofNat 1743035751543, Int.negSucc 1791798695004, Int.ofNat 1697214330577,
    Int.negSucc 1662035464924, Int.ofNat 1442938676091, Int.negSucc 1252914904582, Int.ofNat 852496998561, Int.negSucc 464809816025, Int.negSucc 109182346842, Int.ofNat 636358978353, Int.negSucc 1230475483521,
    Int.ofNat 1668340515206, Int.negSucc 1947132709767, Int.ofNat 1938753158065, Int.negSucc 1537825440009, Int.ofNat 882995690918, Int.ofNat 159001237235, Int.negSucc 1065146549116, Int.ofNat 1911032772581,
    Int.negSucc 2082762126600, Int.ofNat 1612291131188, Int.negSucc 596886116260, Int.negSucc 884118446921, Int.ofNat 1749324323264, Int.negSucc 2015618503772, Int.ofNat 1167665039004, Int.ofNat 407156376930,
    Int.negSucc 1382290437903, Int.ofNat 1658551905833, Int.negSucc 680781535850, Int.negSucc 715779191204, Int.ofNat 1067995427419, Int.negSucc 579247769129, Int.negSucc 279300485794, Int.ofNat 433129196571,
    Int.negSucc 97395295976, Int.ofNat 25880997140, Int.ofNat 95729469748, Int.negSucc 38622134214, Int.negSucc 15850406158, Int.negSucc 12649360568, Int.negSucc 11210954508, Int.negSucc 2444477635,
    Int.negSucc 1508417346, Int.negSucc 202110032, Int.negSucc 92907044, Int.negSucc 4081808, Int.negSucc 1415429, Int.negSucc 404399, Int.negSucc 185381, Int.negSucc 27854,
    Int.ofNat 16171, Int.ofNat 78426, Int.ofNat 58696, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 109781450908, Int.negSucc 282617857585, Int.ofNat 159497710280, Int.negSucc 159818667349, Int.negSucc 23347653009, Int.ofNat 90542574191, Int.negSucc 329932517877, Int.ofNat 463630810613,
    Int.negSucc 738103459289, Int.ofNat 916128373818, Int.negSucc 1168898881427, Int.ofNat 1329626228445, Int.negSucc 1455799687478, Int.ofNat 1493039417108, Int.negSucc 1358216412450, Int.ofNat 1159189435249,
    Int.negSucc 682546387979, Int.ofNat 232608717952, Int.ofNat 465415243658, Int.negSucc 953899973647, Int.ofNat 1452907464737, Int.negSucc 1559675810505, Int.ofNat 1340767814123, Int.negSucc 810698398063,
    Int.negSucc 121086592294, Int.ofNat 835738496158, Int.negSucc 1505650267929, Int.ofNat 1441610618938, Int.negSucc 844196004686, Int.negSucc 22899912284, Int.ofNat 1056994255380, Int.negSucc 1235602143629,
    Int.ofNat 885532157256, Int.negSucc 44123729093, Int.negSucc 815290475665, Int.ofNat 758371455506, Int.negSucc 319035985384, Int.negSucc 286194150549, Int.ofNat 382489088903, Int.negSucc 60155383656,
    Int.ofNat 12512514075, Int.ofNat 86982516268, Int.negSucc 37458133965, Int.negSucc 15967287517, Int.negSucc 12151432975, Int.negSucc 11179037780, Int.negSucc 2434230820, Int.negSucc 1560827704,
    Int.negSucc 210457674, Int.negSucc 100578528, Int.negSucc 4413214, Int.negSucc 1590455, Int.negSucc 418680, Int.negSucc 172830, Int.negSucc 61466, Int.negSucc 15657,
    Int.ofNat 93278, Int.ofNat 74008, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 565153007840, Int.negSucc 1134773664532, Int.ofNat 1138728207543, Int.negSucc 1141405575517, Int.ofNat 1151507188159, Int.negSucc 1129555592050, Int.ofNat 1130603217910, Int.negSucc 1049262909569,
    Int.ofNat 1013996166763, Int.negSucc 832826651434, Int.ofNat 729222204631, Int.negSucc 420915103270, Int.ofNat 232445740461, Int.ofNat 181361947634, Int.negSucc 421781269916, Int.ofNat 828480025923,
    Int.negSucc 1010228377969, Int.ofNat 1200749585274, Int.negSucc 1162658278067, Int.ofNat 932798878113, Int.negSucc 596601484206, Int.negSucc 22334204321, Int.ofNat 464777552741, Int.negSucc 1022626950687,
    Int.ofNat 1126358554408, Int.negSucc 1013813631890, Int.ofNat 562160844571, Int.ofNat 190710828336, Int.negSucc 649414085635, Int.ofNat 1046110855619, Int.negSucc 769280833882, Int.ofNat 213634490857,
    Int.ofNat 306797343088, Int.negSucc 742601678648, Int.ofNat 459120298177, Int.negSucc 99592734477, Int.negSucc 264959508754, Int.ofNat 318824895724, Int.negSucc 22820048829, Int.negSucc 863697416,
    Int.ofNat 74551297388, Int.negSucc 35396876845, Int.negSucc 16128470402, Int.negSucc 11346779508, Int.negSucc 10794805571, Int.negSucc 2339671009, Int.negSucc 1556591763, Int.negSucc 210567824,
    Int.negSucc 104594169, Int.negSucc 4597740, Int.negSucc 1724560, Int.negSucc 429654, Int.negSucc 150071, Int.negSucc 90810, Int.negSucc 51096, Int.ofNat 106684,
    Int.ofNat 89754, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 41789288031, Int.ofNat 166670406047, Int.negSucc 44896919852, Int.ofNat 90933058709, Int.ofNat 71700499773, Int.negSucc 62305747435, Int.ofNat 263732288704, Int.negSucc 288407493696,
    Int.ofNat 513397978534, Int.negSucc 560385583407, Int.ofNat 769420726640, Int.negSucc 809642017239, Int.ofNat 932659937102, Int.negSucc 918142789468, Int.ofNat 867901455152, Int.negSucc 749971885453,
    Int.ofNat 472178468479, Int.negSucc 248381227056, Int.negSucc 194783568234, Int.ofNat 426077027638, Int.negSucc 800855836877, Int.ofNat 852571482587, Int.negSucc 851037360443, Int.ofNat 608707689834,
    Int.negSucc 156542700166, Int.negSucc 191581415212, Int.ofNat 677295701968, Int.negSucc 705080710797, Int.ofNat 645510864948, Int.negSucc 271481640678, Int.negSucc 225248022237, Int.ofNat 404389876568,
    Int.negSucc 555042037396, Int.ofNat 212362694326, Int.ofNat 57225830188, Int.negSucc 219306543699, Int.ofNat 248709117491, Int.ofNat 8570669828, Int.negSucc 12595500345, Int.ofNat 59793241680,
    Int.negSucc 32528639175, Int.negSucc 16177620274, Int.negSucc 10296293924, Int.negSucc 10092460308, Int.negSucc 2170492553, Int.negSucc 1496198989, Int.negSucc 202425749, Int.negSucc 104493966,
    Int.negSucc 4614263, Int.negSucc 1791718, Int.negSucc 441946, Int.negSucc 126949, Int.negSucc 110690, Int.negSucc 84881, Int.ofNat 117345, Int.ofNat 104714,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 349616285818, Int.ofNat 745863899821, Int.negSucc 706160753930, Int.ofNat 751337055156, Int.negSucc 719788735684, Int.ofNat 747113298546, Int.negSucc 718283461423, Int.ofNat 703168692968,
    Int.negSucc 665805315201, Int.ofNat 578882993028, Int.negSucc 519395296231, Int.ofNat 337759206697, Int.negSucc 249181985695, Int.negSucc 21809198510, Int.ofNat 125179068219, Int.negSucc 425236214177,
    Int.ofNat 496059403653, Int.negSucc 701337360323, Int.ofNat 671386617058, Int.negSucc 641859392684, Int.ofNat 478835211057, Int.negSucc 178593947019, Int.negSucc 34642214366, Int.ofNat 419664356726,
    Int.negSucc 488194890589, Int.ofNat 620491389258, Int.negSucc 430874169503, Int.ofNat 169503507305, Int.ofNat 71013144309, Int.negSucc 400882641053, Int.ofNat 335201001020, Int.negSucc 326809995156,
    Int.ofNat 42857191526, Int.ofNat 145535300004, Int.negSucc 159338405477, Int.ofNat 179297077281, Int.ofNat 30058979920, Int.negSucc 21471715880, Int.ofNat 44258348708, Int.negSucc 29022673247,
    Int.negSucc 15947612632, Int.negSucc 9074101855, Int.negSucc 9132868227, Int.negSucc 1943180772, Int.negSucc 1386037689, Int.negSucc 186967818, Int.negSucc 100285946, Int.negSucc 4466217,
    Int.negSucc 1777032, Int.negSucc 456235, Int.negSucc 113059, Int.negSucc 117399, Int.negSucc 111347, Int.ofNat 124138, Int.ofNat 117536, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 72709062991, Int.negSucc 210584957187, Int.ofNat 121861166556, Int.negSucc 167926547776, Int.ofNat 50277853116, Int.negSucc 80115666829, Int.negSucc 69724149470, Int.ofNat 53494985071,
    Int.negSucc 230990414880, Int.ofNat 223016202859, Int.negSucc 408123965180, Int.ofNat 396807394569, Int.negSucc 547881147787, Int.ofNat 514567327134, Int.negSucc 572099912002, Int.ofNat 498423937773,
    Int.negSucc 409409741294, Int.ofNat 296500431562, Int.negSucc 61752209198, Int.negSucc 47243154242, Int.ofNat 328621046183, Int.negSucc 352886004609, Int.ofNat 503187472068, Int.negSucc 389907217322,
    Int.ofNat 284189978866, Int.negSucc 107982433245, Int.negSucc 162298059635, Int.ofNat 207629603844, Int.negSucc 370521300731, Int.ofNat 198861997626, Int.negSucc 122411931520, Int.negSucc 46767153927,
    Int.ofNat 173657654965, Int.negSucc 97686945028, Int.ofNat 116911804897, Int.ofNat 40388342995, Int.negSucc 26895543459, Int.ofNat 29449609865, Int.negSucc 25105881483, Int.negSucc 15311748956,
    Int.negSucc 7760334975, Int.negSucc 7995406563, Int.negSucc 1678451967, Int.negSucc 1237295712, Int.negSucc 165910345, Int.negSucc 92445614, Int.negSucc 4178897, Int.negSucc 1682680,
    Int.negSucc 468546, Int.negSucc 114166, Int.negSucc 109657, Int.negSucc 125724, Int.ofNat 126310, Int.ofNat 126939, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 181026279590, Int.negSucc 441323559565, Int.ofNat 370292110050, Int.negSucc 453171139959, Int.ofNat 391434344824, Int.negSucc 468345921200, Int.ofNat 414251014342, Int.negSucc 469364733873,
    Int.ofNat 419221081698, Int.negSucc 430835869469, Int.ofNat 380357039456, Int.negSucc 325683048679, Int.ofNat 273414485716, Int.negSucc 140341168758, Int.ofNat 93224720055, Int.ofNat 101902983469,
    Int.negSucc 124163541831, Int.ofNat 322558929637, Int.negSucc 292769522398, Int.ofNat 403270809501, Int.negSucc 310312741077, Int.ofNat 261009268760, Int.negSucc 143887327675, Int.negSucc 43109900525,
    Int.ofNat 91931320630, Int.negSucc 279454099464, Int.ofNat 190004965678, Int.negSucc 233396813270, Int.ofNat 72586853098, Int.ofNat 20045864706, Int.negSucc 72406964090, Int.ofNat 158888062180,
    Int.negSucc 45308428158, Int.ofNat 65937410368, Int.ofNat 40806268747, Int.negSucc 28898101701, Int.ofNat 16594613436, Int.negSucc 21030885826, Int.negSucc 14220416725, Int.negSucc 6433674592,
    Int.negSucc 6767671766, Int.negSucc 1398257217, Int.negSucc 1064117391, Int.negSucc 141441631, Int.negSucc 81832627, Int.negSucc 3790733, Int.negSucc 1527340, Int.negSucc 471651,
    Int.negSucc 130002, Int.negSucc 88951, Int.negSucc 125308, Int.ofNat 123613, Int.ofNat 131917, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 107089480085, Int.ofNat 235450726864, Int.negSucc 202092342614, Int.ofNat 217039237704, Int.negSucc 164375066980, Int.ofNat 177180223934, Int.negSucc 97836038003, Int.ofNat 111757026105,
    Int.negSucc 1255473930, Int.ofNat 19793759372, Int.ofNat 118389607858, Int.negSucc 90278939008, Int.ofNat 238782069479, Int.negSucc 194669609600, Int.ofNat 319266621878, Int.negSucc 254519882848,
    Int.ofNat 310725068960, Int.negSucc 230527644587, Int.ofNat 185212282622, Int.negSucc 114011662794, Int.negSucc 23331210563, Int.ofNat 43171170303, Int.negSucc 204357260433, Int.ofNat 140193722544,
    Int.negSucc 230519704847, Int.ofNat 106903105974, Int.negSucc 82344963170, Int.negSucc 5556076379, Int.ofNat 91979334114, Int.negSucc 59280434010, Int.ofNat 121101996539, Int.negSucc 8603865177,
    Int.ofNat 28311583992, Int.ofNat 34237806203, Int.negSucc 28012802813, Int.ofNat 6481089139, Int.negSucc 17041571839, Int.negSucc 12713206668, Int.negSucc 5164372515, Int.negSucc 5534778170,
    Int.negSucc 1122919828, Int.negSucc 881433340, Int.negSucc 115851169, Int.negSucc 69542445, Int.negSucc 3342623, Int.negSucc 1339308, Int.negSucc 457979, Int.negSucc 154342,
    Int.negSucc 59143, Int.negSucc 110159, Int.ofNat 116354, Int.ofNat 131917, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 48866259504, Int.ofNat 185535198708, Int.negSucc 104977888159, Int.ofNat 200192027150, Int.negSucc 125487881791, Int.ofNat 225709730054, Int.negSucc 155105785297, Int.ofNat 253633781538,
    Int.negSucc 185644399129, Int.ofNat 270027492043, Int.negSucc 204269718816, Int.ofNat 256596256429, Int.negSucc 195303759545, Int.ofNat 196317904962, Int.negSucc 146532027522, Int.ofNat 84977123169,
    Int.negSucc 59983719543, Int.negSucc 54918610163, Int.ofNat 38497590773, Int.negSucc 169752933771, Int.ofNat 103266236144, Int.negSucc 196367458986, Int.ofNat 96800140616, Int.negSucc 111733489728,
    Int.ofNat 29505694318, Int.ofNat 25788039234, Int.negSucc 33174063525, Int.ofNat 106647693318, Int.negSucc 31897308008, Int.ofNat 77427575455, Int.ofNat 11328667454, Int.ofNat 3671323591,
    Int.ofNat 24192861945, Int.negSucc 25068169507, Int.negSucc 606589337, Int.negSucc 13343646367, Int.negSucc 10905579404, Int.negSucc 4008549691, Int.negSucc 4370006961, Int.negSucc 868890557,
    Int.negSucc 702914239, Int.negSucc 91182129, Int.negSucc 56725255, Int.negSucc 2869678, Int.negSucc 1146595, Int.negSucc 422808, Int.negSucc 177358, Int.negSucc 25491,
    Int.negSucc 83080, Int.ofNat 105332, Int.ofNat 126939, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 136863132545, Int.negSucc 216669017671, Int.ofNat 267194512169, Int.negSucc 206719551891, Int.ofNat 245890949472, Int.negSucc 184247742350, Int.ofNat 205350724355, Int.negSucc 145211180508,
    Int.ofNat 140543248730, Int.negSucc 86578757454, Int.ofNat 49952030422, Int.negSucc 10273268600, Int.negSucc 58802227290, Int.ofNat 72446130996, Int.negSucc 164129994834, Int.ofNat 139249100921,
    Int.negSucc 231530864363, Int.ofNat 162457808468, Int.negSucc 226480648445, Int.ofNat 125066703755, Int.negSucc 139190860920, Int.ofNat 40730414168, Int.negSucc 6507417488, Int.negSucc 41699029634,
    Int.ofNat 96895797492, Int.negSucc 68391282956, Int.ofNat 111568907693, Int.negSucc 31935926285, Int.ofNat 51245222470, Int.ofNat 14977005817, Int.negSucc 9710376921, Int.ofNat 21292234679,
    Int.negSucc 23257656846, Int.ofNat 608827246, Int.negSucc 10817922898, Int.negSucc 7294516881, Int.negSucc 3051046233, Int.negSucc 3060838940, Int.negSucc 644369623, Int.negSucc 516538107,
    Int.negSucc 68341964, Int.negSucc 43912603, Int.negSucc 2301555, Int.negSucc 925043, Int.negSucc 259436, Int.negSucc 288123, Int.ofNat 92850, Int.negSucc 138666,
    Int.ofNat 91701, Int.ofNat 117536, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LL_2_r3_e0_M : List (List Int) := c2_LL_2_r3_e0_p0 ++ c2_LL_2_r3_e0_p1 ++ c2_LL_2_r3_e0_p2 ++ c2_LL_2_r3_e0_p3 ++ c2_LL_2_r3_e0_p4 ++ c2_LL_2_r3_e0_p5 ++ c2_LL_2_r3_e0_p6
private def c2_LL_2_r3_e0 : List (List Int) × Nat := (c2_LL_2_r3_e0_M, 6041987777406800)
private def c2_LL_2_r3 : List (List (List Int) × Nat) := [c2_LL_2_r3_e0]

private def c2_LL_2_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x2644340fc665a0e27 0x2b814e603194ad8511150 true 0x753fea5714fbfdad44aa8c9300869301606501a0558c2d7a3042507966a028a6200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160fd3ac95d018677f485e81338d295ad15979a7bf2c9609af60d92d7b98850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c5dd565a525704a1e15977aff13880045133aa810884b0eb93c0c6bd7ab1e582000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c7bac00c5bf3e5ea364dadf4113f883f76b20717437a92be41499cb896473c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e59080943660a6c566fba52decbd5cb0ccd98d406f95495f3cbf6cf49d7290a3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e5ee0f69eea9136a327eac57ba80dedd4abded3b7b4dc1e29950315da8ad0280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013b3c8385b17afe440ae8c6996aaa728c91b4d478aea489c4e6d627749db41aac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c7e9860bc450f3da6bd64ad0190a5bfacd45738f57f652007cdad8040d6a1e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f19c9f7f088b19c1a9e26a61382a23c97ac3bb270c50c92a5693ddf243212784000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf3372051ddceeb1279afc4ec59c7edfaf3b135e8a4c8b40a911b75ba07e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073a68d50505bcbc87187d67cfdf723e29bca6f567b19041901add07f4b6135c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001174111490b7e4eaaab46adc16e61c2d9ff50eb2fc7e2cf32550260e613221000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002520d56a3e51f8497babbdca369c6aa6a85262ec62e3c65731e0260d863525400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d1db83a665311d1f42b00261ce34655c8e4af101378d2392bdc30b1a96b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000864b24207df09fd5e68bacb07d5c317ae60c2838f52adc3edd7813b24df7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d4a1c8e457117cd308ef7356e0593c2da9d90781bdfaf48b61e93733418000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016223538d4f5cf4013b454b4dca9958fd40ce2841085d676ec5d0d167831c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059fe5de185c14f4fc70369c1f03bcb3159f00504769c902c9aeb7eeb4f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ba6964b9310381e7f8bef5319283a1a276673a95ff6cd5e82a87d6aed400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbaf596043e146c3605826fb682a63eee5388ac7c468c7a65e3042be40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419abb2f494520b1b8ed93354d060a145cc55aa68f533a5c318dfe15880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015aea96ce67ce07e34f2dfa35e6a1bf6171237ff0301da013ca82f890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c308b476b4294ae3384f1e971f92826ea1b60fe8345cc37613a347000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c39a4ad191b71f4f07cc2938726c12304afe4dd473eef0e9fbc18f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000450d97ac980cdc0b149492cd9d89fde8eda60ff5cc0eb4b8ff81e18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c648cfe58ae9d47f86dd2b9235ea9bf440d56a8beb0d79973bcc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000312a83952d17275d9096ebcca318817c3ad7a2691c076cc768ea60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000163b2008e94ff54228f34f9642b8e0d0f43abc5112f8fe88b0e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9a4793d6d7c1ed232e9815ad96b031c02b0adff96c1ec64a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9a07303d390a718d374cbf44a24374719815ecc1f6daf6a88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3b3596410455f9c3f909f1f34d418bb7f5345c1b2a7089140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068229bf67a3c41892803b73708f37a588ec99e74aa309e930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044550c9024a1305500a2a4ddf64d9560cf80b0cdc70a85f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026e26b062dc28eb6a5e61f029847966589afa0f0644750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b7a22c683aa5bab59d4a96ab775658ea73c7bbac07c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b44f098512dfb6777778f0a6bcf4119aae075395feca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fdf844a399a19f0fdbde5ecb7eedee13119eafa9d70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028323a6d01f99880c80f60d332621769beb9c2ef9d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7dd8e7f5e9610992ea1c35c761224dbd135d3d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cda184a4b21be7cc12fa2d112219cc9b8b1cd2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ea72a1ebf450735d9bbad898f80e51af403398000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbcf337cbb399c5be3d58aea1fe612350f3b780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001effd46d0cfe73f9a2c37e1b2f780122cc38c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143505d8a4c3352d7f5b2937de69d5d94eaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214d6718f6da9f266671c6696776608f6f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001513cdb22f94f08ba44e5ca38f350573500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019556bf3044b3b3d86fb9dd1341f365800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f958a543362334e90827a061327d8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9ebfb2d93088ffea203c2e34b1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4215f0e5d74b708b21bc9e2eb1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd2100f6dee16da76181bf6ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001653a43ef2467e5c6b5888c4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d14787c34b5b1affac1ac2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c205c53847774f10e88966000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038fb5f49ff1ce043a2015 0xe9f12ed8868a748431fe86573557df7415d79ff14509dd420dd2b24bb80ce9aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d1c7e5f0a1c874007e0b84d50591717148d85d206822d7df23ccc6912e88640e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b20fe0132395a437dc81a98d34ce531e14e6faf4a78fb043d157b458999d2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094c81a0d950607204b79807d81230f5d98ad88cb1349c375b3fce85ff969afa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000755f7ff771f1e702c84eebca59a1aefdbe30817cc3449597e25cba2a9853be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001241fccd87fb9b8d3847fb39854062a78b921b459b97dc7e279810c9c293a1918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001649752aa3f686a4adc94445764bf54fee00a3a134cb6568fb2f9745049d47400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012663dd666febc3e9fc54799ad3bcb1aec78b2533a5430c053e86336829ecf2c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee196ea879e7161bdc038b6f3e2225e15945ac95f040b10c60818ec623ebf40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b062582c761a1b5a7128a465faed020269d965df89362464fef8ad46a670ed100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d6ffa83be7b78d0f67fb83d4955ae2af916143f4bf41b04f4af8d229cd7a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044a558d5437d1e79c43d8f2547e87f3bc263ab622113b66d0fd5f8da920c8980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7851c8bdef958b450bc8f9ae7914a5964def44210b4c4bd6fc0b6b52bd680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012664190d6b370030acf115af0b775aa58463734af348e0dd4b58cef632b8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b148f5bce3ff4bc531c103d5c6f8a7895b43caa7e97e01e3ef38edc26700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000389dafad0dcea59ed1cabebbc1191a2612dc160f15792db626e4125f73f31000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5b489df29f7973cb9ac370ac0aaa10a8910a6395ec73e496dba2f504940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080c2e9ae40d5ce0a22cc23b83f738262de05535127cb32301972017a45a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000231d05933c0ae778a9223a70bb772f12574894b5cc58bfe27240bf01700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd3bd6156b63f72818bd143255006b521be0c3f8c26485f5ab2147214c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044c8f77d8c0f6ecd06f17f293560f59a0b965b24458b40b115ea384280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123dac9777549e19bdb176ae352e6aa9b276c7c8b4d66d225e7dad8df00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006641299eb183544ca42a80a84e3416db66bd26719dedbe1ee5c300800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b1f3c8276d4084a1afd98b0d81460a6ac0af0c14361d21fc89c7d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074e1a799e785ebf2a2f53d5ff736ffe8b8b831d45a57a88a25024c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f022ab3bba582adfb23cdea4d54ac39610fa94e82f1c3d97c6dbb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067a8b48c698985e6fbc17e167ee88c1c4872e61c476aa9170daf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097c79b3e097582f0ed4995e9e566d6975492b75446a35bf4cd680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047b99e2f5627cab65e0b4f66819a8baf654c2f19d3766fdbeb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bb4f0def27c852790898c792dbe9d4f8a7b21e8ad2ba97790800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026cfe4994776993178caa6c57a1a13408bb8b96333c185cec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dca567ad822c58a8c53fe84ccc89af522ba06a14ee8889d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001069df9f65771d43b1f9bb5a5666c264df0a2c5259e5403c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000938451112ea7bfea6c4f08a5783c8a058ff565b17700c2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005677f595272a2adf0c3cd344f597f42ab2ca0658cb3660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023b240ce4b75b16221ca2760e74dff4a2b6d30171eb4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016023b87fa1025e3b1df7468833a49ea14cde806776800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b12e54a807ed9ce7b9b9e2b5c764318c6e6cf4bd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044886bcb512d7c0b7991a85129bc09d4a3b25e0b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f59fc4d3e2e5e3df2b6ee361f5bfed03cc60d1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0ad187ec720b3599e53018f637122ac88693b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a76a97e74e9adaa18745f98482ccb31ca4a058000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115d25bf69159c06d9141a3cfb4794cb4d3f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002181c1b2893d16f2718d9e46bb8e233fa7860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001593873eab6e5f30eac706f197a153f2ea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e57e5103da9f11211fe6869262c7242c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d720b997bab846cad0d5566fde4a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001390e625dfb4c76ec7954f7b4f9e006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c858bb5c62d39b5314134605482a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c27825218de271d98ff76d79a1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd18c344562ceb23b6ec4ee84400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014792e71572dd23feb203edeac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002426fa8dfa2d8f5568b83ef70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dc79f8a3541ea21a8ccf540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429c40ef08d54352830db 0x7a15c2d900642708cc14bad6ec50d5637b51fc369f16155a502ec6182a2714aeccee1787fc3227dd65f38febcd7d80e3e73d663b 0x107a45414c01a36a302fcf3822a493d5aa308dedec72a953f1712c1cd8ca02383855d8cab48f54238acd530091a8cf7579ee16e5f,
  BSMonomPM.mk 56 0x305a987d4a70f6eaf 0x230f7f59bb76fc070a3e9 true 0x144d7827069b4d515451f6ba035fc03ccfc4eac7405f88252e66ae94992a8d89c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028ac2196f6f8926924f3fae26092615ce8370849e1efd2ee02c7e02e9ef69eede000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b909fda42ca7709a6004f4f9e9290de1d3a6746a2f25400f22d3c54bcc078e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d12e06286833c443e62425574f48ad014a1ed331df82f81dd06cab41803d6bb67000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b852fd4265442b4b7880e7387fe5f22667a70b5b3e1ac82e6575685c4b46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d5c66a20f1dc8b6f32bcc764159c70083c48cef09736b4a53df47bfcc6ca5fa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017bfbe388ba5c461e4648ce8cfae73e52fe3b2435ac43fea70758ae29528a040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a34f9ee0c069a3f452781f20b6c57deecfd7ed1e8172d8167ecd45942f09b3ad8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021510da7f2e40ca8903b4e6765ccaaffc90bc00786b06950cadeacf9db9b9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fceb743ae822819dc064cbac5841da1e6cfd511d692c019ef571b8e5011038b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a096964f96e2fb1c8bbb3f3a009841c5e23017e47544e78c8de31806d74b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000631b6067329bf7fded8a3d5ca1428ca0ddf66b9d02bb505095f11c483a2a4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cadfb70a5fa5ed40701d0f233cf1b8696f7ab306038f0286849f24a5990a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001abfcfd3d7ba95bd5ba284f862792c00fe4665406358b6ab80338a2aeba793800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004218d0eef207026098c80c598fc93444a5d915a306d9b2d5b3f2b4cb7cac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052e4149db7e1c843329e55b887dcd6ac507f913ed4e702d470ff58cf6984f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1ec6c81b565d7e564ad9ae1638c9c711151d954af038856bd68bdbf47c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bddd76c762e84d8edf06adb910b214bb09309972efe0489b687a2ee81b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002836c98e89d1c018e489c77994ca9952b30efc4512d73f943cbd07c2940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001488f39481d6c45a8c78ee040155cd345dedeb4d931c2dbaca3e332ccdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fadcca88acf94498b2ddd62474d455a67cec885b538d132ba24f0e1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b488823508e22bb557b8728d102ad7c28c20adbe3d049e73159e55e3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077c5e4c7323705ec7435546236f9d4c0a406044b72bedf30a988a680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c28a7c79b1dbd4cb55fe4cacc1a3b342de57da35c8bb8c4a55e80cf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a63df65fef99512f4b908b214f5554dfcb4553729a86db33ddcca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c2485a7ed06b5a162cf1828d1c6535498b91b1621a907a8ab75240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c03a158b71f791e42b99a4ffe0a9832f0a3ee3ebc0f2d9b5bac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e79f3169144605b0332fdf731c2c2c3d1506f794612d6971193c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056a8e723ba83f8ff10af8c283dafbde98c429b6f7968bbec510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007430d018e55cce718f9c40b1be0f3258d79eb504436c98f80800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f53ebd4fa7f3fae61cc6ab10ab65a202cd23d18d06d5229c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002defed933e07b03a63cf56605a8d3b30a0203007968e56afd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142f12c0e65a9648777969f6c2d17bf6a5c76007f87e0124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e43b3280b705e68f47189321fdc39f8e032ac86bdafb3d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b1eea4919631cb268ac1b6611e9e4f6689f81d4ea20200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000374d365c7df60d3cf6a04a61f884511a1f820b7ac88e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b6f04dda318a73fe7233d8c0fef92f2300fc8ebe2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5a4a09dc26c187453740a0ed4f54e1558a458eb6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055d3853034950a0acedcc94412430e03a1ff898e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179ff33641ff75d5aa380b1cf5c2cd416d069c30800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9d671f8adbbd26063c283f9ff5541415b60d5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000284f513aa9b7469c3dc368efd1995e222e873d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015d955e59b24300e870aa1f1a7f91ae5551d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032346fe71afd356b3c6384db1f8bb9f92cfe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b33442e651e3540b224433ad760d64813000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c715b80d14bec6677cfa0a0c5930018d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f30c6cfbe74e98683c7defd6e1320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bfa83badbc1c5c3057aa0de45d6a3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106ca4f77865e530cd5cfcac10fd9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010de9457a87379bbba650ea63ea2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001106d54885cbc5c2443940ec2f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019e82999fad3c349561ecd926000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dc0e9970e9fbea3527a0fc200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027ecc5063049faa930a7a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e93c9e638b612a7c78ed 0xa34ea37fa0512411230cecc6a8d6b7d53d20bae78edc92980cbc8126eaa282bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c7f58966642ce42e9b699fb417bed10ac2492f81f3fffdec1fb7cae471f90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b0753f991e6cbdc8a4409d1d250e4be9d9932c6c40a63cd755fd7250d7673b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e84ec90565836455bbed18452c70a8fbb7c266dc7523d959c02747398bb2dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143ca3771d10e1c34c39b6fe12be10afb294ddf94ce6393078133044147ed9d4f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f37de782135da8023691a530bb9053790bf6a7ef400c8b5b6fb9cc953febce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf862731876d0404eb38888ddc423e0eda2276e75c8f19ba10f0b97fad1baaf4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8d7917e1553f41aa4be00816ee046b8684852d1b2b1b762a20d1c206f3c98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000159493a34ac679de39c08be37a4b94e0a61716e4136211e8b374cab823a15a7da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f6ceac376f08881e1fb1890babf9a7a24cc15ee8b5fbe0ddf46c0072a7a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a665d2457ef389eb94c2b6d927e12d5b55e4b13c5e208918384e338bededb06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000132d8938198f48da3e540e7dbffc29cf7e735b516de9bf0f30f29084d418740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035ca18692cd8821fd845fa93ed4556e5711b187e56aea0f54f350e3a1e86cac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079597642fa4e42486e74f7a6f64315f3745da67eab757eb2e2717d09b77f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3ec9811142fb5bd83c90ed358719659d41f5dfb1c2b16cc0152f3fd577180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020f670ba21ffb89c6b152e2bf2ffb8b72b96bd690e7a4bee5707e61b04f9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020855eb8a4634b508be47e5469e786327b699cab94c2921e979bfa3045f880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006678edcfd7461b1ec8703e5047ef6ad78f8f0126b3aa13ac6532dee609000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000409875b7a056f1e3f607c584a182243732ced5558c880df083006cb6bec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea9c91133df437b0af086ca4b5d4005dfd4ed86236e494fc4643e3670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c750dca182fec4e6cfb19f0c129c418434e811798e5043e4e16b3508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001941d2e49811d9d0d36aba5b00fda6ee2f5ef1466d89f96b9aa0c68d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000725c2080ff3dcd1e9bc093da6c24db50073a97952672d9669d9634300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000213db3d42b376bf4821a66b07b4b158a5cff5691b152a9f23e0a9e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000685d33c4530f587f91a6abcb6b11484eb7f63458ebf464ce3840fc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021cb5cc7bda42823665fb56764dd4d87b0305c642b495f4e13abc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004acc060b82c34bb9eb8d412e566ffaaf244c0b2c4cae7fc515b5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001abacff8b1984d3895de174d95ade98b6fa28263e9a171a475f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a3f3309effbbf3184485f9e12982e62044834af3ad874c0b648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001082dfd9ce0ec65b1890a83b23a56edab9a8c06ba1306fe3e180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d1ac639b6b53cf2ad6a98bb2582f86ad2360fa526dfffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f8868e63c789583214b33fb8b74d79389512d4db3cab24d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069910fcca52c6687f0c0b7c2b6594da0402bdab8aee8307800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030001d2d2c1af80235e98403d2eeaf70c08ec76ce3e4ee80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cfc86a450fd02efa525d92fe955f8e7da10e104013d78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e019c296b988869fe8f39db9e2f5a040c87b59b4ad5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062ec3b0c42c310cc66094667dc7722dca73ae76239b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000323b41f4417c0ca99ae67202e32fe162752b39b90800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000103269f125c177dc206a8c2fb790ed7d0e42bc63080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888e3e23c85e9a8e4fee4125911ec83efb000d0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200bc20973cebd8e556fdd08efcc43133026b08800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114632589948b5686b9f2c75a815ff7fb2884b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002edee2b3cb8658a6f08f8be378a8557e3d64c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001971d1ff5269ed2a77cc6b73fd7ce926d222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000315e09fbcf5d8ce576d940f5941a663e26800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa3a38d09ce4f103fee5a7b1e42bdb0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a4b4d0b12ff8300549adac04b7bec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140c98a3822a6629c8822dfa1f40ea40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b26eae546b51ce52fbf8e7a436c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000edbc320b6f3cfff209a6f895365000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001246f6d2c355b0404a1eda646800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001742f975c3c0bbdee58c6475c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250a8b2002ccc99d85af47f90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb660812ab56cd017e626200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003506378ebb1f29a6539ca 0x16e5731e86e7000dcfed3f51f568a26715996139625a61142bc1094fad3ee6319d3d90e1258b08cd4c739ac9772e026557bb9ad0d 0xaa150d6a5fdaea26ee430d563731d6627b9e209b905983281ea049559f75aa8a464ad2a575635da31998f5026d794524c5acc83c,
  BSMonomPM.mk 56 0x528c688db31ed63c7 0x15a8c62d264b3350ed9f1 true 0x234b0fb32b534364606655252dd56cf94f2ead96b3fcb19db4896ed01d3758799800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046ce0a34db5cad37e458204ee19f3da5d4a01b8f5329f2c0622ce615f3838dd2cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001271fc3fc6e0dc17f3c2fb57cf49924dcaebf3b925d74fe2f1be3968ef205b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016caee62f8ef52816514c7f5cd33400a75242266393ab980e19ead78308c729d4b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5e105cce22d503140e4197c3e9985ef87d475f361db74e1aae1a5e995aa370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d1b789b51f9c253deaa97066e54f4e85edb25767af7d383e55b81442de428e0b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002635c000ed0e30012cdb04534a14e1c6ee0bdce6a7eaf788cab8e641321fa1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd33b3525db79df79251c5c31b28b045e1f0330f3581e15ff76eccd762c7cb078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035d4233ebf3e559885f93858dbbf07dbfad4d84210fc3e88ef8ca7d444f5e740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001baec338943e65f1eaa8eccbc1cb1392f85308d6d67b9dc7bc6fa1d7744fecd68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a3d34447aa5114dde64c9a8e2389cea97c50727cf3a5cb79cce939d6feca600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000add3645dcf403666c8c31a3dc667ad45e4213e39a3df721abedbe802fe94b3b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a6ed105dce18ecf5964d9107a7b778d3ba65c4b66f7009d72c06eea908c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002efd141d6a82e633d2ed9f74533e58f35764f2d6ed570ad2d7131e44515bc6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c132b45c263e1e8839e687a48ca2b966878b8864857079cd183a5607016000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091d5bff5e301be42bc585c55453ff5e3d9f3a553763294a42558250b2c0550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d11b7935903e584c083c294f136c668c7f8b874f5fcc3a6de1148c5918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014e8f6fb7e5a0c5fe13ec33a2f036543b047e63a2771379cda7ac8cb40a28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000423f65fcf29cf7288658455da771e8e9cc4a80fb2459a830811b3eb980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000243d944be89fc131f45eabfc4fe968ded3c41bf2f70e37becc95595a6da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083bc5ffa5d7bdb9074aaff64b3df1c6c8112f827b518dcca2bb94f230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030394852bb5c2041f608aa958039d0cfd585674f98f05687a63dedbce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6b99ad52220beb2b151ebabeb01144bf4defc159ad24a29100c11800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031d8734e1f6494f05e2ee5e63eaaa992199e2fb1014b1027cf607f6080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e668e1f2b48d991d605578e883980bfb55407a5f092b0bd2efd660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028584716d0ef39b4a0e929fb8303c403ecfe224e3b6bc6d56a24470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf2d8650c9a995812da8f5d576963f78d1d2a05e931d257e0f3400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b27f7c087be61ada208c8b69c289529fd52c56c119d3838fce1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009142a054d0bbbf5bb20c90e0ad0e1403cd09e3070819b6e111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce82cf7d24fff9095f657b7cbbead1257868a939c659bcb30b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f98ad9b1d1a76b3bc1e9bc98cd35b03bb0949b21e0664250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051bcbe4d7a35b602dacb327ec2e7974e039ed33fc8560809b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220f1d98a579ab9ccd065322e3c2db99d26038ece3806f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001967a31e352dbfe5659db27a994ca9c6c8bdef17f682a7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b55f87f0e0c7b23be4c6a8116dea0af672d392dd86fee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000628fd213fa3dd4c70bc1877c7d03c0bf47c6416e335040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e9cbb3de85f7bbc51dd79d2de42226b76d925db6fd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001275a0168dfc792385267bac9408d461a1e3234a60a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000925d205ee560fc634553bd905cc2d49763bf53bd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a218162fdb18a69a4e205364e82697de717d40ed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015995740e444aabd2db01a1fd3530657460f44200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047e0312d01f958dbc4add903927d747932cc05800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025952c4500c34b29ea2ca06a3615f2ebdbab400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000597ef44728077547026450e0b2ec9e36233a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f1454b5f61963060f43ca4d6ef743244c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f4a364b555366ed60a31b4bbdd3b155300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029fcd21083a972d230ff261eeb4c9a880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326b13bfa5763ede18ebfc7f30e49e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ddbb439e17d60e64665ee112b93800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ebe29f43cce86b94ea8cde7b179000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d3045346b6468a74c8085d6ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218e44cdb44b17ca258afe7730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026f1998d4a8958acaa284db200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018adad25139c9593065dfbc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020e67dd07ca61ff3482ed 0x11c16f4faa80002346a4d5f7639e7f0db51358b9b7cf1374947d9f3d2e1b7220240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024409a5496704ad5da5d7da3ec761c1af555f20fccfa31f7dbf3f96daf7eee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba74f993870b6b04aa1c0fdebbb01a8df88b186cb22156b4a6e9587e716e5e0ae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a5c3435dfdf35f242b3b0bd52fb9e9a5e234d9f6e5ed54587f6626511b8b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000234e8de9a89fbf8e3aad08516c1a5c0f8e797c15ac31cd23bd7e5ed0d263ff72d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186eb4da83b84d877e8891f299ea8126d5b081b401a73c7819ce163462852cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030df29fa1e5052034f2c1865066b3a0f0c3d9b6eb73bb0ffe191c4ece0a61b5540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031429f5d051c62654ea6982768d2e846455644573d6b1701f02342b184abaea80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c380c40c2be9d89bfe4beb6ebb96a78f27771b5f3c3c2263bdcaeb937e294700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032e0b07d8fe9f76129e780d03b929f6ff00a14ff6e2acb1b1afbeab12af14f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001239fe8d9bf37313198201c15f3c4d363d5a6266b3a3ef0f1bbde7a1d81c8df80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f2ca64571927784757aa94e39115aec04f910155041d5c16636caa431ffc5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e6a4745df93d891d37701bd62eccfbaabdedbe90ff57fec79770c15b69bc200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c60921c60e52e9e817696408f207dcc449e960e47991484bc662f0c891808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001586ef8372d78511b4332fa50f75aa8d20791b70a91cf282e61f1676e0863c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035fffa593c19879ae9b4ab6db71f37b96292215d28f287034486879c6e0900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003942b488b3ed4b361ee76198308bb916c25102cc76026dc570543e09017c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8803b1e34f33ac2d3322d1ec59d0e536eb635b8eb03abe7d7a0df88cb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071e963f3432b35d684edbc6ed50651cd466eca35df4556018261f081b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001833229bbb664fb0edfab7f6302d6bd97ee02b303e4a751f685917d7120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acb1aceb737c6c054173f7137b3b8a40cd81e7b28c5bfb162fc41a93e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029d526ab769496fd244c86640e8bb9cd394ce55ff6533a0aadf3b265000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca48f7ec3a5bb0020f161b72e99649bc6bd01490928b7a5c60b4eab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000373faf1887a0fc2f00b9688712b656100ab592e51255b27cd2345e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8e00b03d3228fd115423d09c4d89aa5a1e34f7591d5b249c7b7f7600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000385c7fa94a84e2ca08eefa495ce6a9bd2a5e4e5f8d6e0985563c8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084af46463a5a1d56ac467f95d3e12721e2ce4abbbce22d7cbd72000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cbad53b4c18d4009430e6895bbe131523f8c37825c0734fe57000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b0a976e319b2ad6861dba4a918e9247611bbc4a69f08e342370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb8f82f2624d445eb3709e37b8fbf8a94760bbd79c49ea9df00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021779c063cc19058f2f7e837f0428a661a6d9434d6a3f600ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6d80bbe76119b657090f8294821202ce2af7c64bf83185600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbee0f71c9b1941a39914cd807b48f7a683b12de5c1e45a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005122671658667d2bac8e3396a70eeb8d093b8da6a9854b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033a4fcf4ce64de438b4bfabcd983a533c58f3d8f8dbbb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c1890cb7858b4bb73b707989d8dda57b0ba5ab6bf68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b05a14e21e7c8cf68582513b8a92460113d2cadd8fc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055809504acd18d1bfb38b7d5413fc02a228fd9862a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce22746de6b57f96cd1ecdb66e2d2825f127198b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e95443c4dbe13da47632ec9322c265ba452188cf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039257c1328a18825b74972a3224d48d70354f768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da44e07251f9cc1f94fcf5363e4470a318f778000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000538fed98e4362cb923864005d605c72006a78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002be3aaae182b7ec9a98451b465b33fced4720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005802908bf83540380c6d6e4e38ddfe0259000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e55063cbd694c880143cb41962e120ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000418c989cdcba4644e669b18f1996e928000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023a910c4a837b42bca02b5816c455200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025d06ce1e1cdcc5b164c66ecd91e180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b2ec6dfab19f3b327fc04e5cb15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e2798236bd505391fbcf91d8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d99ca526d3bdb825c4a7bfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002225e9439d97f255d205ffcd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a18ac88d4a208b80fd16e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca0bd8a8dc17f631de62 0x27cefbc88793a32d20aa41081709395586b26106210d7b65a357b6b826455d334488c1ffc7857ffc86b7db7596cf49849b92a30c9 0x127e45416a5fb0513b01af5e38077b0985074c666100a5b14f79194b3f84ee46e06d8d75d5705585311f7db177b28d6f5dd2938a0,
  BSMonomPM.mk 56 0x48a13b768a6a9233f 0x1359291fac7b939a46298 true 0xf9837a6c3210794f1039b07f43d8f6784ddd0c02fa0fd71d260077d488aa723b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc4c931c5d0caa940ff5138f31d647ca90e9f02f79d26ff28b8535c0b8b31000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5362d71b41c5d4321a669efe7d0551c51bb9f92f99e2a08ae10357b9b3b13e48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c22620dbce807e9d73aeda40186e6f00b0ed05a39e139a2fdad5ceb645122b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8fbf17df6798cc7e901e1a4f2ed8f3966bd0aac6163ce76d3c8dbea907c21c38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e00587e511292b889e8041d9ef1df188898a655737af4c4e3bfc3280b37a88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c13903ddb0252bead1de49980429c0594c5f72a28e99b4b48790350f8f42eeec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152b523651c32e7b42cd3f4e6c7ca536d743d51b4ad096ea782074149ce5b11800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000225ccee81e3b288cab35846e3d86c83f0425e5e2c1626243cf2ea1f9d1663db0a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017275c5839ac0ddc09d9186041d7c5dd1b93c19a62f917d62778564cee5e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010bbcb0bcdfe95f7b56bde8db9c1fe917f08ddc20ed722ffdf7b24d010de6f8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef8c2eb86a8c84c0c382e35c7f06cdff91d5fac5bfc0cc145d73062751bcf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005775b969714f482a54e1d5b3e9ec1672e535324cc938e27b994cc21bc68fe8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064115d3bae461ab00af7ad449a5977be233fb56b522cbd234e326fb9e422800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141ee2bf92e1368c7e516251485a5a4c6388d7812e8e3009728e48c08b75e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca2833736e5dbaaca040493f8307f5e768163fe10403ac70bdbd2695155000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036005aba4d34f5ce32ef80ca98dcfd5a07330dc1cf0ff61cb672e196514500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d8ec82411f6e48bb02ed36f5eeb6d91bff974e9ebb08934e62838c4c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c651a9c34b2c9da5a4d5f108e1d37dd9ef2dbee0b80acc1ad213d39d7a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0abeba5ebe645b7c37fb227cac13f5794b19112920bc164dbca42ba80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5cea22f53bff60a3fd779636d4c7c6261f77a57ba1a958b7cb8a455c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019536838e376e25901554588824801c9c2750ae5ab3fc54b414ccc24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3f53f6d762dd7ae5147deb0c19d1bc3214e9fe7c531ab672a016478000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d9dabd21b320e76afd35bad09ac8f51815e7656d6b7fa413bbb510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4b09f19340c5e7009a96d0feb80c27c332b52748ff4b727d520f88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002501201a6d04f9a78cb22493bdc1acec169bd1f8b28d846bb125f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082d4c71c955972b160b96feb3ed968bf37fff00d566d1cc95be0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8afc24c68f108bf68bc853243e28b2dc2bb65bb887af114c0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa552d77af9a8e25534b6f0e06178f0ce5b8eaeff6230fe27e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013ad9e8fffbf3d02608e1c4e5562d1d2c8fc539324560d6f3880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021955bf6f64acd3c14d3fd20f0aba2d0b95df0363cc77238a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e834e270dea03073f20fb69b1f3979e8fb001abcb4d447b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be3e6c0e8be003fb4aed9a4c28a4d10869718c74645eefc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e3d0dff0d09f13f17216c6ef0156d6e13624509df1007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034bf59cb0f0feccb5a2c3be82bc935c58d8cbf7b24dd1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012f607582e892c4090951c703d8dc95bd6377278b3e34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5c8e0de97fb062b5927743b1ba0ce56f55b02e9edc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004718b8501e37ce5883ad92d89ba32e6290317d016e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e11544849c879fcdea835e38e9118d30ddf88dbf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca7e319dc599bc94e632fb6f51bc9b88c1415dc500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c253b517048d06809de2d14a18d5179f5dc4b48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae97b4c34c49078a5d2238274e78fff21fb83000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059147aa473085cd9552d9db9e6f799ecdb7900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029d09743c1c99dd41d6dc141e0b840d377020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f50c61db7c9c7f4995b4450da4852ac55000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e92e5fc882b6c4ea08e1711f4643134500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048a0d931ed1e12edecd58bfcc26416e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000267b68832feb97be012835d1b9d317e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bd9fc22e0e1335ef195e5a2b2e5480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe7455397224c7a4fe3eb1a93f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023dcdff40880e1ce18c80d2bd68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000246a857b74d4e2e448a7988dac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002672a123b68e941515e6304900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a5c4b140e8a9da9f03dba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cb584a678c1cc6c5e4b3 0x1edca7f8d8c14a2f2dd3229d83a6518f371d940398c281364ee50022a3242c9aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e761e4e04b17c3ed18a5e3a937218f9e258becad229f9b3ea44f487e810f20b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bd0feceb7ba6359cc5c318a450473664147b2e36c88655a99aa2316084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001448f44995689630a38c67a1e47c6f8c691777727c459e49e6be18ff0621f1a678000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d6e2733028d6aea4abf215a8f6b34e0c012d7df939b68110a165613e7cc7d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002880553a9c9c3727b3158c6d276b2525f31935c6aa88b46b19b0607de75eafeda800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000feee6f87f3d952b6329b253f9b42c8909e25223a3c597233e46957918f8a2e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002983459348b1bda352f2b20065eb2a5114831d79b59ba29b0fdd495f3ad8d278a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d0df62c520455dd2be3f5ae227a678677cd9eab156be62fd6796c1ed8c2ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000194d4d3e30a3a27b917ce4306474239c891fe4a73c8826532e81762cbb7700e680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c13b6e78f2359d913aa2034d76274a1a24503c33ec8edd0dd0a9eae22ec100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a04d4bfdd82b7007bd74d293ceb3765d087230c7ac6f7cd8ca8db77e3ba0cf40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2d5aae5f56cacf55982733eac0fc05ec0765e2a3f9222f6478c4a4786728000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bb8ec95ebb1eb01129a28fa8f35aa0579fc2b5a372669abaa620cbeae11448000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037f5e57c58ef4650429d884d496bfbb969a4eda59276b234eb938accdc2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088eb52033e101c320a8de5c9879b702dd191f6329ca4b5d2f8e3dd8e769ae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d782b142a087ac5d4537e4a18f9d03ea08ac21e89168769aaea3c2c6fac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013cef4b2a54684a774de0e764de723a9c8e7d794d266b7ad94f73323c89c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000259c67111a2fde5ba4001780a48ca89d5e738f587668530af4d3f117c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022a3ddc477bffcc48f1a20e0f86f0fb9b0371787aa04127016a2250864c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e180fcf35915aeae5a65286316e63f2bd155fd9f6e4d907a9d1f717000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e81fd02437d424721d416d5f0ae1de7926a1ddf118f2a46f7800566900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ad35763b4e8842fbc314365efd4471287ac9c387bd82cab5d5d010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000308066d31a57f1a30ee487a68c835dec4423e9e3cbf4d81ced127b2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000944c214f442e67dff6ed0a54e9ef4202d8c83514e403e9322577080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000279b327e84b9b6aadc68f1454ea2c0ee1ac31494662673e88525f4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008abadad64ac3479cf13cd58a768fe8b6b7a3955c26ee62128b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019732ef7cdedce8bf747c0eb22ecbabdd2bba145ad08f84ac79cf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006522399377b8ed2004f3581a7f3033c286f30eaf9a4928a276000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce52d620b443f2d8863c3cb3a5fdd81855814d3315973de6348000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000399a125b65168ce318c44a1b8579d2272343afc684159a8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000526188bd503ab585a22160bb9904963b88892a86c32aecf2600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199f14ed33a6544dba3210492639d15bf5ad828882e0d0140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d4e522b29339ac7401702540872ce0e964cad4c6ccf38800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008de71bfd5af3acbaf5a96b4d4a2afd2732a57a3ab4286000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006520328a8fecbeea55685b631520b9ae5b5f1891e8cf600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025f75668b1dd5b8ef129e24e763a8f1978ac17731d38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131eb8b0861ee5eeae9a214bb91d0b74c47b5f799630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c4d2310efd4f3c8334e5dda1a3bc36c98abee7440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c1770e557f885b79c9131fcd150263069f42f1750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000132a7c7c24154d651720f0fa4b9c38bdd24cc660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c1c94402c451137fced7c5d1cf79a65f9f306000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f02a553c3feef61380b6d32c9bbb73d90c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000601d568c1668f740a95a30f40d9f95826bbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e067ef3c0f1e10198a94798d7a49c97bb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056bafeb604925257a147067efbf87e7110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b925ec88e9b63d51038d179fe0c7a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038e8f850cdf2fbe5319d3d8a532cd0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c62a6667a2530b912ea581207098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000249dca6668fb65cd9315e44c4a420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021aac6cc035aac75dbf2c7201fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026a6696209ded49c5a88652fa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221e031f4ed5f261cd08e3650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c7c244f4d115c951d8614800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a411c1b733a8d1d03c97 0x103f78246acaacee6e71ef25cb40408a8dc02f4a7c4b1895168a8261e443a0e51bac0d3cf8cf698b9f778de29220b125b477129bd 0x22d8828772fa27f05520059835d1c28946ef25b7a833e15495f3e9c483c4f1061d8df78afdca2b3d6e2f683dbd48e84f5b6456aaf
]

private theorem c2_LL_2_hne :
    (bsSlice 8 4 raw_sep_bpL_cL_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LL_2_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice 8 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_2_r0) = true := by decide +kernel

private theorem c2_LL_2_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice (8 + 1) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_2_r1) = true := by decide +kernel

private theorem c2_LL_2_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice (8 + 2) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_2_r2) = true := by decide +kernel

private theorem c2_LL_2_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 true (bsSlice ((8 + 2) + 1) 1 raw_sep_bpL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt c2_LL_2_r3) = true := by decide +kernel

private theorem c2_LL_2_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 8 4 raw_sep_bpL_cL_2a_uvs) c2_LL_2_pms = true := by decide +kernel

private theorem c2_LL_2_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LL_2_pms ((c2_LL_2_r0 ++ c2_LL_2_r1) ++ (c2_LL_2_r2 ++ c2_LL_2_r3)) st_LL_ccc2.1 1614696555690114 = true := by decide +kernel

private theorem c2_LL_2_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LL_2_pms ((c2_LL_2_r0 ++ c2_LL_2_r1) ++ (c2_LL_2_r2 ++ c2_LL_2_r3)) st_LL_ccc2.1 103964559771964 = true := by decide +kernel

private theorem c2_LL_2_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LL_2_pms ((c2_LL_2_r0 ++ c2_LL_2_r1) ++ (c2_LL_2_r2 ++ c2_LL_2_r3)) st_LL_ccc2.1 456921663041 = true := by decide +kernel

private theorem c2_LL_2_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LL_2_pms ((c2_LL_2_r0 ++ c2_LL_2_r1) ++ (c2_LL_2_r2 ++ c2_LL_2_r3)) st_LL_ccc2.1 47021721135 = true := by decide +kernel

private theorem c2_LL_2_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LL_2_pms ((c2_LL_2_r0 ++ c2_LL_2_r1) ++ (c2_LL_2_r2 ++ c2_LL_2_r3)) st_LL_ccc2.1 3848390640 = true := by decide +kernel

private theorem c2_LL_2_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LL_2_pms ((c2_LL_2_r0 ++ c2_LL_2_r1) ++ (c2_LL_2_r2 ++ c2_LL_2_r3)) st_LL_ccc2.1 369230254 = true := by decide +kernel

private theorem c2_LL_2_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LL_2_pms ((c2_LL_2_r0 ++ c2_LL_2_r1) ++ (c2_LL_2_r2 ++ c2_LL_2_r3)) st_LL_ccc2.1 21794373 = true := by decide +kernel

private theorem c2_LL_2_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LL_2_pms ((c2_LL_2_r0 ++ c2_LL_2_r1) ++ (c2_LL_2_r2 ++ c2_LL_2_r3)) st_LL_ccc2.1 3917341 = true := by decide +kernel

private theorem c2_LL_2_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LL_2_pms ((c2_LL_2_r0 ++ c2_LL_2_r1) ++ (c2_LL_2_r2 ++ c2_LL_2_r3)) st_LL_ccc2.1 225903 = true := by decide +kernel

private theorem c2_LL_2_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LL_2_pms ((c2_LL_2_r0 ++ c2_LL_2_r1) ++ (c2_LL_2_r2 ++ c2_LL_2_r3)) st_LL_ccc2.1 431 = true := by decide +kernel

private theorem c2_LL_2_hj :
    bsCheckConv80JoinFast c2_LL_2_pms ((c2_LL_2_r0 ++ c2_LL_2_r1) ++ (c2_LL_2_r2 ++ c2_LL_2_r3)) st_LL_ccc2 (1614696555690114 + 103964559771964) (456921663041 + 47021721135) (3848390640 + 369230254) (21794373 + 3917341) (225903 + 431) = true := by decide +kernel

theorem cert_LL_ccc2 :
    bTube2DEq (fStageC2Chunk true 8 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_ccc2 = true :=
  cert_fStageC2Chunk_v10 true 8 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a
    c2_LL_2_r0 c2_LL_2_r1 c2_LL_2_r2 c2_LL_2_r3 c2_LL_2_pms st_LL_ccc2 1614696555690114 103964559771964 456921663041 47021721135 3848390640 369230254 21794373 3917341 225903 431
    eq_pURev_bpL_cL_2a c2_LL_2_hne c2_LL_2_hp0 c2_LL_2_hp1 c2_LL_2_hp2 c2_LL_2_hp3 c2_LL_2_hpm c2_LL_2_hs0 c2_LL_2_hs1 c2_LL_2_hs2 c2_LL_2_hs3 c2_LL_2_hs4 c2_LL_2_hs5 c2_LL_2_hs6 c2_LL_2_hs7 c2_LL_2_hs8 c2_LL_2_hs9 c2_LL_2_hj

end TruthMines.UnconditionalPrimeGaps
