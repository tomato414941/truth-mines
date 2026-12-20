import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_HH_l2a_c7_fst_p0 : List (List Int) := [
  [
    Int.ofNat 748615195269, Int.negSucc 582142892161, Int.negSucc 915525610130, Int.ofNat 1086310118568, Int.negSucc 30335073380, Int.negSucc 655092546279, Int.ofNat 358051023829, Int.ofNat 130212131590,
    Int.negSucc 200267140056, Int.ofNat 44346328048, Int.ofNat 35553015442, Int.negSucc 24836378796, Int.ofNat 4704512134, Int.ofNat 991044458, Int.negSucc 762671495, Int.ofNat 209424056,
    Int.negSucc 33017778, Int.ofNat 2841998, Int.negSucc 400407, Int.negSucc 163343, Int.negSucc 18856, Int.ofNat 171750, Int.ofNat 140545, Int.negSucc 146131,
    Int.negSucc 6019, Int.ofNat 178553, Int.negSucc 109185, Int.negSucc 169965, Int.ofNat 74347, Int.ofNat 59064, Int.negSucc 8953, Int.ofNat 56948,
    Int.negSucc 11034, Int.negSucc 61038, Int.ofNat 106353, Int.ofNat 111391, Int.negSucc 350382, Int.negSucc 647967, Int.ofNat 250440, Int.ofNat 1776892,
    Int.ofNat 1656811, Int.negSucc 1312757, Int.negSucc 6345050, Int.ofNat 8601025, Int.negSucc 123466356, Int.ofNat 722079657, Int.negSucc 2618422082, Int.ofNat 6117743271,
    Int.negSucc 5803118693, Int.negSucc 11127032536, Int.ofNat 46046114662, Int.negSucc 69164092375, Int.ofNat 48890610575, Int.negSucc 4209235769, Int.negSucc 15214113155, Int.ofNat 3672584707
],
  [
    Int.ofNat 440337700767, Int.negSucc 207395245820, Int.negSucc 667905641272, Int.ofNat 421888463000, Int.ofNat 274950412039, Int.negSucc 332491688269, Int.negSucc 27707555501, Int.ofNat 155883542969,
    Int.negSucc 41938396572, Int.negSucc 38222498094, Int.ofNat 27507400634, Int.negSucc 2400945558, Int.negSucc 4462567170, Int.ofNat 2594357003, Int.negSucc 764016064, Int.ofNat 142727548,
    Int.negSucc 17328085, Int.ofNat 1269368, Int.ofNat 13441, Int.ofNat 62478, Int.ofNat 18928, Int.negSucc 14234, Int.negSucc 63825, Int.negSucc 38786,
    Int.ofNat 63943, Int.ofNat 10878, Int.negSucc 50149, Int.ofNat 48125, Int.ofNat 35466, Int.negSucc 66160, Int.negSucc 8036, Int.ofNat 49211,
    Int.negSucc 23808, Int.negSucc 27092, Int.ofNat 44270, Int.negSucc 25889, Int.negSucc 108146, Int.ofNat 131097, Int.ofNat 355665, Int.negSucc 123476,
    Int.negSucc 795776, Int.negSucc 329557, Int.ofNat 767397, Int.ofNat 1523574, Int.negSucc 7448452, Int.ofNat 56557732, Int.negSucc 263978631, Int.ofNat 844281559,
    Int.negSucc 1787306691, Int.ofNat 1957893190, Int.ofNat 470156984, Int.negSucc 4976680636, Int.ofNat 7922759924, Int.negSucc 7488047071, Int.ofNat 6363846740, Int.negSucc 6673269019
],
  [
    Int.ofNat 394504512262, Int.negSucc 92304333278, Int.negSucc 687985519943, Int.ofNat 227641718611, Int.ofNat 449084347175, Int.negSucc 261283866704, Int.negSucc 189854740509, Int.ofNat 194558252041,
    Int.ofNat 14964270651, Int.negSucc 78775246869, Int.ofNat 29208966969, Int.ofNat 6303903885, Int.negSucc 9004910311, Int.ofNat 3717234474, Int.negSucc 902925338, Int.ofNat 141400549,
    Int.negSucc 14068329, Int.ofNat 873818, Int.ofNat 200827, Int.ofNat 166097, Int.ofNat 24107, Int.negSucc 108962, Int.negSucc 166118, Int.ofNat 22117,
    Int.ofNat 121789, Int.negSucc 81620, Int.negSucc 44917, Int.ofNat 169750, Int.ofNat 22183, Int.negSucc 144654, Int.ofNat 3762, Int.ofNat 54573,
    Int.negSucc 55375, Int.negSucc 4546, Int.ofNat 55866, Int.negSucc 117643, Int.negSucc 38098, Int.ofNat 615567, Int.ofNat 505856, Int.negSucc 1396508,
    Int.negSucc 2517271, Int.ofNat 588584, Int.ofNat 6001805, Int.negSucc 3917095, Int.ofNat 72160903, Int.negSucc 404780742, Int.ofNat 1357966860, Int.negSucc 2720717846,
    Int.ofNat 576377237, Int.ofNat 12291867954, Int.negSucc 33578497691, Int.ofNat 42636282532, Int.negSucc 23126505725, Int.negSucc 8177151797, Int.ofNat 20572434848, Int.negSucc 13489041908
],
  [
    Int.ofNat 1204864758636, Int.negSucc 925966421008, Int.negSucc 1484006633794, Int.ofNat 1730731959084, Int.negSucc 25046205645, Int.negSucc 1050039847931, Int.ofNat 556909844204, Int.ofNat 216002337187,
    Int.negSucc 316154161246, Int.ofNat 66150943647, Int.ofNat 57754607761, Int.negSucc 38980496491, Int.ofNat 6984233582, Int.ofNat 1758450829, Int.negSucc 1253108256, Int.ofNat 338645324,
    Int.negSucc 52971693, Int.ofNat 4541028, Int.negSucc 624060, Int.negSucc 249000, Int.negSucc 26778, Int.ofNat 267207, Int.ofNat 214092, Int.negSucc 232686,
    Int.negSucc 5063, Int.ofNat 281716, Int.negSucc 174010, Int.negSucc 263427, Int.ofNat 119760, Int.ofNat 88219, Int.negSucc 16266, Int.ofNat 92990,
    Int.negSucc 17188, Int.negSucc 100358, Int.ofNat 166219, Int.ofNat 177454, Int.negSucc 552771, Int.negSucc 1015071, Int.ofNat 420228, Int.ofNat 2818323,
    Int.ofNat 2561386, Int.negSucc 2188485, Int.negSucc 10105512, Int.ofNat 14175621, Int.negSucc 199003725, Int.ofNat 1167429540, Int.negSucc 4246000756, Int.ofNat 9963375211,
    Int.negSucc 9627154778, Int.negSucc 17531082498, Int.ofNat 74099210658, Int.negSucc 112197700205, Int.ofNat 80397407032, Int.negSucc 8716441309, Int.negSucc 22694841251, Int.ofNat 4205225374
],
  [
    Int.ofNat 845097755968, Int.negSucc 588585515878, Int.negSucc 1099234598416, Int.ofNat 1116038457817, Int.ofNat 114462568904, Int.negSucc 712656768506, Int.ofNat 283147436853, Int.ofNat 187248333411,
    Int.negSucc 187533613695, Int.ofNat 17399898710, Int.ofNat 43479999709, Int.negSucc 21834200083, Int.ofNat 1638040644, Int.ofNat 2140497981, Int.negSucc 1021180791, Int.ofNat 246337214,
    Int.negSucc 36208932, Int.ofNat 3009764, Int.negSucc 318236, Int.negSucc 101851, Int.negSucc 9811, Int.ofNat 128568, Int.ofNat 80646, Int.negSucc 133053,
    Int.ofNat 33534, Int.ofNat 146169, Int.negSucc 119227, Int.negSucc 109813, Int.ofNat 79491, Int.ofNat 11256, Int.negSucc 8984, Int.ofNat 72206,
    Int.negSucc 27083, Int.negSucc 63798, Int.ofNat 116787, Int.ofNat 76248, Int.negSucc 343781, Int.negSucc 435125, Int.ofNat 407406, Int.ofNat 1305957,
    Int.ofNat 793854, Int.negSucc 1214620, Int.negSucc 4409843, Int.ofNat 7837537, Int.negSucc 102079155, Int.ofNat 606781812, Int.negSucc 2251703436, Int.ofNat 5460400565,
    Int.negSucc 6045244363, Int.negSucc 6822260762, Int.ofNat 35736733398, Int.negSucc 57295440485, Int.ofNat 44087254977, Int.negSucc 9261929848, Int.negSucc 6556876118, Int.negSucc 2757411143
],
  [
    Int.ofNat 193345007535, Int.ofNat 85201273449, Int.negSucc 462162733022, Int.negSucc 98162072574, Int.ofNat 502920870289, Int.negSucc 76969433126, Int.negSucc 323267115372, Int.ofNat 171917076660,
    Int.ofNat 80636087485, Int.negSucc 100726526765, Int.ofNat 20678147279, Int.ofNat 14886388307, Int.negSucc 11398308662, Int.ofNat 3764972496, Int.negSucc 747233947, Int.ofNat 88170069,
    Int.negSucc 4866526, Int.ofNat 58263, Int.ofNat 360363, Int.ofNat 237359, Int.ofNat 25910, Int.negSucc 185499, Int.negSucc 233057, Int.ofNat 84448,
    Int.ofNat 145739, Int.negSucc 159974, Int.negSucc 19595, Int.ofNat 252789, Int.negSucc 287, Int.negSucc 185160, Int.ofNat 11934, Int.ofNat 41551,
    Int.negSucc 67624, Int.ofNat 17193, Int.ofNat 38761, Int.negSucc 172964, Int.ofNat 71788, Int.ofNat 948785, Int.ofNat 504959, Int.negSucc 2301856,
    Int.negSucc 3597845, Int.ofNat 1198319, Int.ofNat 9512121, Int.negSucc 7534400, Int.ofNat 128652004, Int.negSucc 729888643, Int.ofNat 2496681152, Int.negSucc 5218283335,
    Int.ofNat 2227628032, Int.ofNat 19488709361, Int.negSucc 57175415115, Int.ofNat 75342030275, Int.negSucc 43843808773, Int.negSucc 9854584454, Int.ofNat 31642530030, Int.negSucc 19242287862
],
  [
    Int.ofNat 874654355405, Int.negSucc 607496177171, Int.negSucc 1139273630143, Int.ofNat 1152367195349, Int.ofNat 122077054500, Int.negSucc 736894542310, Int.ofNat 290097308795, Int.ofNat 194754363713,
    Int.negSucc 193138227627, Int.ofNat 17214474880, Int.ofNat 45076465574, Int.negSucc 22443908499, Int.ofNat 1605147133, Int.ofNat 2240332581, Int.negSucc 1060814831, Int.ofNat 255188013,
    Int.negSucc 37445390, Int.ofNat 3122422, Int.negSucc 311913, Int.negSucc 101337, Int.negSucc 19469, Int.ofNat 117795, Int.ofNat 74829, Int.negSucc 118698,
    Int.ofNat 49279, Int.ofNat 131200, Int.negSucc 130554, Int.negSucc 94552, Int.ofNat 80236, Int.negSucc 492, Int.negSucc 1198, Int.ofNat 74689,
    Int.negSucc 43642, Int.negSucc 59324, Int.ofNat 139213, Int.ofNat 61107, Int.negSucc 356586, Int.negSucc 345589, Int.ofNat 461579, Int.ofNat 1023701,
    Int.ofNat 371938, Int.negSucc 956658, Int.negSucc 3085132, Int.ofNat 6750187, Int.negSucc 85941525, Int.ofNat 514538914, Int.negSucc 1947971548, Int.ofNat 4882704408,
    Int.negSucc 6089662530, Int.negSucc 3522003722, Int.ofNat 27151961365, Int.negSucc 46447519921, Int.ofNat 37930362963, Int.negSucc 10698404109, Int.negSucc 1936401773, Int.negSucc 5947002428
],
  [
    Int.ofNat 1023903360214, Int.negSucc 790870804319, Int.negSucc 1257284861989, Int.ofNat 1477157726131, Int.negSucc 29954060882, Int.negSucc 893816936340, Int.ofNat 480291316219, Int.ofNat 181166130729,
    Int.negSucc 270874469275, Int.ofNat 58117623791, Int.ofNat 48872660525, Int.negSucc 33479889512, Int.ofNat 6147067690, Int.ofNat 1435162184, Int.negSucc 1055619181, Int.ofNat 287194159,
    Int.negSucc 45073300, Int.ofNat 3888954, Int.negSucc 515542, Int.negSucc 211108, Int.negSucc 36173, Int.ofNat 209723, Int.ofNat 175486, Int.negSucc 173697,
    Int.ofNat 12921, Int.ofNat 217284, Int.negSucc 158315, Int.negSucc 205673, Int.ofNat 100570, Int.ofNat 64006, Int.negSucc 4530, Int.ofNat 78313,
    Int.negSucc 33672, Int.negSucc 80999, Int.ofNat 163311, Int.ofNat 138975, Int.negSucc 469490, Int.negSucc 754856, Int.ofNat 408152, Int.ofNat 2056387,
    Int.ofNat 1653564, Int.negSucc 1640181, Int.negSucc 7058006, Int.ofNat 11345475, Int.negSucc 153101336, Int.ofNat 905403936, Int.negSucc 3350268075, Int.ofNat 8090176225,
    Int.negSucc 8815638382, Int.negSucc 10537025101, Int.ofNat 53468146920, Int.negSucc 84845725453, Int.ofNat 64200529420, Int.negSucc 11818258983, Int.negSucc 11600218620, Int.negSucc 2606596836
]
]

private def cd_HH_l2a_c7_fst_p1 : List (List Int) := [
  [
    Int.ofNat 120744193739, Int.ofNat 110041830191, Int.negSucc 343056093123, Int.negSucc 152706582438, Int.ofNat 437264030952, Int.negSucc 25744705581, Int.negSucc 302184959837, Int.ofNat 140669170869,
    Int.ofNat 82323265777, Int.negSucc 89962608667, Int.ofNat 15673758601, Int.ofNat 14441697045, Int.negSucc 10162751744, Int.ofNat 3197947089, Int.negSucc 599424546, Int.ofNat 63271611,
    Int.negSucc 2150943, Int.negSucc 106909, Int.ofNat 360805, Int.ofNat 220806, Int.ofNat 9540, Int.negSucc 193810, Int.negSucc 222085, Int.ofNat 110327,
    Int.ofNat 147721, Int.negSucc 177454, Int.negSucc 21266, Int.ofNat 254706, Int.negSucc 6795, Int.negSucc 179673, Int.ofNat 21590, Int.ofNat 32131,
    Int.negSucc 79928, Int.ofNat 24887, Int.ofNat 51772, Int.negSucc 174927, Int.ofNat 85941, Int.ofNat 1000936, Int.ofNat 483317, Int.negSucc 2531311,
    Int.negSucc 3857886, Int.ofNat 1421393, Int.ofNat 10545862, Int.negSucc 8210332, Int.ofNat 141000541, Int.negSucc 798320766, Int.ofNat 2705720497, Int.negSucc 5548522739,
    Int.ofNat 1845488153, Int.ofNat 22695951434, Int.negSucc 64469331744, Int.ofNat 83745085151, Int.negSucc 47666318813, Int.negSucc 12506445420, Int.ofNat 36897291685, Int.negSucc 23407915163
],
  [
    Int.ofNat 352093012470, Int.negSucc 137438692595, Int.negSucc 561221105481, Int.ofNat 291642443193, Int.ofNat 281337527271, Int.negSucc 254616408147, Int.negSucc 72259518242, Int.ofNat 141208938317,
    Int.negSucc 17525140998, Int.negSucc 44070977474, Int.ofNat 23356659138, Int.ofNat 657940997, Int.negSucc 5090767874, Int.ofNat 2497539479, Int.negSucc 677258726, Int.ofNat 118206562,
    Int.negSucc 13402018, Int.ofNat 975619, Int.ofNat 116342, Int.ofNat 92419, Int.negSucc 12834, Int.negSucc 86526, Int.negSucc 107295, Int.ofNat 45187,
    Int.ofNat 114906, Int.negSucc 78322, Int.negSucc 63452, Int.ofNat 130871, Int.ofNat 20497, Int.negSucc 112559, Int.ofNat 20886, Int.ofNat 41855,
    Int.negSucc 76933, Int.ofNat 823, Int.ofNat 95562, Int.negSucc 94141, Int.negSucc 69050, Int.ofNat 557746, Int.ofNat 466367, Int.negSucc 1431682,
    Int.negSucc 2537118, Int.ofNat 772245, Int.ofNat 6474679, Int.negSucc 3577469, Int.ofNat 70207711, Int.negSucc 388142978, Int.ofNat 1233484153, Int.negSucc 2169160056,
    Int.negSucc 1094695551, Int.ofNat 15619109580, Int.negSucc 37491247225, Int.ofNat 44386831592, Int.negSucc 21056776957, Int.negSucc 12930973191, Int.ofNat 26230879343, Int.negSucc 19504051628
],
  [
    Int.ofNat 891282905049, Int.negSucc 730690160947, Int.negSucc 1053914348676, Int.ofNat 1353736916934, Int.negSucc 117757999370, Int.negSucc 794498514168, Int.ofNat 492669906469, Int.ofNat 132817683841,
    Int.negSucc 259495197983, Int.ofNat 70724349718, Int.ofNat 40462996553, Int.negSucc 32957433450, Int.ofNat 7612143358, Int.ofNat 619862453, Int.negSucc 820192112, Int.ofNat 243863276,
    Int.negSucc 39885048, Int.ofNat 3533005, Int.negSucc 500123, Int.negSucc 227445, Int.negSucc 56249, Int.ofNat 193646, Int.ofNat 185713, Int.negSucc 135034,
    Int.ofNat 13453, Int.ofNat 188149, Int.negSucc 154420, Int.negSucc 197764, Int.ofNat 88188, Int.ofNat 70182, Int.ofNat 8427, Int.ofNat 62939,
    Int.negSucc 47949, Int.negSucc 67052, Int.ofNat 174666, Int.ofNat 130647, Int.negSucc 436398, Int.negSucc 666044, Int.ofNat 358766, Int.ofNat 1693125,
    Int.ofNat 1291560, Int.negSucc 1257103, Int.negSucc 5485079, Int.ofNat 9850855, Int.negSucc 130633306, Int.ofNat 776810670, Int.negSucc 2924585267, Int.ofNat 7263811103,
    Int.negSucc 8777320140, Int.negSucc 6206000496, Int.ofNat 41937195751, Int.negSucc 70143294416, Int.ofNat 55814529537, Int.negSucc 13795336979, Int.negSucc 5250702878, Int.negSucc 6987648707
],
  [
    Int.ofNat 44006020255, Int.ofNat 77748294093, Int.negSucc 161052988621, Int.negSucc 116228207896, Int.ofNat 240899715942, Int.ofNat 5492460556, Int.negSucc 176561777478, Int.ofNat 73253897609,
    Int.ofNat 51213725841, Int.negSucc 50699582310, Int.ofNat 7523668005, Int.ofNat 8678307864, Int.negSucc 5721818312, Int.ofNat 1726406909, Int.negSucc 306419545, Int.ofNat 28479464,
    Int.negSucc 189433, Int.negSucc 108950, Int.ofNat 251511, Int.ofNat 134980, Int.negSucc 18703, Int.negSucc 150673, Int.negSucc 146201, Int.ofNat 113852,
    Int.ofNat 118129, Int.negSucc 151204, Int.negSucc 27757, Int.ofNat 188888, Int.negSucc 9295, Int.negSucc 127728, Int.ofNat 30780, Int.ofNat 15433,
    Int.negSucc 81998, Int.ofNat 26350, Int.ofNat 68572, Int.negSucc 131250, Int.ofNat 60917, Int.ofNat 811240, Int.ofNat 365283, Int.negSucc 2188200,
    Int.negSucc 3281283, Int.ofNat 1348353, Int.ofNat 9317823, Int.negSucc 6785124, Int.ofNat 119391189, Int.negSucc 672036706, Int.ofNat 2230275409, Int.negSucc 4368423276,
    Int.ofNat 425198334, Int.ofNat 21723927632, Int.negSucc 57876210919, Int.ofNat 72861838275, Int.negSucc 39314981828, Int.negSucc 14063685391, Int.ofNat 35572116233, Int.negSucc 24270590895
],
  [
    Int.negSucc 314015407981, Int.ofNat 401227112520, Int.ofNat 233606194206, Int.negSucc 708220391989, Int.ofNat 353133565908, Int.ofNat 336440640446, Int.negSucc 427347325558, Int.ofNat 37434976183,
    Int.ofNat 172319956375, Int.negSucc 93372210694, Int.negSucc 7281158383, Int.ofNat 24632626788, Int.negSucc 10385367626, Int.ofNat 1923884508, Int.negSucc 46970116, Int.negSucc 65157581,
    Int.ofNat 16304437, Int.negSucc 1590767, Int.ofNat 539035, Int.ofNat 266926, Int.negSucc 9624, Int.negSucc 284033, Int.negSucc 268317, Int.ofNat 217593,
    Int.ofNat 156903, Int.negSucc 287248, Int.ofNat 21901, Int.ofNat 337248, Int.negSucc 50147, Int.negSucc 200936, Int.ofNat 43184, Int.negSucc 6830,
    Int.negSucc 98511, Int.ofNat 67340, Int.ofNat 31998, Int.negSucc 235851, Int.ofNat 256148, Int.ofNat 1395601, Int.ofNat 348831, Int.negSucc 3767230,
    Int.negSucc 5092910, Int.ofNat 2504751, Int.ofNat 15410589, Int.negSucc 13901909, Int.ofNat 223019751, Int.negSucc 1274808585, Int.ofNat 4378596971, Int.negSucc 9225216886,
    Int.ofNat 4298820832, Int.ofNat 33325132383, Int.negSucc 99600397906, Int.ofNat 132960559059, Int.negSucc 79848611686, Int.negSucc 13136610877, Int.ofNat 51651950900, Int.negSucc 30698642871
],
  [
    Int.ofNat 362451014306, Int.negSucc 348046443399, Int.negSucc 379759571954, Int.ofNat 632298625448, Int.negSucc 158358858129, Int.negSucc 342866694020, Int.ofNat 290202838451, Int.ofNat 24000760646,
    Int.negSucc 134063763200, Int.ofNat 53019861491, Int.ofNat 13941405225, Int.negSucc 17993373290, Int.ofNat 5818788680, Int.negSucc 506078098, Int.negSucc 214654727, Int.ofNat 91774172,
    Int.negSucc 16999247, Int.ofNat 1627563, Int.negSucc 249829, Int.negSucc 141928, Int.negSucc 61954, Int.ofNat 77525, Int.ofNat 107778, Int.negSucc 17081,
    Int.ofNat 21937, Int.ofNat 57053, Int.negSucc 90067, Int.negSucc 86395, Int.ofNat 35298, Int.ofNat 35640, Int.ofNat 25467, Int.ofNat 19096,
    Int.negSucc 56489, Int.negSucc 18718, Int.ofNat 126721, Int.ofNat 52240, Int.negSucc 210015, Int.negSucc 189816, Int.ofNat 189999, Int.ofNat 288024,
    Int.negSucc 71816, Int.negSucc 95431, Int.negSucc 163788, Int.ofNat 3148814, Int.negSucc 35023680, Int.ofNat 219059763, Int.negSucc 934849496, Int.ofNat 2755450767,
    Int.negSucc 5130890464, Int.ofNat 4409514526, Int.ofNat 3394095717, Int.negSucc 14360820763, Int.ofNat 17852864205, Int.negSucc 12373270283, Int.ofNat 9164742809, Int.negSucc 12612599943
],
  [
    Int.negSucc 142211844736, Int.ofNat 81251472418, Int.ofNat 202104938516, Int.negSucc 159277689543, Int.negSucc 57989251915, Int.ofNat 113184598443, Int.negSucc 16223942934, Int.negSucc 42143232808,
    Int.ofNat 21655127806, Int.ofNat 5571401054, Int.negSucc 8227786837, Int.ofNat 2082989966, Int.ofNat 673558137, Int.negSucc 625079178, Int.ofNat 213379793, Int.negSucc 44072139,
    Int.ofNat 5831947, Int.negSucc 393290, Int.ofNat 93637, Int.ofNat 12229, Int.negSucc 44882, Int.negSucc 75113, Int.negSucc 29598, Int.ofNat 101552,
    Int.ofNat 49811, Int.negSucc 96490, Int.negSucc 15506, Int.ofNat 75440, Int.negSucc 17874, Int.negSucc 36038, Int.ofNat 34008, Int.negSucc 15099,
    Int.negSucc 59885, Int.ofNat 27567, Int.ofNat 57461, Int.negSucc 54621, Int.ofNat 51961, Int.ofNat 425923, Int.ofNat 92561, Int.negSucc 1353940,
    Int.negSucc 1840666, Int.ofNat 1031691, Int.ofNat 5910822, Int.negSucc 4163687, Int.ofNat 73682026, Int.negSucc 412659519, Int.ofNat 1329309409, Int.negSucc 2426394548,
    Int.negSucc 693088495, Int.ofNat 15585902860, Int.negSucc 38736694006, Int.ofNat 47062308599, Int.negSucc 23888498794, Int.negSucc 11222077599, Int.ofNat 25381727726, Int.negSucc 18602258023
],
  [
    Int.negSucc 983802664768, Int.ofNat 868779442777, Int.ofNat 1103800503382, Int.negSucc 1594467568227, Int.ofNat 264706638025, Int.ofNat 901708722341, Int.negSucc 653635913767, Int.negSucc 110369329472,
    Int.ofNat 321562518349, Int.negSucc 107666728975, Int.negSucc 41695198662, Int.ofNat 42036206995, Int.negSucc 11741149977, Int.ofNat 243321562, Int.ofNat 759881047, Int.negSucc 260244929,
    Int.ofNat 45019685, Int.negSucc 3972856, Int.ofNat 801386, Int.ofNat 351180, Int.negSucc 5771, Int.negSucc 394388, Int.negSucc 337415, Int.ofNat 332231,
    Int.ofNat 137571, Int.negSucc 412201, Int.ofNat 113053, Int.ofNat 432987, Int.negSucc 113449, Int.negSucc 215244, Int.ofNat 53036, Int.negSucc 64002,
    Int.negSucc 83601, Int.ofNat 118556, Int.negSucc 54144, Int.negSucc 300185, Int.ofNat 531760, Int.ofNat 1784251, Int.ofNat 48623, Int.negSucc 4927812,
    Int.negSucc 5932116, Int.ofNat 3513535, Int.ofNat 19451425, Int.negSucc 20199888, Int.ofNat 308877006, Int.negSucc 1780929990, Int.ofNat 6229882534, Int.negSucc 13612269747,
    Int.ofNat 8727776479, Int.ofNat 40369536931, Int.negSucc 131081426406, Int.ofNat 181441700777, Int.negSucc 115390753915, Int.negSucc 8092136537, Int.ofNat 60160539723, Int.negSucc 31320400662
]
]

private def cd_HH_l2a_c7_fst_p2 : List (List Int) := [
  [
    Int.negSucc 424481358485, Int.ofNat 241195506017, Int.ofNat 604366654899, Int.negSucc 473110204893, Int.negSucc 175670695681, Int.ofNat 336843599828, Int.negSucc 46115848615, Int.negSucc 126180136905,
    Int.ofNat 63688742847, Int.ofNat 17210521175, Int.negSucc 24534257542, Int.ofNat 6059656722, Int.ofNat 2089304967, Int.negSucc 1886000616, Int.ofNat 640076190, Int.negSucc 131649111,
    Int.ofNat 17356120, Int.negSucc 1297584, Int.ofNat 122290, Int.ofNat 793, Int.negSucc 44137, Int.negSucc 77351, Int.negSucc 11864, Int.ofNat 121725,
    Int.ofNat 11621, Int.negSucc 108585, Int.ofNat 25012, Int.ofNat 61806, Int.negSucc 41580, Int.negSucc 6173, Int.ofNat 33690, Int.negSucc 43374,
    Int.negSucc 37381, Int.ofNat 44620, Int.ofNat 13882, Int.negSucc 49077, Int.ofNat 138544, Int.ofNat 377369, Int.negSucc 126074, Int.negSucc 1307166,
    Int.negSucc 1366575, Int.ofNat 1219445, Int.ofNat 5425301, Int.negSucc 5499964, Int.ofNat 82333244, Int.negSucc 473570659, Int.ofNat 1610282965, Int.negSucc 3318785530,
    Int.ofNat 1181163782, Int.ofNat 13482871681, Int.negSucc 38927045821, Int.ofNat 51526062764, Int.negSucc 31048633218, Int.negSucc 4586724981, Int.ofNat 19677800364, Int.negSucc 12285795902
],
  [
    Int.negSucc 360858323047, Int.ofNat 102127216461, Int.ofNat 612402372926, Int.negSucc 236731295219, Int.negSucc 372506130397, Int.ofNat 246074265908, Int.ofNat 142441749018, Int.negSucc 167697161285,
    Int.negSucc 3682490933, Int.ofNat 63645556805, Int.negSucc 25881801529, Int.negSucc 4154459158, Int.ofNat 7286977699, Int.negSucc 3136460305, Int.ofNat 784558090, Int.negSucc 126809518,
    Int.ofNat 13154277, Int.negSucc 808101, Int.negSucc 98421, Int.negSucc 120511, Int.negSucc 49997, Int.ofNat 34700, Int.ofNat 107355, Int.ofNat 49007,
    Int.negSucc 55163, Int.negSucc 569, Int.ofNat 17981, Int.negSucc 78715, Int.negSucc 26134, Int.ofNat 83485, Int.ofNat 20971, Int.negSucc 48549,
    Int.negSucc 1766, Int.ofNat 20963, Int.ofNat 3805, Int.ofNat 51466, Int.ofNat 49813, Int.negSucc 178864, Int.negSucc 299049, Int.ofNat 141974,
    Int.ofNat 629638, Int.ofNat 264105, Int.negSucc 488328, Int.ofNat 149412, Int.negSucc 5165120, Int.ofNat 29465539, Int.negSucc 139707159, Int.ofNat 458226404,
    Int.negSucc 1010197091, Int.ofNat 1427846214, Int.negSucc 999572442, Int.negSucc 318990570, Int.ofNat 1364587210, Int.negSucc 1493765774, Int.ofNat 1727196017, Int.negSucc 2557493952
],
  [
    Int.negSucc 1312422666975, Int.ofNat 1016715721659, Int.ofNat 1608768520443, Int.negSucc 1898277813093, Int.ofNat 44753811905, Int.ofNat 1147049816469, Int.negSucc 620893216779, Int.negSucc 230623858844,
    Int.ofNat 348967459101, Int.negSucc 75896654403, Int.negSucc 62535621590, Int.ofNat 43200159435, Int.negSucc 8042569750, Int.negSucc 1794834063, Int.ofNat 1346061194, Int.negSucc 367726842,
    Int.ofNat 57834127, Int.negSucc 4938881, Int.ofNat 732594, Int.ofNat 288381, Int.ofNat 8003, Int.negSucc 333871, Int.negSucc 260265, Int.ofNat 301698,
    Int.ofNat 43691, Int.negSucc 357803, Int.ofNat 172418, Int.ofNat 336978, Int.negSucc 134379, Int.negSucc 127788, Int.ofNat 35403, Int.negSucc 100847,
    Int.negSucc 18438, Int.ofNat 121134, Int.negSucc 140867, Int.negSucc 230611, Int.ofNat 609494, Int.ofNat 1364779, Int.negSucc 347077, Int.negSucc 3847590,
    Int.negSucc 3933916, Int.ofNat 2947224, Int.ofNat 14455824, Int.negSucc 17796000, Int.ofNat 258371332, Int.negSucc 1504596034, Int.ofNat 5375837562, Int.negSucc 12222334334,
    Int.ofNat 10085725592, Int.ofNat 27929356542, Int.negSucc 102648075242, Int.ofNat 148862232797, Int.negSucc 101130060063, Int.ofNat 3216710605, Int.ofNat 38982804074, Int.negSucc 14995228641
],
  [
    Int.negSucc 999583246085, Int.ofNat 691963013504, Int.ofNat 1304234376735, Int.negSucc 1313290412042, Int.negSucc 144562029868, Int.ofNat 841330633740, Int.negSucc 327460578180, Int.negSucc 223994576077,
    Int.ofNat 219466697738, Int.negSucc 18566778157, Int.negSucc 51643438037, Int.ofNat 25448142472, Int.negSucc 1712472063, Int.negSucc 2594561727, Int.ofNat 1217697678, Int.negSucc 291988343,
    Int.ofNat 42766508, Int.negSucc 3532786, Int.ofNat 386102, Int.ofNat 118978, Int.ofNat 4, Int.negSucc 165034, Int.negSucc 99228, Int.ofNat 176928,
    Int.negSucc 25979, Int.negSucc 190967, Int.ofNat 132260, Int.ofNat 144367, Int.negSucc 95399, Int.negSucc 22079, Int.ofNat 19052, Int.negSucc 86129,
    Int.ofNat 15787, Int.ofNat 80581, Int.negSucc 118298, Int.negSucc 102387, Int.ofNat 404047, Int.ofNat 604899, Int.negSucc 443139, Int.negSucc 1838036,
    Int.negSucc 1364739, Int.ofNat 1677852, Int.ofNat 6558295, Int.negSucc 10189603, Int.ofNat 136459618, Int.negSucc 805800094, Int.ofNat 2943470172, Int.negSucc 6950828749,
    Int.ofNat 6898085772, Int.ofNat 11662398604, Int.negSucc 50960182065, Int.ofNat 78208131690, Int.negSucc 57398944763, Int.ofNat 8459175962, Int.ofNat 13392471935, Int.negSucc 953439700
],
  [
    Int.negSucc 242832836845, Int.negSucc 59049761822, Int.ofNat 534496088812, Int.ofNat 46182432080, Int.negSucc 527646002409, Int.ofNat 115433420235, Int.ofNat 321361641392, Int.negSucc 187753328097,
    Int.negSucc 74332230609, Int.ofNat 103666310822, Int.negSucc 23627700844, Int.negSucc 14360766315, Int.ofNat 11747862453, Int.negSucc 4014201879, Int.ofNat 826459962, Int.negSucc 103795835,
    Int.ofNat 6856593, Int.negSucc 214521, Int.negSucc 362709, Int.negSucc 242159, Int.negSucc 23585, Int.ofNat 190461, Int.ofNat 240063, Int.negSucc 86548,
    Int.negSucc 157089, Int.ofNat 164277, Int.ofNat 28482, Int.negSucc 261913, Int.negSucc 3233, Int.ofNat 194747, Int.negSucc 14143, Int.negSucc 46664,
    Int.ofNat 75967, Int.negSucc 16097, Int.negSucc 51150, Int.ofNat 179699, Int.negSucc 57454, Int.negSucc 991015, Int.negSucc 556305, Int.ofNat 2410933,
    Int.ofNat 3821233, Int.negSucc 1250854, Int.negSucc 10043899, Int.ofNat 7703122, Int.negSucc 133133107, Int.ofNat 753652520, Int.negSucc 2563823489, Int.ofNat 5297468296,
    Int.negSucc 1959612961, Int.negSucc 20903469284, Int.ofNat 60075064980, Int.negSucc 78397773238, Int.ofNat 44876796926, Int.ofNat 11379015947, Int.negSucc 34119465903, Int.ofNat 21284608496
],
  [
    Int.negSucc 845113460622, Int.ofNat 575957068022, Int.ofNat 1111336465629, Int.negSucc 1095704857986, Int.negSucc 141814878532, Int.ofNat 707632485012, Int.negSucc 260851475393, Int.negSucc 194598542757,
    Int.ofNat 180397048713, Int.negSucc 11390688259, Int.negSucc 44080843572, Int.ofNat 20684555592, Int.negSucc 959807248, Int.negSucc 2328906014, Int.ofNat 1050741523, Int.negSucc 248152315,
    Int.ofNat 36005220, Int.negSucc 3001900, Int.ofNat 259731, Int.ofNat 80636, Int.ofNat 29242, Int.negSucc 84219, Int.negSucc 50054, Int.ofNat 85338,
    Int.negSucc 72293, Int.negSucc 93668, Int.ofNat 135084, Int.ofNat 56177, Int.negSucc 74944, Int.ofNat 23096, Int.negSucc 8605, Int.negSucc 73171,
    Int.ofNat 63838, Int.ofNat 50339, Int.negSucc 156132, Int.negSucc 33846, Int.ofNat 335600, Int.ofNat 164069, Int.negSucc 518223, Int.negSucc 497366,
    Int.ofNat 367632, Int.ofNat 589697, Int.ofNat 833860, Int.negSucc 5047253, Int.ofNat 56687790, Int.negSucc 349574628, Int.ofNat 1402892230, Int.negSucc 3825960776,
    Int.ofNat 6044314845, Int.negSucc 1962901206, Int.negSucc 12689014943, Int.ofNat 28295377233, Int.negSucc 28130845661, Int.ofNat 14155038210, Int.negSucc 6900919543, Int.ofNat 12057129533
],
  [
    Int.negSucc 743955275201, Int.ofNat 585959907726, Int.ofNat 902632642951, Int.negSucc 1091440822260, Int.ofNat 46400330465, Int.ofNat 653736060722, Int.negSucc 368968196260, Int.negSucc 124875926259,
    Int.ofNat 203119935846, Int.negSucc 47634644533, Int.negSucc 34932625457, Int.ofNat 25339468243, Int.negSucc 5070554949, Int.negSucc 874213874, Int.ofNat 740567232, Int.negSucc 207007426,
    Int.ofNat 32916775, Int.negSucc 2894448, Int.ofNat 352960, Int.ofNat 157291, Int.ofNat 53536, Int.negSucc 122029, Int.negSucc 119178, Int.ofNat 80490,
    Int.negSucc 41176, Int.negSucc 116777, Int.ofNat 135821, Int.ofNat 117418, Int.negSucc 70566, Int.negSucc 27413, Int.negSucc 15549, Int.negSucc 55076,
    Int.ofNat 61763, Int.ofNat 49314, Int.negSucc 163483, Int.negSucc 77674, Int.ofNat 345011, Int.ofNat 347496, Int.negSucc 389030, Int.negSucc 845182,
    Int.negSucc 221672, Int.ofNat 720862, Int.ofNat 2166093, Int.negSucc 6655957, Int.ofNat 79175769, Int.negSucc 482022500, Int.ofNat 1899261082, Int.negSucc 5044068210,
    Int.ofNat 7444864085, Int.negSucc 677136256, Int.negSucc 20120796702, Int.ofNat 40365584352, Int.negSucc 37445362295, Int.ofNat 16115629702, Int.negSucc 5656798534, Int.ofNat 13019233021
],
  [
    Int.ofNat 417620728442, Int.negSucc 482750212355, Int.negSucc 359403061679, Int.ofNat 860109536686, Int.negSucc 359390651012, Int.negSucc 427503485536, Int.ofNat 478587603894, Int.negSucc 19954840323,
    Int.negSucc 200584909802, Int.ofNat 99962595097, Int.ofNat 12159655085, Int.negSucc 28158453498, Int.ofNat 11088110775, Int.negSucc 1801010715, Int.negSucc 56344245, Int.ofNat 94006703,
    Int.negSucc 20888688, Int.ofNat 1983602, Int.negSucc 600873, Int.negSucc 292682, Int.ofNat 8271, Int.ofNat 312712, Int.ofNat 291202, Int.negSucc 242066,
    Int.negSucc 161311, Int.ofNat 315794, Int.negSucc 35620, Int.negSucc 364592, Int.ofNat 60050, Int.ofNat 211370, Int.negSucc 44719, Int.ofNat 14595,
    Int.ofNat 99203, Int.negSucc 74058, Int.negSucc 18215, Int.ofNat 249508, Int.negSucc 309040, Int.negSucc 1500725, Int.negSucc 327527, Int.ofNat 4046298,
    Int.ofNat 5415034, Int.negSucc 2630035, Int.negSucc 16411391, Int.ofNat 14687442, Int.negSucc 238873709, Int.ofNat 1363520840, Int.negSucc 4680500326, Int.ofNat 9858096872,
    Int.negSucc 4591949563, Int.negSucc 35565366185, Int.ofNat 106196578115, Int.negSucc 141517039494, Int.ofNat 84467134832, Int.ofNat 14989999499, Int.negSucc 56050204113, Int.ofNat 33529747844
]
]

private def cd_HH_l2a_c7_fst_p3 : List (List Int) := [
  [
    Int.ofNat 552990783509, Int.negSucc 453938067950, Int.negSucc 653445203944, Int.ofNat 840982303535, Int.negSucc 74121633017, Int.negSucc 493506069258, Int.ofNat 306683029570, Int.ofNat 82338166709,
    Int.negSucc 161473858421, Int.ofNat 44122611176, Int.ofNat 25139548455, Int.negSucc 20527805193, Int.ofNat 4759730074, Int.ofNat 375555819, Int.negSucc 507459800, Int.ofNat 151285868,
    Int.negSucc 24782302, Int.ofNat 2093436, Int.negSucc 431320, Int.negSucc 165454, Int.ofNat 38333, Int.ofNat 234414, Int.ofNat 173633, Int.negSucc 228540,
    Int.negSucc 100510, Int.ofNat 261720, Int.negSucc 38643, Int.negSucc 254777, Int.ofNat 66066, Int.ofNat 125976, Int.negSucc 52223, Int.ofNat 40590,
    Int.ofNat 85845, Int.negSucc 79024, Int.negSucc 24275, Int.ofNat 185506, Int.negSucc 274115, Int.negSucc 1146633, Int.negSucc 89042, Int.ofNat 3327071,
    Int.ofNat 4117308, Int.negSucc 2546244, Int.negSucc 13636685, Int.ofNat 13271357, Int.negSucc 203923640, Int.ofNat 1171649471, Int.negSucc 4033533419, Int.ofNat 8529725281,
    Int.negSucc 4117938391, Int.negSucc 30423656317, Int.ofNat 91779311022, Int.negSucc 123464785730, Int.ofNat 75656331472, Int.ofNat 9500813523, Int.negSucc 45259048125, Int.ofNat 26430354965
],
  [
    Int.negSucc 15318812293, Int.ofNat 167561408083, Int.negSucc 130476079404, Int.negSucc 272413384179, Int.ofNat 338241397387, Int.ofNat 74151106307, Int.negSucc 282055927264, Int.ofNat 88871682204,
    Int.ofNat 91477154635, Int.negSucc 75055169980, Int.ofNat 6904864421, Int.ofNat 14568320932, Int.negSucc 8427868881, Int.ofNat 2298244631, Int.negSucc 347972140, Int.ofNat 18271963,
    Int.ofNat 3083900, Int.negSucc 553048, Int.ofNat 255453, Int.ofNat 174117, Int.ofNat 54101, Int.negSucc 99921, Int.negSucc 152036, Int.ofNat 15876,
    Int.ofNat 46171, Int.negSucc 73503, Int.ofNat 34663, Int.ofNat 139446, Int.negSucc 10631, Int.negSucc 96539, Int.negSucc 14828, Int.ofNat 17226,
    Int.ofNat 9530, Int.ofNat 11236, Int.negSucc 51822, Int.negSucc 97468, Int.ofNat 105579, Int.ofNat 423964, Int.ofNat 132829, Int.negSucc 869627,
    Int.negSucc 1160251, Int.ofNat 434894, Int.ofNat 3085243, Int.negSucc 4548999, Int.ofNat 61362447, Int.negSucc 363979229, Int.ofNat 1377052054, Int.negSucc 3436775290,
    Int.ofNat 4204420947, Int.ofNat 2709612301, Int.negSucc 19346131322, Int.ofNat 32592138015, Int.negSucc 26089806932, Int.ofNat 6686008542, Int.ofNat 1979190817, Int.ofNat 3939222913
],
  [
    Int.ofNat 1338107593735, Int.negSucc 942657608522, Int.negSucc 1730311121759, Int.ofNat 1784394557420, Int.ofNat 158151113411, Int.negSucc 1132796098228, Int.ofNat 467208549877, Int.ofNat 290365380121,
    Int.negSucc 303037198208, Int.ofNat 32626818248, Int.ofNat 68360595119, Int.negSucc 35555782423, Int.ofNat 3170152915, Int.ofNat 3229551831, Int.negSucc 1591873317, Int.ofNat 388535588,
    Int.negSucc 57514272, Int.ofNat 4737219, Int.negSucc 595753, Int.negSucc 188204, Int.ofNat 26023, Int.ofNat 281081, Int.ofNat 174069, Int.negSucc 301121,
    Int.negSucc 17393, Int.ofNat 325530, Int.negSucc 155579, Int.negSucc 264354, Int.ofNat 133210, Int.ofNat 74919, Int.negSucc 48314, Int.ofNat 114041,
    Int.ofNat 27649, Int.negSucc 123778, Int.ofNat 107082, Int.ofNat 189715, Int.negSucc 554327, Int.negSucc 1167125, Int.ofNat 441724, Int.ofNat 3518270,
    Int.ofNat 3380533, Int.negSucc 3002768, Int.negSucc 13441858, Int.ofNat 16894938, Int.negSucc 239683390, Int.ofNat 1398500162, Int.negSucc 4977472443, Int.ofNat 11226040388,
    Int.negSucc 8837482869, Int.negSucc 27383433310, Int.ofNat 97845271996, Int.negSucc 140969122013, Int.ofNat 95574254969, Int.negSucc 3201273831, Int.negSucc 36885007549, Int.ofNat 14949728656
],
  [
    Int.ofNat 1069770778018, Int.negSucc 835372892766, Int.negSucc 1304927117715, Int.ofNat 1557934914331, Int.negSucc 50943941465, Int.negSucc 937453570687, Int.ofNat 517819522386, Int.ofNat 183990276625,
    Int.negSucc 288126225999, Int.ofNat 65037967454, Int.ofNat 50627247520, Int.negSucc 35803663619, Int.ofNat 6909025724, Int.ofNat 1364231022, Int.negSucc 1081710459, Int.ofNat 298753108,
    Int.negSucc 47232204, Int.ofNat 4085772, Int.negSucc 562045, Int.negSucc 234826, Int.negSucc 38578, Int.ofNat 232521, Int.ofNat 196723, Int.negSucc 189182,
    Int.ofNat 5237, Int.ofNat 236334, Int.negSucc 164678, Int.negSucc 227332, Int.ofNat 104432, Int.ofNat 74828, Int.negSucc 3784, Int.ofNat 80714,
    Int.negSucc 32527, Int.negSucc 80595, Int.ofNat 172922, Int.ofNat 143804, Int.negSucc 504696, Int.negSucc 829520, Int.ofNat 395526, Int.ofNat 2222518,
    Int.ofNat 1931109, Int.negSucc 1576862, Int.negSucc 7612697, Int.ofNat 11026614, Int.negSucc 157815639, Int.ofNat 925165182, Int.negSucc 3387865225, Int.ofNat 8056527499,
    Int.negSucc 8274467340, Int.negSucc 12250161870, Int.ofNat 56107432023, Int.negSucc 86458105215, Int.ofNat 62722753300, Int.negSucc 7492324197, Int.negSucc 16631813972, Int.ofNat 1786457368
],
  [
    Int.ofNat 805403642027, Int.negSucc 314387367044, Int.negSucc 1283869818759, Int.ofNat 667222808971, Int.ofNat 643725438585, Int.negSucc 582699663227, Int.negSucc 165314861584, Int.ofNat 323237410288,
    Int.negSucc 40203378635, Int.negSucc 100842067063, Int.ofNat 53479348863, Int.ofNat 1483402688, Int.negSucc 11640577543, Int.ofNat 5712832673, Int.negSucc 1549153613, Int.ofNat 270453853,
    Int.negSucc 30688488, Int.ofNat 2129953, Int.ofNat 147545, Int.ofNat 193060, Int.ofNat 49449, Int.negSucc 83959, Int.negSucc 189010, Int.negSucc 47283,
    Int.ofNat 150411, Int.negSucc 25089, Int.negSucc 85241, Int.ofNat 158805, Int.ofNat 62096, Int.negSucc 168949, Int.negSucc 17754, Int.ofNat 97642,
    Int.negSucc 50896, Int.negSucc 49831, Int.ofNat 68767, Int.negSucc 83140, Int.negSucc 144503, Int.ofNat 477515, Int.ofNat 758728, Int.negSucc 740939,
    Int.negSucc 2313435, Int.negSucc 560441, Int.ofNat 3320646, Int.ofNat 2097544, Int.ofNat 10025160, Int.negSucc 23088818, Int.negSucc 74151991, Int.ofNat 773655443,
    Int.negSucc 3320735897, Int.ofNat 7715380801, Int.negSucc 9420107372, Int.ofNat 2778908177, Int.ofNat 9980109193, Int.negSucc 19477313681, Int.ofNat 21068685064, Int.negSucc 19087922715
],
  [
    Int.negSucc 406372098921, Int.ofNat 352546962090, Int.ofNat 462067081257, Int.negSucc 648549006629, Int.ofNat 95500379504, Int.ofNat 370225164589, Int.negSucc 258828694020, Int.negSucc 49491948058,
    Int.ofNat 129377462975, Int.negSucc 41439342431, Int.negSucc 17575711264, Int.ofNat 16811437722, Int.negSucc 4515601877, Int.ofNat 6642799, Int.ofNat 328569668, Int.negSucc 108464562,
    Int.ofNat 18529796, Int.negSucc 1525614, Int.ofNat 430911, Int.ofNat 153089, Int.negSucc 80164, Int.negSucc 265239, Int.negSucc 185342, Int.ofNat 279494,
    Int.ofNat 161249, Int.negSucc 314773, Int.negSucc 11496, Int.ofNat 307941, Int.negSucc 62227, Int.negSucc 170137, Int.ofNat 86805, Int.negSucc 29069,
    Int.negSucc 155279, Int.ofNat 102507, Int.ofNat 126098, Int.negSucc 254615, Int.ofNat 196541, Int.ofNat 1491018, Int.ofNat 300400, Int.negSucc 4467791,
    Int.negSucc 5728997, Int.ofNat 3828710, Int.ofNat 19131445, Int.negSucc 19005482, Int.ofNat 276720915, Int.negSucc 1598128026, Int.ofNat 5491593125, Int.negSucc 11525098650,
    Int.ofNat 5065832459, Int.ofNat 43263370857, Int.negSucc 128814740006, Int.ofNat 173305483924, Int.negSucc 107736151713, Int.negSucc 9827269979, Int.ofNat 59842740845, Int.negSucc 34786863783
],
  [
    Int.ofNat 1612039837956, Int.negSucc 1160970947721, Int.negSucc 2060169541065, Int.ofNat 2190327989404, Int.ofNat 135430656620, Int.negSucc 1374357943680, Int.ofNat 607585139353, Int.ofNat 334723878538,
    Int.negSucc 379199914954, Int.ofNat 51398873956, Int.ofNat 81070792228, Int.negSucc 45105437497, Int.ofNat 5171666658, Int.ofNat 3513539827, Int.negSucc 1858580187, Int.ofNat 464367766,
    Int.negSucc 69682896, Int.ofNat 5813324, Int.negSucc 720885, Int.negSucc 236823, Int.ofNat 12883, Int.ofNat 322216, Int.ofNat 214692, Int.negSucc 336138,
    Int.negSucc 5414, Int.ofNat 381834, Int.negSucc 203532, Int.negSucc 321888, Int.ofNat 166772, Int.ofNat 95834, Int.negSucc 55997, Int.ofNat 134536,
    Int.ofNat 18535, Int.negSucc 169653, Int.ofNat 139698, Int.ofNat 272451, Int.negSucc 649169, Int.negSucc 1402619, Int.ofNat 603980, Int.ofNat 4267031,
    Int.ofNat 3686073, Int.negSucc 4341339, Int.negSucc 16390741, Int.ofNat 25500951, Int.negSucc 321076574, Int.ofNat 1909855768, Int.negSucc 6988118067, Int.ofNat 16478035082,
    Int.negSucc 16135957676, Int.negSucc 28859174042, Int.ofNat 124198461182, Int.negSucc 191261488306, Int.ofNat 143063633458, Int.negSucc 26473115973, Int.negSucc 26527148188, Int.negSucc 2162183715
],
  [
    Int.negSucc 2275558360168, Int.ofNat 1558881649912, Int.ofNat 2984940106452, Int.negSucc 2963543704348, Int.negSucc 364890584303, Int.ofNat 1909325768783, Int.negSucc 716522645909, Int.negSucc 519908717571,
    Int.ofNat 490602711049, Int.negSucc 34417238883, Int.negSucc 118450305610, Int.ofNat 56487230942, Int.negSucc 3028722589, Int.negSucc 6150150181, Int.ofNat 2810252690, Int.negSucc 667182440,
    Int.ofNat 97160366, Int.negSucc 7819425, Int.ofNat 1050660, Int.ofNat 280956, Int.negSucc 140172, Int.negSucc 556313, Int.negSucc 303929, Int.ofNat 656460,
    Int.ofNat 126019, Int.negSucc 689832, Int.ofNat 196140, Int.ofNat 554003, Int.negSucc 243588, Int.negSucc 191564, Int.ofNat 158569, Int.negSucc 201331,
    Int.negSucc 179026, Int.ofNat 275995, Int.negSucc 4976, Int.negSucc 458159, Int.ofNat 878866, Int.ofNat 2702562, Int.negSucc 509252, Int.negSucc 8465575,
    Int.negSucc 8917004, Int.ofNat 7947608, Int.ofNat 34471795, Int.negSucc 41486504, Int.ofNat 570191995, Int.negSucc 3331726904, Int.ofNat 11743176200, Int.negSucc 25922886552,
    Int.ofNat 17703531803, Int.ofNat 73881878877, Int.negSucc 247073794779, Int.ofNat 349345942659, Int.negSucc 233813123415, Int.ofNat 5586636308, Int.ofNat 93962157917, Int.negSucc 42726858172
]
]

private def cd_HH_l2a_c7_fst_p4 : List (List Int) := [
  [
    Int.ofNat 590125932819, Int.negSucc 178937960162, Int.negSucc 990034685476, Int.ofNat 406279215482, Int.ofNat 583277996587, Int.negSucc 407010659684, Int.negSucc 211898142319, Int.ofNat 267188314573,
    Int.negSucc 646972733, Int.negSucc 98398467689, Int.ofNat 41731754468, Int.ofNat 5720898732, Int.negSucc 11279214270, Int.ofNat 4951679755, Int.negSucc 1255111913, Int.ofNat 205657278,
    Int.negSucc 21733406, Int.ofNat 1291228, Int.ofNat 73162, Int.ofNat 191415, Int.ofNat 145918, Int.ofNat 22137, Int.negSucc 133866, Int.negSucc 196335,
    Int.ofNat 3112, Int.ofNat 135683, Int.ofNat 14821, Int.negSucc 1385, Int.ofNat 66705, Int.negSucc 51045, Int.negSucc 102476, Int.ofNat 80199,
    Int.ofNat 113820, Int.negSucc 118029, Int.negSucc 156179, Int.ofNat 105161, Int.negSucc 22529, Int.negSucc 473139, Int.ofNat 296540, Int.ofNat 2337173,
    Int.ofNat 1870003, Int.negSucc 3904932, Int.negSucc 11093291, Int.ofNat 17608194, Int.negSucc 188893555, Int.ofNat 1142761723, Int.negSucc 4092743974, Int.ofNat 9186942696,
    Int.negSucc 6803483355, Int.negSucc 25166044042, Int.ofNat 88420975339, Int.negSucc 130509916789, Int.ofNat 96884338370, Int.negSucc 19950756947, Int.negSucc 16487327782, Int.ofNat 1277424529
],
  [
    Int.negSucc 3155743026960, Int.ofNat 1809139116543, Int.ofNat 4477419976586, Int.negSucc 3542654149875, Int.negSucc 1270706464824, Int.ofNat 2509539508332, Int.negSucc 371149463671, Int.negSucc 927905100482,
    Int.ofNat 482078230546, Int.ofNat 120227194539, Int.negSucc 181440588687, Int.ofNat 46423163262, Int.ofNat 14690631338, Int.negSucc 13783701393, Int.ofNat 4721223920, Int.negSucc 976249690,
    Int.ofNat 129263919, Int.negSucc 9853698, Int.ofNat 730282, Int.negSucc 46108, Int.negSucc 234142, Int.negSucc 399836, Int.negSucc 1105, Int.ofNat 705007,
    Int.negSucc 64134, Int.negSucc 632929, Int.ofNat 267425, Int.ofNat 311331, Int.negSucc 314184, Int.ofNat 40565, Int.ofNat 201741, Int.negSucc 319631,
    Int.negSucc 143422, Int.ofNat 354897, Int.negSucc 19760, Int.negSucc 368027, Int.ofNat 940048, Int.ofNat 2041004, Int.negSucc 1447376, Int.negSucc 7610731,
    Int.negSucc 5915921, Int.ofNat 9490743, Int.ofNat 31334018, Int.negSucc 47884816, Int.ofNat 580163246, Int.negSucc 3457584444, Int.ofNat 12451282448, Int.negSucc 28476377437,
    Int.ofNat 23902023823, Int.ofNat 65626924252, Int.negSucc 246009487976, Int.ofNat 365920612530, Int.negSucc 266478764126, Int.ofNat 42278613084, Int.ofNat 60338869377, Int.negSucc 10359764962
],
  [
    Int.ofNat 2696880511816, Int.negSucc 1770211320805, Int.negSucc 3611694122074, Int.ofNat 3387981575954, Int.ofNat 600106166362, Int.negSucc 2232633694238, Int.ofNat 712741301552, Int.ofNat 661607170382,
    Int.negSucc 538026878663, Int.ofNat 3966028842, Int.ofNat 144167075899, Int.negSucc 59960845673, Int.negSucc 548696644, Int.ofNat 8440423422, Int.negSucc 3511072646, Int.ofNat 801930567,
    Int.negSucc 113998633, Int.ofNat 8934593, Int.negSucc 1211657, Int.negSucc 241713, Int.ofNat 277367, Int.ofNat 703202, Int.ofNat 325808, Int.negSucc 916105,
    Int.negSucc 231627, Int.ofNat 943631, Int.negSucc 157880, Int.negSucc 737559, Int.ofNat 311801, Int.ofNat 276351, Int.negSucc 279788, Int.ofNat 250417,
    Int.ofNat 354700, Int.negSucc 420436, Int.negSucc 206399, Int.ofNat 713261, Int.negSucc 916823, Int.negSucc 3903381, Int.ofNat 436701, Int.ofNat 12686212,
    Int.ofNat 13518216, Int.negSucc 13312093, Int.negSucc 53635105, Int.ofNat 67682269, Int.negSucc 878067447, Int.ofNat 5168448431, Int.negSucc 18285992856, Int.ofNat 40517369360,
    Int.negSucc 28164147259, Int.negSucc 114564703732, Int.ofNat 387171763769, Int.negSucc 552826154636, Int.ofNat 379531397032, Int.negSucc 26853391761, Int.negSucc 129670651391, Int.ofNat 52319317361
],
  [
    Int.negSucc 5105638063504, Int.ofNat 3337352833247, Int.ofNat 6850605407031, Int.negSucc 6391266449472, Int.negSucc 1165790388331, Int.ofNat 4220415810835, Int.negSucc 1324793530560, Int.negSucc 1259998325353,
    Int.ofNat 1010368361805, Int.negSucc 964644963, Int.negSucc 273447655534, Int.ofNat 112185290453, Int.ofNat 1799813887, Int.negSucc 16187598598, Int.ofNat 6679818231, Int.negSucc 1520011241,
    Int.ofNat 215492594, Int.negSucc 17214824, Int.ofNat 1871757, Int.ofNat 383082, Int.negSucc 260806, Int.negSucc 937474, Int.negSucc 413500, Int.ofNat 1221003,
    Int.ofNat 52480, Int.negSucc 1254669, Int.ofNat 499784, Int.ofNat 904466, Int.negSucc 536052, Int.negSucc 212112, Int.ofNat 305407, Int.negSucc 469160,
    Int.negSucc 244715, Int.ofNat 612843, Int.negSucc 119959, Int.negSucc 880404, Int.ofNat 1780868, Int.ofNat 4620598, Int.negSucc 1878621, Int.negSucc 15243712,
    Int.negSucc 13604075, Int.ofNat 17009626, Int.ofNat 61787496, Int.negSucc 91367609, Int.ofNat 1133698608, Int.negSucc 6739330153, Int.ofNat 24359751177, Int.negSucc 56129986140,
    Int.ofNat 49070494981, Int.ofNat 121248816118, Int.negSucc 467814231763, Int.ofNat 700230104461, Int.negSucc 510818326689, Int.ofNat 80233830006, Int.ofNat 115359606291, Int.negSucc 15875726547
],
  [
    Int.ofNat 5810611434557, Int.negSucc 3758568984923, Int.negSucc 7834630683837, Int.ofNat 7210275339109, Int.ofNat 1412937582362, Int.negSucc 4788160695120, Int.ofNat 1437791292702, Int.ofNat 1457638118047,
    Int.negSucc 1127841337056, Int.negSucc 17815849773, Int.ofNat 313232162571, Int.negSucc 124134783262, Int.negSucc 4160483707, Int.ofNat 19012169550, Int.negSucc 7694562928, Int.ofNat 1735722956,
    Int.negSucc 244676384, Int.ofNat 19318692, Int.negSucc 2241613, Int.negSucc 424161, Int.ofNat 420517, Int.ofNat 1208542, Int.ofNat 516233, Int.negSucc 1600608,
    Int.negSucc 208564, Int.ofNat 1626312, Int.negSucc 475565, Int.negSucc 1191550, Int.ofNat 626384, Int.ofNat 340372, Int.negSucc 439653, Int.ofNat 541124,
    Int.ofNat 454676, Int.negSucc 757282, Int.negSucc 79122, Int.ofNat 1144932, Int.negSucc 1997094, Int.negSucc 6257771, Int.ofNat 1721052, Int.ofNat 20594578,
    Int.ofNat 20123259, Int.negSucc 22135629, Int.negSucc 85168458, Int.ofNat 115004462, Int.negSucc 1469412841, Int.ofNat 8681430433, Int.negSucc 30988321334, Int.ofNat 69830157753,
    Int.negSucc 54029123224, Int.negSucc 176891572602, Int.ofNat 629352852476, Int.negSucc 915755563485, Int.ofNat 644078567921, Int.negSucc 67625598130, Int.negSucc 190433422178, Int.ofNat 61105030834
],
  [
    Int.negSucc 4494787929573, Int.ofNat 2582229212831, Int.ofNat 6372010799185, Int.negSucc 5054541863714, Int.negSucc 1798007449287, Int.ofNat 3576337735797, Int.negSucc 538224634202, Int.negSucc 1318309727576,
    Int.ofNat 689611418728, Int.ofNat 168640121941, Int.negSucc 258134207592, Int.ofNat 66599738898, Int.ofNat 20635806088, Int.negSucc 19551733226, Int.ofNat 6711755358, Int.negSucc 1389706568,
    Int.ofNat 184258218, Int.negSucc 13950572, Int.ofNat 1147547, Int.negSucc 77659, Int.negSucc 438649, Int.negSucc 677580, Int.negSucc 49197, Int.ofNat 1181074,
    Int.ofNat 37534, Int.negSucc 1105700, Int.ofNat 310202, Int.ofNat 635277, Int.negSucc 487032, Int.negSucc 68517, Int.ofNat 398919, Int.negSucc 458240,
    Int.negSucc 379875, Int.ofNat 646276, Int.ofNat 217671, Int.negSucc 831185, Int.ofNat 1223302, Int.ofNat 4083942, Int.negSucc 1794481, Int.negSucc 14881326,
    Int.negSucc 12819307, Int.ofNat 19314251, Int.ofNat 63485225, Int.negSucc 98151920, Int.ofNat 1147609583, Int.negSucc 6874509535, Int.ofNat 24860054411, Int.negSucc 57132028405,
    Int.ofNat 48966281090, Int.ofNat 128615400063, Int.negSucc 490101549546, Int.ofNat 735631503224, Int.negSucc 545486933512, Int.ofNat 103063343094, Int.ofNat 101749941122, Int.negSucc 3849591029
],
  [
    Int.ofNat 7434983015402, Int.negSucc 4423123769021, Int.negSucc 10394665567088, Int.ofNat 8604841724309, Int.ofNat 2644918612950, Int.negSucc 5974962718209, Int.ofNat 1158196479583, Int.ofNat 2091383258208,
    Int.negSucc 1225907194816, Int.negSucc 206646123283, Int.ofNat 419540837606, Int.negSucc 123872842725, Int.negSucc 26010784215, Int.ofNat 30080323042, Int.negSucc 10747730602, Int.ofNat 2276729326,
    Int.negSucc 307065421, Int.ofNat 23705055, Int.negSucc 1985442, Int.negSucc 42674, Int.ofNat 535555, Int.ofNat 1058564, Int.ofNat 157529, Int.negSucc 1727144,
    Int.ofNat 67654, Int.ofNat 1634371, Int.negSucc 641222, Int.negSucc 941156, Int.ofNat 772061, Int.ofNat 49325, Int.negSucc 511011, Int.ofNat 735845,
    Int.ofNat 395643, Int.negSucc 928398, Int.negSucc 12262, Int.ofNat 1130642, Int.negSucc 2229156, Int.negSucc 5694461, Int.ofNat 3238343, Int.ofNat 20514148,
    Int.ofNat 16537290, Int.negSucc 26039617, Int.negSucc 85133817, Int.ofNat 135122661, Int.negSucc 1594560173, Int.ofNat 9548751366, Int.negSucc 34663632658, Int.ofNat 80302734069,
    Int.negSucc 71863441657, Int.negSucc 168794799020, Int.ofNat 665038117893, Int.negSucc 1006980751504, Int.ofNat 751586256476, Int.negSucc 146384137425, Int.negSucc 133680526887, Int.negSucc 3278597425
],
  [
    Int.negSucc 6997950128215, Int.ofNat 4393100863091, Int.ofNat 9563323235020, Int.negSucc 8468818085085, Int.negSucc 1990848452676, Int.ofNat 5713860861111, Int.negSucc 1495991707446, Int.negSucc 1833508576296,
    Int.ofNat 1283101497752, Int.ofNat 84989262002, Int.negSucc 383672467367, Int.ofNat 137394096163, Int.ofNat 12166047706, Int.negSucc 24886325468, Int.ofNat 9578672515, Int.negSucc 2109664228,
    Int.ofNat 292641363, Int.negSucc 22856602, Int.ofNat 2445001, Int.ofNat 314706, Int.negSucc 577869, Int.negSucc 1344581, Int.negSucc 467589, Int.ofNat 1928622,
    Int.ofNat 214900, Int.negSucc 1938591, Int.ofNat 538009, Int.ofNat 1358703, Int.negSucc 775514, Int.negSucc 360184, Int.ofNat 593390, Int.negSucc 669438,
    Int.negSucc 603630, Int.ofNat 1011091, Int.ofNat 243184, Int.negSucc 1500659, Int.ofNat 2185797, Int.ofNat 7542594, Int.negSucc 2294380, Int.negSucc 25643001,
    Int.negSucc 23891292, Int.ofNat 30455850, Int.ofNat 107812927, Int.negSucc 158583793, Int.ofNat 1916346258, Int.negSucc 11423240361, Int.ofNat 41195312567, Int.negSucc 94338495007,
    Int.ofNat 79547294992, Int.ofNat 216044657891, Int.negSucc 812591130763, Int.ofNat 1210610814168, Int.negSucc 884463434766, Int.ofNat 145553619419, Int.ofNat 192317118785, Int.negSucc 26354121500
]
]

private def cd_HH_l2a_c7_fst_p5 : List (List Int) := [
  [
    Int.ofNat 8857105952441, Int.negSucc 5567197638349, Int.negSucc 12097060777638, Int.ofNat 10729651346740, Int.ofNat 2504103391033, Int.negSucc 7233763576620, Int.ofNat 1905813085210, Int.ofNat 2315829694647,
    Int.negSucc 1627548548120, Int.negSucc 104152400974, Int.ofNat 485104008965, Int.negSucc 174459849945, Int.negSucc 15038368381, Int.ofNat 31394722226, Int.negSucc 12107323231, Int.ofNat 2668954444,
    Int.negSucc 370409014, Int.ofNat 29241253, Int.negSucc 2765042, Int.negSucc 349064, Int.ofNat 507873, Int.ofNat 1380017, Int.ofNat 435850, Int.negSucc 2015336,
    Int.ofNat 44623, Int.ofNat 2023519, Int.negSucc 851678, Int.negSucc 1330914, Int.ofNat 941631, Int.ofNat 212107, Int.negSucc 569427, Int.ofNat 841268,
    Int.ofNat 413387, Int.negSucc 1143948, Int.ofNat 109229, Int.ofNat 1548395, Int.negSucc 2795877, Int.negSucc 7334914, Int.ofNat 3781908, Int.ofNat 25455513,
    Int.ofNat 20447631, Int.negSucc 32368717, Int.negSucc 104748933, Int.ofNat 174070852, Int.negSucc 2020163552, Int.ofNat 12144038670, Int.negSucc 44472965767, Int.ofNat 104555299578,
    Int.negSucc 100303992144, Int.negSucc 194577296219, Int.ofNat 819589684032, Int.negSucc 1266588638362, Int.ofNat 968323554503, Int.negSucc 219997378640, Int.negSucc 129544857201, Int.negSucc 44201088376
],
  [
    Int.negSucc 9666001725799, Int.ofNat 6035094920030, Int.ofNat 13240776189967, Int.negSucc 11644465295378, Int.negSucc 2820845341391, Int.ofNat 7878761975670, Int.negSucc 2008297567295, Int.negSucc 2551317505009,
    Int.ofNat 1753506145877, Int.ofNat 132996361656, Int.negSucc 531428978875, Int.ofNat 186744993305, Int.ofNat 18578891440, Int.negSucc 34865628288, Int.ofNat 13307722991, Int.negSucc 2918613341,
    Int.ofNat 403622759, Int.negSucc 31732818, Int.ofNat 3013567, Int.ofNat 349300, Int.negSucc 604037, Int.negSucc 1537960, Int.negSucc 466027, Int.ofNat 2267409,
    Int.negSucc 6957, Int.negSucc 2260887, Int.ofNat 892807, Int.ofNat 1481283, Int.negSucc 1030212, Int.negSucc 246566, Int.ofNat 652675, Int.negSucc 923641,
    Int.negSucc 509738, Int.ofNat 1261930, Int.negSucc 42860, Int.negSucc 1712011, Int.ofNat 3030071, Int.ofNat 8252145, Int.negSucc 4006905, Int.negSucc 28654120,
    Int.negSucc 23647347, Int.ofNat 35999843, Int.ofNat 118433067, Int.negSucc 191834519, Int.ofNat 2245662852, Int.negSucc 13474713341, Int.ofNat 49174291590, Int.negSucc 114935509178,
    Int.ofNat 107334634201, Int.ofNat 224737431622, Int.negSucc 920598865148, Int.ofNat 1410665764557, Int.negSucc 1067583866280, Int.ofNat 227862274161, Int.ofNat 162524901588, Int.ofNat 30824443052
],
  [
    Int.ofNat 6603778803626, Int.negSucc 3780052505789, Int.negSucc 9374619556476, Int.ofNat 7403580456431, Int.ofNat 2670799182134, Int.negSucc 5247811628781, Int.ofNat 766511077295, Int.ofNat 1944005285886,
    Int.negSucc 1004937774335, Int.negSucc 254207339729, Int.ofNat 379707374763, Int.negSucc 96510264119, Int.negSucc 31075134457, Int.ofNat 28932075429, Int.negSucc 9893226489, Int.ofNat 2043566135,
    Int.negSucc 270487717, Int.ofNat 20640661, Int.negSucc 1414070, Int.ofNat 220027, Int.ofNat 548015, Int.ofNat 762066, Int.negSucc 67072, Int.negSucc 1496495,
    Int.ofNat 133216, Int.ofNat 1408713, Int.negSucc 544762, Int.negSucc 734832, Int.ofNat 724325, Int.negSucc 17178, Int.negSucc 539503, Int.ofNat 674079,
    Int.ofNat 407766, Int.negSucc 992344, Int.negSucc 200906, Int.ofNat 1237686, Int.negSucc 1647711, Int.negSucc 5061437, Int.ofNat 3289346, Int.ofNat 19430797,
    Int.ofNat 13646180, Int.negSucc 29465240, Int.negSucc 83192564, Int.ofNat 155453530, Int.negSucc 1667459088, Int.ofNat 10155730770, Int.negSucc 37624633631, Int.ofNat 89876665068,
    Int.negSucc 91976929227, Int.negSucc 148075639275, Int.ofNat 675897539558, Int.negSucc 1075505738264, Int.ofNat 859589880231, Int.negSucc 252187217153, Int.negSucc 41097718909, Int.negSucc 98050167159
],
  [
    Int.negSucc 8300090282457, Int.ofNat 4754302910779, Int.ofNat 11779398868743, Int.negSucc 9310439774485, Int.negSucc 3349475622043, Int.ofNat 6596664360523, Int.negSucc 969221093654, Int.negSucc 2441075922875,
    Int.ofNat 1264730392020, Int.ofNat 317896067993, Int.negSucc 476999186126, Int.ofNat 121561602049, Int.ofNat 38889471739, Int.negSucc 36315430041, Int.ofNat 12427012453, Int.negSucc 2567909200,
    Int.ofNat 339927809, Int.negSucc 26196577, Int.ofNat 1508467, Int.negSucc 298675, Int.negSucc 484763, Int.negSucc 691562, Int.ofNat 209260, Int.ofNat 1507442,
    Int.negSucc 443170, Int.negSucc 1379130, Int.ofNat 834818, Int.ofNat 566482, Int.negSucc 862100, Int.ofNat 248879, Int.ofNat 497463, Int.negSucc 841429,
    Int.negSucc 187245, Int.ofNat 1079075, Int.negSucc 156384, Int.negSucc 1154941, Int.ofNat 2158245, Int.ofNat 4275587, Int.negSucc 4846138, Int.negSucc 17629226,
    Int.negSucc 8383521, Int.ofNat 29735750, Int.ofNat 73463119, Int.negSucc 161060839, Int.ofNat 1651777383, Int.negSucc 10162322392, Int.ofNat 38282608170, Int.negSucc 93915971526,
    Int.ofNat 106724554082, Int.ofNat 115544852303, Int.negSucc 635601772375, Int.ofNat 1058407954716, Int.negSucc 888006749577, Int.ofNat 314835964258, Int.negSucc 29910537324, Int.ofNat 166234801657
],
  [
    Int.ofNat 7414929420288, Int.negSucc 4515185622713, Int.negSucc 10266442680521, Int.ofNat 8748229383836, Int.ofNat 2411306152419, Int.negSucc 5997947984331, Int.ofNat 1338699182087, Int.ofNat 2023388231014,
    Int.negSucc 1280346780862, Int.negSucc 156398448295, Int.ofNat 413037038732, Int.negSucc 132816333923, Int.negSucc 20397975186, Int.ofNat 28451782497, Int.negSucc 10475862421, Int.ofNat 2255290088,
    Int.negSucc 307870445, Int.ofNat 24123506, Int.negSucc 1920591, Int.negSucc 40675, Int.ofNat 450094, Int.ofNat 928145, Int.ofNat 138658, Int.negSucc 1570322,
    Int.ofNat 167524, Int.ofNat 1564243, Int.negSucc 721035, Int.negSucc 934313, Int.ofNat 812136, Int.ofNat 65496, Int.negSucc 516040, Int.ofNat 722969,
    Int.ofNat 326718, Int.negSucc 1072569, Int.ofNat 4745, Int.ofNat 1413819, Int.negSucc 2050730, Int.negSucc 5657393, Int.ofNat 3707336, Int.ofNat 20862547,
    Int.ofNat 14169386, Int.negSucc 31229186, Int.negSucc 87553957, Int.ofNat 170100039, Int.negSucc 1818000369, Int.ofNat 11093368514, Int.negSucc 41376390363, Int.ofNat 99980230852,
    Int.negSucc 107313749016, Int.negSucc 145579662985, Int.ofNat 715397187551, Int.negSucc 1158439940714, Int.ofNat 941226167676, Int.negSucc 294261782324, Int.negSucc 19907885267, Int.negSucc 132595517526
],
  [
    Int.negSucc 5668335054376, Int.ofNat 3426964053037, Int.ofNat 7871377302432, Int.negSucc 6647442940793, Int.negSucc 1896009997324, Int.ofNat 4574188337171, Int.negSucc 979911239456, Int.negSucc 1560216049172,
    Int.ofNat 964354897989, Int.ofNat 131170786880, Int.negSucc 316711928064, Int.ofNat 99200158386, Int.ofNat 16934614629, Int.negSucc 22118685478, Int.ofNat 8065977197, Int.negSucc 1727403638,
    Int.ofNat 234941871, Int.negSucc 18597360, Int.ofNat 1125248, Int.negSucc 94491, Int.negSucc 214916, Int.negSucc 417514, Int.ofNat 69275, Int.ofNat 891589,
    Int.negSucc 371206, Int.negSucc 903959, Int.ofNat 665481, Int.ofNat 441240, Int.negSucc 621601, Int.ofNat 115452, Int.ofNat 318207, Int.negSucc 553891,
    Int.negSucc 42078, Int.ofNat 836859, Int.negSucc 189171, Int.negSucc 1027225, Int.ofNat 1419267, Int.ofNat 2986569, Int.negSucc 3636309, Int.negSucc 12274390,
    Int.negSucc 3957154, Int.ofNat 23809147, Int.ofNat 51270410, Int.negSucc 135931872, Int.ofNat 1295295191, Int.negSucc 8097629670, Int.ofNat 31240954562, Int.negSucc 79325585099,
    Int.ofNat 101160322041, Int.ofNat 57320899453, Int.negSucc 465473789554, Int.ofNat 830973988326, Int.negSucc 747460920514, Int.ofNat 328907162323, Int.negSucc 110634065510, Int.ofNat 215776533719
],
  [
    Int.ofNat 5979446729353, Int.negSucc 3540364272720, Int.negSucc 8374928397459, Int.ofNat 6892155838937, Int.ofNat 2161933257781, Int.negSucc 4795863215240, Int.ofNat 901888763795, Int.ofNat 1689574628296,
    Int.negSucc 975255194316, Int.negSucc 173921841348, Int.ofNat 337711364786, Int.negSucc 97878782549, Int.negSucc 21866075527, Int.ofNat 24445403100, Int.negSucc 8683261716, Int.ofNat 1832968779,
    Int.negSucc 246616267, Int.ofNat 19545225, Int.negSucc 885613, Int.ofNat 194434, Int.ofNat 111773, Int.ofNat 213976, Int.negSucc 229478, Int.negSucc 678445,
    Int.ofNat 602599, Int.ofNat 648435, Int.negSucc 788972, Int.negSucc 151008, Int.ofNat 615551, Int.negSucc 326879, Int.negSucc 215115, Int.ofNat 589239,
    Int.negSucc 177304, Int.negSucc 752982, Int.ofNat 463765, Int.ofNat 744096, Int.negSucc 1520870, Int.negSucc 1491512, Int.ofNat 4379482, Int.ofNat 7758066,
    Int.negSucc 2418198, Int.negSucc 19544955, Int.negSucc 30685333, Int.ofNat 115567702, Int.negSucc 1015904620, Int.ofNat 6475209896, Int.negSucc 25685614111, Int.ofNat 67815089462,
    Int.negSucc 96931066555, Int.negSucc 10649423318, Int.ofNat 329412769268, Int.negSucc 648412297170, Int.ofNat 632552970894, Int.negSucc 335609507055, Int.ofNat 169744064873, Int.negSucc 250125645230
],
  [
    Int.negSucc 971708341438, Int.ofNat 260249878564, Int.ofNat 1662222042244, Int.negSucc 612649233609, Int.negSucc 1033279044358, Int.ofNat 653928604551, Int.ofNat 409451809342, Int.negSucc 457876569245,
    Int.negSucc 19450918965, Int.ofNat 178111446127, Int.negSucc 69876787749, Int.negSucc 12749778223, Int.ofNat 20459124553, Int.negSucc 8668745617, Int.ofNat 2147201718, Int.negSucc 343145888,
    Int.ofNat 35217239, Int.negSucc 2477761, Int.negSucc 783603, Int.negSucc 568052, Int.ofNat 1500, Int.ofNat 533946, Int.ofNat 559588, Int.negSucc 266864,
    Int.negSucc 469757, Int.ofNat 315145, Int.ofNat 195928, Int.negSucc 494011, Int.negSucc 126444, Int.ofNat 380096, Int.ofNat 45248, Int.negSucc 133816,
    Int.ofNat 191139, Int.ofNat 281303, Int.negSucc 53652, Int.negSucc 178546, Int.negSucc 308384, Int.negSucc 1595869, Int.negSucc 2078992, Int.ofNat 2413909,
    Int.ofNat 9809505, Int.ofNat 8396778, Int.negSucc 7908139, Int.negSucc 52587209, Int.ofNat 231103404, Int.negSucc 1799775762, Int.ofNat 8583182914, Int.negSucc 27493517320,
    Int.ofNat 57446236368, Int.negSucc 60158818005, Int.negSucc 24653669388, Int.ofNat 178653557457, Int.negSucc 280292165372, Int.ofNat 269024216263, Int.negSucc 233714557133, Int.ofNat 244602249685
]
]

private def cd_HH_l2a_c7_fst_p6 : List (List Int) := [
  [
    Int.negSucc 1187558117136, Int.ofNat 1215623296863, Int.ofNat 1173500733770, Int.negSucc 2194203575955, Int.ofNat 679549999425, Int.ofNat 1156884809264, Int.negSucc 1083423725723, Int.negSucc 37735659244,
    Int.ofNat 483261091172, Int.negSucc 209134925205, Int.negSucc 42754481824, Int.ofNat 66077771405, Int.negSucc 23160185891, Int.ofNat 2783396098, Int.ofNat 527145715, Int.negSucc 290510594,
    Int.ofNat 56979963, Int.negSucc 4771163, Int.ofNat 1959400, Int.ofNat 854992, Int.negSucc 263617, Int.negSucc 1238051, Int.negSucc 931784, Int.ofNat 1130307,
    Int.ofNat 767472, Int.negSucc 1217372, Int.negSucc 106487, Int.ofNat 1244487, Int.negSucc 131696, Int.negSucc 703930, Int.ofNat 215053, Int.negSucc 60845,
    Int.negSucc 565125, Int.ofNat 73805, Int.ofNat 299204, Int.negSucc 485542, Int.ofNat 1104798, Int.ofNat 5458240, Int.ofNat 2071952, Int.negSucc 14620198,
    Int.negSucc 23861320, Int.ofNat 3267487, Int.ofNat 59634818, Int.negSucc 5512325, Int.ofNat 568628811, Int.negSucc 2861159028, Int.ofNat 7657245760, Int.negSucc 7514457189,
    Int.negSucc 37566250697, Int.ofNat 175291591711, Int.negSucc 338117682401, Int.ofNat 323194185180, Int.negSucc 47049266315, Int.negSucc 272672050111, Int.ofNat 381048262017, Int.negSucc 320553353056
],
  [
    Int.ofNat 5937074948, Int.negSucc 83129161976, Int.ofNat 67012841502, Int.ofNat 135908167267, Int.negSucc 168703077839, Int.negSucc 38796431136, Int.ofNat 141230222213, Int.negSucc 42724971642,
    Int.negSucc 46924142729, Int.ofNat 37438970046, Int.negSucc 3016783814, Int.negSucc 7522431661, Int.ofNat 4287738295, Int.negSucc 1164608264, Int.ofNat 177630203, Int.negSucc 9190341,
    Int.negSucc 1577623, Int.negSucc 336098, Int.negSucc 896081, Int.negSucc 306901, Int.ofNat 357901, Int.ofNat 758567, Int.ofNat 455733, Int.negSucc 829099,
    Int.negSucc 649759, Int.ofNat 812288, Int.ofNat 304394, Int.negSucc 768396, Int.ofNat 23324, Int.ofNat 472936, Int.negSucc 242819, Int.negSucc 2709,
    Int.ofNat 588262, Int.negSucc 45699, Int.negSucc 572934, Int.ofNat 319187, Int.negSucc 291912, Int.negSucc 3876666, Int.negSucc 2046148, Int.ofNat 11090888,
    Int.ofNat 18808208, Int.negSucc 3649591, Int.negSucc 48165382, Int.ofNat 4577355, Int.negSucc 419180940, Int.ofNat 2097536336, Int.negSucc 5313035081, Int.ofNat 3505800887,
    Int.ofNat 35295266232, Int.negSucc 147300524159, Int.ofNat 275603871330, Int.negSucc 258999763879, Int.ofNat 36548418870, Int.ofNat 216586762609, Int.negSucc 303661121778, Int.ofNat 260336859086
],
  [
    Int.negSucc 3685669908722, Int.ofNat 2116886483168, Int.ofNat 5226179929110, Int.negSucc 4144648318088, Int.negSucc 1476777078044, Int.ofNat 2934513646210, Int.negSucc 440319697747, Int.negSucc 1083046068093,
    Int.ofNat 566107897154, Int.ofNat 138748326300, Int.negSucc 212090658399, Int.ofNat 54734440759, Int.ofNat 16913603348, Int.negSucc 16037454590, Int.ofNat 5504641474, Int.negSucc 1139965351,
    Int.ofNat 151083912, Int.negSucc 11139843, Int.ofNat 1347794, Int.ofNat 101559, Int.negSucc 502759, Int.negSucc 916728, Int.negSucc 247964, Int.ofNat 1328570,
    Int.ofNat 313113, Int.negSucc 1208940, Int.ofNat 116173, Int.ofNat 787111, Int.negSucc 369534, Int.negSucc 207948, Int.ofNat 374569, Int.negSucc 376021,
    Int.negSucc 519675, Int.ofNat 406641, Int.ofNat 314101, Int.negSucc 537244, Int.ofNat 1290022, Int.ofNat 4552832, Int.negSucc 430418, Int.negSucc 15030560,
    Int.negSucc 18030950, Int.ofNat 11949671, Int.ofNat 63151660, Int.negSucc 50161296, Int.ofNat 859199039, Int.negSucc 4844665296, Int.ofNat 15903683051, Int.negSucc 30440942935,
    Int.negSucc 644551986, Int.ofNat 165495478081, Int.negSucc 430854150335, Int.ofNat 537220055125, Int.negSucc 286493695083, Int.negSucc 107994241458, Int.ofNat 268811102670, Int.negSucc 189926478868
],
  [
    Int.ofNat 5300773645752, Int.negSucc 3308082989987, Int.negSucc 7263496832630, Int.ofNat 6384269167527, Int.ofNat 1551873726778, Int.negSucc 4322690518068, Int.ofNat 1098476242008, Int.ofNat 1402165717352,
    Int.negSucc 961872222815, Int.negSucc 73940435798, Int.ofNat 291996176727, Int.negSucc 102478942904, Int.negSucc 10227752043, Int.ofNat 19140204696, Int.negSucc 7301158916, Int.ofNat 1601244489,
    Int.negSucc 221425228, Int.ofNat 16827123, Int.negSucc 2363484, Int.negSucc 383169, Int.ofNat 702469, Int.ofNat 1503496, Int.ofNat 604927, Int.negSucc 2022147,
    Int.negSucc 588066, Int.ofNat 1982571, Int.negSucc 183730, Int.negSucc 1481654, Int.ofNat 590097, Int.ofNat 543880, Int.negSucc 608663, Int.ofNat 513023,
    Int.ofNat 852943, Int.negSucc 759985, Int.negSucc 571769, Int.ofNat 1250011, Int.negSucc 1849031, Int.negSucc 8081027, Int.ofNat 359773, Int.ofNat 26200927,
    Int.ofNat 30338266, Int.negSucc 24139799, Int.negSucc 111110694, Int.ofNat 114000689, Int.negSucc 1652881528, Int.ofNat 9549152453, Int.negSucc 32721764016, Int.ofNat 68344333839,
    Int.negSucc 28543816097, Int.negSucc 262451663283, Int.ofNat 775451844510, Int.negSucc 1040068041015, Int.ofNat 643859737424, Int.ofNat 63226656513, Int.negSucc 364913730515, Int.ofNat 216609640464
],
  [
    Int.negSucc 5454256037026, Int.ofNat 3400554265158, Int.ofNat 7476547440793, Int.negSucc 6563309487304, Int.negSucc 1603189334724, Int.ofNat 4445249886608, Int.negSucc 1124505784388, Int.negSucc 1443653362211,
    Int.ofNat 987304423574, Int.ofNat 77524731194, Int.negSucc 300371555752, Int.ofNat 105044147540, Int.ofNat 10722319841, Int.negSucc 19745161481, Int.ofNat 7520361340, Int.negSucc 1647877263,
    Int.ofNat 227785786, Int.negSucc 17480416, Int.ofNat 2183665, Int.ofNat 289944, Int.negSucc 641078, Int.negSucc 1330070, Int.negSucc 494957, Int.ofNat 1868581,
    Int.ofNat 437595, Int.negSucc 1862255, Int.ofNat 269449, Int.ofNat 1366619, Int.negSucc 626230, Int.negSucc 469689, Int.ofNat 601550, Int.negSucc 528257,
    Int.negSucc 757755, Int.ofNat 860680, Int.ofNat 515479, Int.negSucc 1380806, Int.ofNat 1723232, Int.ofNat 7615458, Int.negSucc 993646, Int.negSucc 25360348,
    Int.negSucc 26788884, Int.ofNat 27360992, Int.ofNat 108157348, Int.negSucc 136458154, Int.ofNat 1758949327, Int.negSucc 10357684076, Int.ofNat 36569825610, Int.negSucc 80677128420,
    Int.ofNat 54379802503, Int.ofNat 234860893234, Int.negSucc 784409752571, Int.ofNat 1116099767344, Int.negSucc 764271035259, Int.ofNat 52385500974, Int.ofNat 264007512565, Int.negSucc 109856025168
],
  [
    Int.ofNat 8584504320119, Int.negSucc 5247737834470, Int.negSucc 11866825851760, Int.ofNat 10161451608538, Int.ofNat 2748493081646, Int.negSucc 6953612249537, Int.ofNat 1585705862011, Int.ofNat 2331899431478,
    Int.negSucc 1494431732580, Int.negSucc 171537020200, Int.ofNat 477491514102, Int.negSucc 155734116647, Int.negSucc 22499037811, Int.ofNat 32634475413, Int.negSucc 12080622499, Int.ofNat 2608332545,
    Int.negSucc 356736994, Int.ofNat 27789651, Int.negSucc 2542130, Int.negSucc 196737, Int.ofNat 600858, Int.ofNat 1337762, Int.ofNat 327684, Int.negSucc 2055914,
    Int.ofNat 560, Int.ofNat 2008504, Int.negSucc 749222, Int.negSucc 1263792, Int.ofNat 911815, Int.ofNat 178976, Int.negSucc 609939, Int.ofNat 834078,
    Int.ofNat 499724, Int.negSucc 1124624, Int.negSucc 42946, Int.ofNat 1484793, Int.negSucc 2624095, Int.negSucc 7287047, Int.ofNat 3544536, Int.ofNat 25627685,
    Int.ofNat 21360970, Int.negSucc 32220956, Int.negSucc 106542760, Int.ofNat 169269076, Int.negSucc 1991690146, Int.ofNat 11934751510, Int.negSucc 43404293746, Int.ofNat 100846751538,
    Int.negSucc 91520823546, Int.negSucc 207192105626, Int.ofNat 826330242741, Int.negSucc 1256060340215, Int.ofNat 941933147324, Int.negSucc 189668437467, Int.negSucc 158907380620, Int.negSucc 12405010993
],
  [
    Int.negSucc 6389183553070, Int.ofNat 3728376769174, Int.ofNat 9001919160323, Int.negSucc 7277540334174, Int.negSucc 2429942624518, Int.ofNat 5105505346282, Int.negSucc 867167752953, Int.negSucc 1839360262533,
    Int.ofNat 1012422404873, Int.ofNat 212098434750, Int.negSucc 363965004663, Int.ofNat 99838215749, Int.ofNat 26248864085, Int.negSucc 26931521293, Int.ofNat 9405428503, Int.negSucc 1966941706,
    Int.ofNat 262844922, Int.negSucc 20040640, Int.ofNat 1664164, Int.negSucc 103561, Int.negSucc 623618, Int.negSucc 956390, Int.negSucc 90780, Int.ofNat 1681746,
    Int.ofNat 62711, Int.negSucc 1626163, Int.ofNat 451373, Int.ofNat 983857, Int.negSucc 726085, Int.negSucc 159242, Int.ofNat 611168, Int.negSucc 646517,
    Int.negSucc 576973, Int.ofNat 1035891, Int.ofNat 392078, Int.negSucc 1427949, Int.ofNat 1627910, Int.ofNat 6272846, Int.negSucc 2644455, Int.negSucc 22923255,
    Int.negSucc 18976241, Int.ofNat 31946472, Int.ofNat 98762655, Int.negSucc 166395615, Int.ofNat 1855459427, Int.negSucc 11212618021, Int.ofNat 41064437432, Int.negSucc 96291913559,
    Int.ofNat 90873662268, Int.ofNat 186595341593, Int.negSucc 773505040539, Int.ofNat 1195655857709, Int.negSucc 922582014632, Int.ofNat 226922903267, Int.ofNat 102077799485, Int.ofNat 54482868139
],
  [
    Int.ofNat 1751542211670, Int.negSucc 489267534062, Int.negSucc 2977774793893, Int.ofNat 1137690298472, Int.ofNat 1820439541572, Int.negSucc 1189219603365, Int.negSucc 702650736303, Int.ofNat 815631935265,
    Int.ofNat 22629836146, Int.negSucc 311732152861, Int.ofNat 125457134443, Int.ofNat 20954148308, Int.negSucc 35756990753, Int.ofNat 15322952336, Int.negSucc 3823025709, Int.ofNat 616097992,
    Int.negSucc 63919370, Int.ofNat 3914668, Int.ofNat 619508, Int.ofNat 810426, Int.ofNat 404254, Int.negSucc 240400, Int.negSucc 617139, Int.negSucc 374250,
    Int.ofNat 193888, Int.ofNat 266794, Int.negSucc 21611, Int.ofNat 126180, Int.ofNat 267844, Int.negSucc 213879, Int.negSucc 372594, Int.ofNat 246484,
    Int.ofNat 297859, Int.negSucc 624345, Int.negSucc 586110, Int.ofNat 753377, Int.ofNat 390296, Int.negSucc 1195872, Int.ofNat 1765261, Int.ofNat 7800983,
    Int.ofNat 1651480, Int.negSucc 21597526, Int.negSucc 39499102, Int.ofNat 114254017, Int.negSucc 960719501, Int.ofNat 6139637793, Int.negSucc 23876486117, Int.ofNat 60896886065,
    Int.negSucc 78061141506, Int.negSucc 45643479523, Int.ofNat 369340587776, Int.negSucc 669100722472, Int.ofNat 623037301009, Int.negSucc 307833354216, Int.ofNat 134263855504, Int.negSucc 206623247034
]
]

def cd_HH_l2a_c7_fst_M : List (List Int) := cd_HH_l2a_c7_fst_p0 ++ cd_HH_l2a_c7_fst_p1 ++ cd_HH_l2a_c7_fst_p2 ++ cd_HH_l2a_c7_fst_p3 ++ cd_HH_l2a_c7_fst_p4 ++ cd_HH_l2a_c7_fst_p5 ++ cd_HH_l2a_c7_fst_p6
def cd_HH_l2a_c7_fst : List (List Int) × Nat := (cd_HH_l2a_c7_fst_M, 7310199054752494)

private def cd_HH_l2a_c7_snd_p0 : List (List Int) := [
  [
    Int.negSucc 5215, Int.ofNat 7654, Int.negSucc 10097, Int.ofNat 7191, Int.negSucc 9013, Int.ofNat 6194, Int.negSucc 6972, Int.ofNat 4567,
    Int.negSucc 3796, Int.ofNat 2286, Int.ofNat 402, Int.negSucc 487, Int.ofNat 4890, Int.negSucc 3323, Int.ofNat 8145, Int.negSucc 5502,
    Int.ofNat 8297, Int.negSucc 6087, Int.ofNat 4472, Int.negSucc 4189, Int.negSucc 1536, Int.ofNat 261, Int.negSucc 5342, Int.ofNat 5053,
    Int.negSucc 3653, Int.ofNat 5330, Int.ofNat 1200, Int.negSucc 1431, Int.ofNat 3385, Int.negSucc 7241, Int.ofNat 1647, Int.negSucc 643,
    Int.negSucc 1221, Int.ofNat 7702, Int.negSucc 3670, Int.negSucc 1484, Int.ofNat 1196, Int.negSucc 5437, Int.ofNat 5185, Int.ofNat 4929,
    Int.negSucc 7319, Int.negSucc 1369, Int.ofNat 5111, Int.negSucc 619, Int.negSucc 2295, Int.ofNat 805, Int.ofNat 697, Int.negSucc 432,
    Int.negSucc 128, Int.ofNat 152, Int.ofNat 0, Int.negSucc 35, Int.ofNat 7, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14164, Int.ofNat 17567, Int.negSucc 26972, Int.ofNat 15048, Int.negSucc 22660, Int.ofNat 9899, Int.negSucc 14833, Int.ofNat 2196,
    Int.negSucc 3181, Int.negSucc 7276, Int.ofNat 11375, Int.negSucc 16523, Int.ofNat 25573, Int.negSucc 22335, Int.ofNat 33415, Int.negSucc 21361,
    Int.ofNat 28151, Int.negSucc 12257, Int.ofNat 7765, Int.ofNat 2223, Int.negSucc 18291, Int.ofNat 15098, Int.negSucc 29638, Int.ofNat 17831,
    Int.negSucc 11972, Int.ofNat 5285, Int.ofNat 18887, Int.negSucc 16119, Int.ofNat 24089, Int.negSucc 21813, Int.negSucc 4123, Int.ofNat 7393,
    Int.negSucc 20209, Int.ofNat 29540, Int.negSucc 1946, Int.negSucc 11686, Int.ofNat 13740, Int.negSucc 26546, Int.ofNat 4579, Int.ofNat 34282,
    Int.negSucc 20529, Int.negSucc 18820, Int.ofNat 19247, Int.ofNat 4694, Int.negSucc 10500, Int.ofNat 659, Int.ofNat 3868, Int.negSucc 1125,
    Int.negSucc 975, Int.ofNat 540, Int.ofNat 143, Int.negSucc 159, Int.ofNat 0, Int.ofNat 27, Int.negSucc 0, Int.negSucc 2
],
  [
    Int.negSucc 12226, Int.ofNat 17755, Int.negSucc 23648, Int.ofNat 16621, Int.negSucc 21040, Int.ofNat 14186, Int.negSucc 16142, Int.ofNat 10243,
    Int.negSucc 8539, Int.ofNat 4769, Int.ofNat 1472, Int.negSucc 1797, Int.ofNat 12100, Int.negSucc 8362, Int.ofNat 19678, Int.negSucc 13179,
    Int.ofNat 19729, Int.negSucc 14098, Int.ofNat 10229, Int.negSucc 9232, Int.negSucc 4356, Int.ofNat 1292, Int.negSucc 13297, Int.ofNat 12136,
    Int.negSucc 8646, Int.ofNat 12159, Int.ofNat 3594, Int.negSucc 4007, Int.ofNat 8657, Int.negSucc 17247, Int.ofNat 3491, Int.negSucc 1025,
    Int.negSucc 3646, Int.ofNat 18624, Int.negSucc 8347, Int.negSucc 3948, Int.ofNat 3342, Int.negSucc 13301, Int.ofNat 11819, Int.ofNat 12534,
    Int.negSucc 17341, Int.negSucc 3875, Int.ofNat 12332, Int.negSucc 1204, Int.negSucc 5620, Int.ofNat 1847, Int.ofNat 1735, Int.negSucc 1025,
    Int.negSucc 329, Int.ofNat 368, Int.ofNat 7, Int.negSucc 87, Int.ofNat 16, Int.ofNat 8, Int.ofNat 0, Int.ofNat 1
],
  [
    Int.negSucc 7441, Int.ofNat 7791, Int.negSucc 13981, Int.ofNat 5899, Int.negSucc 11145, Int.ofNat 2111, Int.negSucc 6102, Int.negSucc 3354,
    Int.ofNat 1206, Int.negSucc 9668, Int.ofNat 10021, Int.negSucc 15062, Int.ofNat 18108, Int.negSucc 16976, Int.ofNat 21614, Int.negSucc 13168,
    Int.ofNat 16438, Int.negSucc 3710, Int.ofNat 1812, Int.ofNat 7441, Int.negSucc 15390, Int.ofNat 13573, Int.negSucc 21183, Int.ofNat 9808,
    Int.negSucc 6252, Int.negSucc 2097, Int.ofNat 16807, Int.negSucc 13110, Int.ofNat 18220, Int.negSucc 10967, Int.negSucc 6806, Int.ofNat 7893,
    Int.negSucc 17529, Int.ofNat 18017, Int.ofNat 3585, Int.negSucc 9487, Int.ofNat 11262, Int.negSucc 18184, Int.negSucc 2607, Int.ofNat 26742,
    Int.negSucc 9880, Int.negSucc 16750, Int.ofNat 11759, Int.ofNat 5651, Int.negSucc 7157, Int.negSucc 561, Int.ofNat 2871, Int.negSucc 476,
    Int.negSucc 802, Int.ofNat 314, Int.ofNat 147, Int.negSucc 107, Int.negSucc 11, Int.ofNat 23, Int.negSucc 1, Int.negSucc 3
],
  [
    Int.negSucc 17128, Int.ofNat 24362, Int.negSucc 33074, Int.ofNat 22646, Int.negSucc 29250, Int.ofNat 18992, Int.negSucc 22100, Int.ofNat 13147,
    Int.negSucc 11066, Int.ofNat 5178, Int.ofNat 3357, Int.negSucc 4136, Int.ofNat 18486, Int.negSucc 13056, Int.ofNat 28927, Int.negSucc 19012,
    Int.ofNat 28202, Int.negSucc 19150, Int.ofNat 13578, Int.negSucc 11368, Int.negSucc 8014, Int.ofNat 3438, Int.negSucc 20455, Int.ofNat 17530,
    Int.negSucc 12133, Int.ofNat 16036, Int.ofNat 7084, Int.negSucc 7195, Int.ofNat 13816, Int.negSucc 24657, Int.ofNat 3777, Int.negSucc 162,
    Int.negSucc 7038, Int.ofNat 27374, Int.negSucc 10861, Int.negSucc 6789, Int.ofNat 5982, Int.negSucc 19890, Int.ofNat 15564, Int.ofNat 20011,
    Int.negSucc 24595, Int.negSucc 7179, Int.ofNat 18085, Int.negSucc 988, Int.negSucc 8461, Int.ofNat 2450, Int.ofNat 2691, Int.negSucc 1451,
    Int.negSucc 540, Int.ofNat 537, Int.ofNat 27, Int.negSucc 131, Int.ofNat 21, Int.ofNat 14, Int.ofNat 0, Int.ofNat 1
],
  [
    Int.ofNat 5719, Int.negSucc 11204, Int.ofNat 11441, Int.negSucc 11829, Int.ofNat 11349, Int.negSucc 12882, Int.ofNat 10885, Int.negSucc 13887,
    Int.ofNat 9631, Int.negSucc 13965, Int.ofNat 7160, Int.negSucc 11849, Int.ofNat 3295, Int.negSucc 6299, Int.negSucc 1588, Int.ofNat 2760,
    Int.negSucc 6400, Int.ofNat 12602, Int.negSucc 9537, Int.ofNat 17139, Int.negSucc 9320, Int.ofNat 10350, Int.negSucc 4444, Int.negSucc 5628,
    Int.ofNat 4670, Int.negSucc 16027, Int.ofNat 12174, Int.negSucc 7011, Int.ofNat 6566, Int.ofNat 9966, Int.negSucc 11495, Int.ofNat 8529,
    Int.negSucc 11909, Int.negSucc 4501, Int.ofNat 13862, Int.negSucc 4846, Int.ofNat 6230, Int.negSucc 1752, Int.negSucc 16153, Int.ofNat 11449,
    Int.ofNat 10690, Int.negSucc 12152, Int.negSucc 2905, Int.ofNat 7216, Int.negSucc 523, Int.negSucc 2842, Int.ofNat 858, Int.ofNat 769,
    Int.negSucc 437, Int.negSucc 126, Int.ofNat 148, Int.negSucc 5, Int.negSucc 34, Int.ofNat 15, Int.negSucc 2, Int.negSucc 5
],
  [
    Int.negSucc 23493, Int.ofNat 32701, Int.negSucc 45299, Int.ofNat 30189, Int.negSucc 39851, Int.ofNat 24884, Int.negSucc 29711, Int.ofNat 16507,
    Int.negSucc 14151, Int.ofNat 5287, Int.ofNat 6036, Int.negSucc 7484, Int.ofNat 26960, Int.negSucc 19189, Int.ofNat 40947, Int.negSucc 26235,
    Int.ofNat 38936, Int.negSucc 25034, Int.ofNat 17398, Int.negSucc 13486, Int.negSucc 13299, Int.ofNat 6393, Int.negSucc 29854, Int.ofNat 24041,
    Int.negSucc 16096, Int.ofNat 20353, Int.ofNat 12403, Int.negSucc 11553, Int.ofNat 20552, Int.negSucc 33825, Int.ofNat 3295, Int.ofNat 1466,
    Int.negSucc 11800, Int.ofNat 38632, Int.negSucc 13352, Int.negSucc 11048, Int.ofNat 9587, Int.negSucc 28331, Int.ofNat 19727, Int.ofNat 30304,
    Int.negSucc 33615, Int.negSucc 12156, Int.ofNat 25544, Int.negSucc 305, Int.negSucc 12266, Int.ofNat 3085, Int.ofNat 4016, Int.negSucc 1972,
    Int.negSucc 850, Int.ofNat 756, Int.ofNat 63, Int.negSucc 191, Int.ofNat 25, Int.ofNat 22, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23852, Int.negSucc 37017, Int.ofNat 46432, Int.negSucc 35798, Int.ofNat 42214, Int.negSucc 32906, Int.ofNat 34020, Int.negSucc 27559,
    Int.ofNat 20807, Int.negSucc 18908, Int.ofNat 2673, Int.negSucc 6514, Int.negSucc 17640, Int.ofNat 8914, Int.negSucc 33842, Int.ofNat 24475,
    Int.negSucc 37677, Int.ofNat 34070, Int.negSucc 24432, Int.ofNat 29217, Int.ofNat 34, Int.ofNat 5271, Int.ofNat 19130, Int.negSucc 26290,
    Int.ofNat 19085, Int.negSucc 33936, Int.ofNat 4389, Int.ofNat 1945, Int.negSucc 9955, Int.ofNat 38112, Int.negSucc 16589, Int.ofNat 8551,
    Int.negSucc 3203, Int.negSucc 35472, Int.ofNat 26676, Int.ofNat 2372, Int.negSucc 1189, Int.ofNat 21090, Int.negSucc 33532, Int.negSucc 10980,
    Int.ofNat 38377, Int.negSucc 4456, Int.negSucc 23147, Int.ofNat 8621, Int.ofNat 8847, Int.negSucc 5720, Int.negSucc 2070, Int.ofNat 2429,
    Int.ofNat 128, Int.negSucc 731, Int.ofNat 131, Int.ofNat 139, Int.negSucc 61, Int.ofNat 1, Int.negSucc 3, Int.negSucc 7
]
]

private def cd_HH_l2a_c7_snd_p1 : List (List Int) := [
  [
    Int.negSucc 28192, Int.ofNat 38281, Int.negSucc 54285, Int.ofNat 35089, Int.negSucc 47530, Int.ofNat 28408, Int.negSucc 35023, Int.ofNat 18010,
    Int.negSucc 15954, Int.ofNat 4367, Int.ofNat 8578, Int.negSucc 10700, Int.ofNat 33671, Int.negSucc 23821, Int.ofNat 49871, Int.negSucc 30754,
    Int.ofNat 46241, Int.negSucc 27804, Int.ofNat 18966, Int.negSucc 13505, Int.negSucc 18488, Int.ofNat 8994, Int.negSucc 37077, Int.ofNat 27720,
    Int.negSucc 17702, Int.ofNat 21867, Int.ofNat 18197, Int.negSucc 15317, Int.ofNat 25643, Int.negSucc 39571, Int.ofNat 941, Int.ofNat 3881,
    Int.negSucc 16179, Int.ofNat 46742, Int.negSucc 13391, Int.negSucc 15556, Int.ofNat 12686, Int.negSucc 34316, Int.ofNat 21174, Int.ofNat 39304,
    Int.negSucc 39366, Int.negSucc 17449, Int.ofNat 31052, Int.ofNat 1140, Int.negSucc 15359, Int.ofNat 3214, Int.ofNat 5195, Int.negSucc 2282,
    Int.negSucc 1162, Int.ofNat 914, Int.ofNat 115, Int.negSucc 240, Int.ofNat 23, Int.ofNat 32, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 42755, Int.negSucc 63245, Int.ofNat 82845, Int.negSucc 59910, Int.ofNat 74137, Int.negSucc 52552, Int.ofNat 57593, Int.negSucc 40163,
    Int.ofNat 31578, Int.negSucc 22111, Int.negSucc 3144, Int.ofNat 909, Int.negSucc 40610, Int.ofNat 25898, Int.negSucc 68176, Int.ofNat 46834,
    Int.negSucc 70061, Int.ofNat 54619, Int.negSucc 38591, Int.ofNat 39322, Int.ofNat 11771, Int.negSucc 1397, Int.ofNat 44879, Int.negSucc 46848,
    Int.ofNat 33047, Int.negSucc 50209, Int.negSucc 6449, Int.ofNat 12470, Int.negSucc 28265, Int.ofNat 66282, Int.negSucc 19366, Int.ofNat 6924,
    Int.ofNat 7859, Int.negSucc 67822, Int.ofNat 37547, Int.ofNat 11470, Int.negSucc 9961, Int.ofNat 45477, Int.negSucc 49245, Int.negSucc 37114,
    Int.ofNat 66116, Int.ofNat 6213, Int.negSucc 44414, Int.ofNat 8659, Int.ofNat 19096, Int.negSucc 8231, Int.negSucc 5431, Int.ofNat 4060,
    Int.ofNat 840, Int.negSucc 1359, Int.ofNat 77, Int.ofNat 298, Int.negSucc 82, Int.negSucc 17, Int.negSucc 3, Int.negSucc 7
],
  [
    Int.negSucc 26842, Int.ofNat 35079, Int.negSucc 51598, Int.ofNat 31826, Int.negSucc 44915, Int.ofNat 25106, Int.negSucc 32632, Int.ofNat 14867,
    Int.negSucc 14086, Int.ofNat 1842, Int.ofNat 9474, Int.negSucc 11875, Int.ofNat 33100, Int.negSucc 22848, Int.ofNat 47559, Int.negSucc 27296,
    Int.ofNat 42522, Int.negSucc 22731, Int.ofNat 15073, Int.negSucc 9245, Int.negSucc 20634, Int.ofNat 9493, Int.negSucc 35915, Int.ofNat 23696,
    Int.negSucc 13680, Int.ofNat 16885, Int.ofNat 21729, Int.negSucc 15846, Int.ofNat 24623, Int.negSucc 35257, Int.negSucc 3834, Int.ofNat 6564,
    Int.negSucc 17380, Int.ofNat 44016, Int.negSucc 8511, Int.negSucc 18060, Int.ofNat 13084, Int.negSucc 32021, Int.ofNat 16340, Int.ofNat 40668,
    Int.negSucc 35341, Int.negSucc 20400, Int.ofNat 29563, Int.ofNat 3294, Int.negSucc 15292, Int.ofNat 2261, Int.ofNat 5421, Int.negSucc 2000,
    Int.negSucc 1305, Int.ofNat 863, Int.ofNat 168, Int.negSucc 242, Int.ofNat 10, Int.ofNat 38, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 54307, Int.negSucc 78001, Int.ofNat 104971, Int.negSucc 72990, Int.ofNat 93142, Int.negSucc 62201, Int.ofNat 70905, Int.negSucc 44657,
    Int.ofNat 36369, Int.negSucc 20200, Int.negSucc 9072, Int.ofNat 9255, Int.negSucc 57128, Int.ofNat 38779, Int.negSucc 90874, Int.ofNat 60354,
    Int.negSucc 89761, Int.ofNat 63958, Int.negSucc 44784, Int.ofNat 40745, Int.ofNat 22890, Int.negSucc 8435, Int.ofNat 63279, Int.negSucc 57993,
    Int.ofNat 39929, Int.negSucc 55756, Int.negSucc 18314, Int.ofNat 21447, Int.negSucc 41967, Int.ofNat 81666, Int.negSucc 16472, Int.ofNat 2771,
    Int.ofNat 18714, Int.negSucc 88107, Int.ofNat 39701, Int.ofNat 19986, Int.negSucc 17538, Int.ofNat 61898, Int.negSucc 54419, Int.negSucc 58630,
    Int.ofNat 81241, Int.ofNat 17827, Int.negSucc 57935, Int.ofNat 6021, Int.ofNat 26355, Int.negSucc 8883, Int.negSucc 8087, Int.ofNat 4889,
    Int.ofNat 1507, Int.negSucc 1745, Int.negSucc 19, Int.ofNat 411, Int.negSucc 83, Int.negSucc 36, Int.negSucc 3, Int.negSucc 6
],
  [
    Int.negSucc 15735, Int.ofNat 18467, Int.negSucc 30127, Int.ofNat 16273, Int.negSucc 25869, Int.ofNat 11869, Int.negSucc 18179, Int.ofNat 5486,
    Int.negSucc 6841, Int.negSucc 2016, Int.ofNat 7108, Int.negSucc 8900, Int.ofNat 20380, Int.negSucc 12882, Int.ofNat 27290, Int.negSucc 12267,
    Int.ofNat 22037, Int.negSucc 7263, Int.ofNat 4090, Int.negSucc 138, Int.negSucc 16305, Int.ofNat 6250, Int.negSucc 21135, Int.ofNat 9049,
    Int.negSucc 2547, Int.ofNat 3786, Int.ofNat 19185, Int.negSucc 10635, Int.ofNat 13863, Int.negSucc 16384, Int.negSucc 9714, Int.ofNat 8103,
    Int.negSucc 12488, Int.ofNat 24384, Int.ofNat 1717, Int.negSucc 15553, Int.ofNat 8703, Int.negSucc 16948, Int.ofNat 3673, Int.ofNat 28032,
    Int.negSucc 17004, Int.negSucc 17438, Int.ofNat 16956, Int.ofNat 5286, Int.negSucc 9813, Int.ofNat 58, Int.ofNat 3853, Int.negSucc 878,
    Int.negSucc 1061, Int.ofNat 483, Int.ofNat 190, Int.negSucc 159, Int.negSucc 12, Int.ofNat 34, Int.negSucc 2, Int.negSucc 4
],
  [
    Int.ofNat 47948, Int.negSucc 66434, Int.ofNat 92431, Int.negSucc 61276, Int.ofNat 81254, Int.negSucc 50394, Int.ofNat 60464, Int.negSucc 33245,
    Int.ofNat 28590, Int.negSucc 10343, Int.negSucc 12708, Int.ofNat 15620, Int.negSucc 55415, Int.ofNat 39260, Int.negSucc 83792, Int.ofNat 53281,
    Int.negSucc 79317, Int.ofNat 50512, Int.negSucc 34921, Int.ofNat 26888, Int.ofNat 27909, Int.negSucc 13359, Int.ofNat 61292, Int.negSucc 48847,
    Int.ofNat 32363, Int.negSucc 40972, Int.negSucc 26242, Int.ofNat 24033, Int.negSucc 42182, Int.ofNat 68948, Int.negSucc 5950, Int.negSucc 3620,
    Int.ofNat 24567, Int.negSucc 79115, Int.ofNat 26688, Int.ofNat 23303, Int.negSucc 19908, Int.ofNat 57858, Int.negSucc 39731, Int.negSucc 62584,
    Int.ofNat 68514, Int.ofNat 25498, Int.negSucc 52344, Int.ofNat 287, Int.ofNat 25243, Int.negSucc 6204, Int.negSucc 8304, Int.ofNat 4017,
    Int.ofNat 1772, Int.negSucc 1549, Int.negSucc 139, Int.ofNat 394, Int.negSucc 50, Int.negSucc 48, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.ofNat 3991, Int.negSucc 8927, Int.ofNat 7877, Int.negSucc 8917, Int.ofNat 7462, Int.negSucc 8670, Int.ofNat 6463, Int.negSucc 7724,
    Int.ofNat 4481, Int.negSucc 5444, Int.ofNat 1172, Int.negSucc 1275, Int.negSucc 3406, Int.ofNat 4686, Int.negSucc 8339, Int.ofNat 10911,
    Int.negSucc 11610, Int.ofNat 14087, Int.negSucc 10675, Int.ofNat 10442, Int.negSucc 4216, Int.negSucc 527, Int.ofNat 5492, Int.negSucc 12178,
    Int.ofNat 11885, Int.negSucc 13122, Int.ofNat 7975, Int.ofNat 160, Int.negSucc 5016, Int.ofNat 12776, Int.negSucc 12542, Int.ofNat 6471,
    Int.negSucc 1114, Int.negSucc 9120, Int.ofNat 12943, Int.negSucc 6126, Int.negSucc 302, Int.ofNat 8300, Int.negSucc 12649, Int.ofNat 948,
    Int.ofNat 11751, Int.negSucc 6357, Int.negSucc 5090, Int.ofNat 5304, Int.ofNat 817, Int.negSucc 2532, Int.ofNat 363, Int.ofNat 808,
    Int.negSucc 319, Int.negSucc 166, Int.ofNat 134, Int.ofNat 5, Int.negSucc 34, Int.ofNat 15, Int.negSucc 2, Int.negSucc 5
],
  [
    Int.ofNat 17757, Int.negSucc 21288, Int.ofNat 33891, Int.negSucc 18395, Int.ofNat 28749, Int.negSucc 12547, Int.ofNat 19461, Int.negSucc 3965,
    Int.ofNat 5741, Int.ofNat 6294, Int.negSucc 11215, Int.ofNat 15894, Int.negSucc 27483, Int.ofNat 21447, Int.negSucc 36116, Int.ofNat 19930,
    Int.negSucc 29682, Int.ofNat 10885, Int.negSucc 6733, Int.negSucc 2222, Int.ofNat 20926, Int.negSucc 13121, Int.ofNat 30344, Int.negSucc 15322,
    Int.ofNat 8302, Int.negSucc 4289, Int.negSucc 23376, Int.ofNat 16040, Int.negSucc 22824, Int.ofNat 21757, Int.ofNat 9177, Int.negSucc 9591,
    Int.ofNat 20104, Int.negSucc 31539, Int.negSucc 1068, Int.ofNat 16370, Int.negSucc 13534, Int.ofNat 26006, Int.negSucc 3757, Int.negSucc 37927,
    Int.ofNat 21440, Int.ofNat 22554, Int.negSucc 21250, Int.negSucc 6562, Int.ofNat 12107, Int.negSucc 164, Int.negSucc 4663, Int.ofNat 1116,
    Int.ofNat 1250, Int.negSucc 595, Int.negSucc 212, Int.ofNat 189, Int.ofNat 10, Int.negSucc 38, Int.ofNat 1, Int.ofNat 4
]
]

private def cd_HH_l2a_c7_snd_p2 : List (List Int) := [
  [
    Int.ofNat 22101, Int.negSucc 31908, Int.ofNat 42652, Int.negSucc 29582, Int.ofNat 37630, Int.negSucc 24604, Int.ofNat 28223, Int.negSucc 16591,
    Int.ofNat 13661, Int.negSucc 5584, Int.negSucc 5450, Int.ofNat 7350, Int.negSucc 25613, Int.ofNat 19694, Int.negSucc 39672, Int.ofNat 27604,
    Int.negSucc 38848, Int.ofNat 26825, Int.negSucc 19088, Int.ofNat 14607, Int.ofNat 10817, Int.negSucc 6818, Int.ofNat 29125, Int.negSucc 25622,
    Int.ofNat 18744, Int.negSucc 21804, Int.negSucc 8873, Int.ofNat 10825, Int.negSucc 20893, Int.ofNat 34066, Int.negSucc 6852, Int.ofNat 642,
    Int.ofNat 11165, Int.negSucc 37409, Int.ofNat 15604, Int.ofNat 7617, Int.negSucc 9132, Int.ofNat 28783, Int.negSucc 21014, Int.negSucc 27725,
    Int.ofNat 33453, Int.ofNat 9505, Int.negSucc 24390, Int.ofNat 1635, Int.ofNat 11253, Int.negSucc 3446, Int.negSucc 3503, Int.ofNat 1987,
    Int.ofNat 671, Int.negSucc 722, Int.negSucc 18, Int.ofNat 172, Int.negSucc 32, Int.negSucc 15, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.negSucc 25439, Int.ofNat 39970, Int.negSucc 49558, Int.ofNat 38709, Int.negSucc 45172, Int.ofNat 35698, Int.negSucc 36630, Int.ofNat 30079,
    Int.negSucc 22809, Int.ofNat 20905, Int.negSucc 3753, Int.ofNat 7636, Int.ofNat 17753, Int.negSucc 9038, Int.ofNat 35206, Int.negSucc 26039,
    Int.ofNat 39951, Int.negSucc 36769, Int.ofNat 26820, Int.negSucc 31983, Int.ofNat 1463, Int.negSucc 6502, Int.negSucc 19215, Int.ofNat 27574,
    Int.negSucc 20609, Int.ofNat 36581, Int.negSucc 6170, Int.negSucc 906, Int.ofNat 9681, Int.negSucc 39898, Int.ofNat 18425, Int.negSucc 10148,
    Int.ofNat 4468, Int.ofNat 36602, Int.negSucc 28681, Int.negSucc 1270, Int.ofNat 385, Int.negSucc 21905, Int.ofNat 36086, Int.ofNat 10289,
    Int.negSucc 40334, Int.ofNat 5698, Int.ofNat 23908, Int.negSucc 9490, Int.negSucc 8954, Int.ofNat 6100, Int.ofNat 2017, Int.negSucc 2544,
    Int.negSucc 85, Int.ofNat 754, Int.negSucc 148, Int.negSucc 141, Int.ofNat 65, Int.negSucc 3, Int.ofNat 3, Int.ofNat 7
],
  [
    Int.ofNat 21750, Int.negSucc 27548, Int.ofNat 41794, Int.negSucc 24801, Int.ofNat 36361, Int.negSucc 19221, Int.ofNat 26470, Int.negSucc 10954,
    Int.ofNat 11719, Int.negSucc 864, Int.negSucc 6744, Int.ofNat 9100, Int.negSucc 24888, Int.ofNat 16171, Int.negSucc 35487, Int.ofNat 17919,
    Int.negSucc 30817, Int.ofNat 13680, Int.negSucc 9371, Int.ofNat 4915, Int.ofNat 16958, Int.negSucc 5661, Int.ofNat 25861, Int.negSucc 13354,
    Int.ofNat 6120, Int.negSucc 9168, Int.negSucc 19920, Int.ofNat 11067, Int.negSucc 16565, Int.ofNat 22876, Int.ofNat 8330, Int.negSucc 6846,
    Int.ofNat 13109, Int.negSucc 31371, Int.ofNat 1433, Int.ofNat 16526, Int.negSucc 9188, Int.ofNat 22227, Int.negSucc 8830, Int.negSucc 32826,
    Int.ofNat 23890, Int.ofNat 18959, Int.negSucc 21749, Int.negSucc 4894, Int.ofNat 12002, Int.negSucc 719, Int.negSucc 4544, Int.ofNat 1253,
    Int.ofNat 1202, Int.negSucc 621, Int.negSucc 199, Int.ofNat 193, Int.ofNat 8, Int.negSucc 38, Int.ofNat 2, Int.ofNat 4
],
  [
    Int.negSucc 48398, Int.ofNat 68687, Int.negSucc 93590, Int.ofNat 64266, Int.negSucc 83208, Int.ofNat 54845, Int.negSucc 63780, Int.ofNat 39759,
    Int.negSucc 33775, Int.ofNat 19109, Int.ofNat 5462, Int.negSucc 5291, Int.ofNat 46669, Int.negSucc 29384, Int.ofNat 75341, Int.negSucc 47100,
    Int.ofNat 74255, Int.negSucc 51166, Int.ofNat 36530, Int.negSucc 34784, Int.negSucc 18937, Int.ofNat 2731, Int.negSucc 49968, Int.ofNat 43301,
    Int.negSucc 28470, Int.ofNat 44984, Int.ofNat 17400, Int.negSucc 15134, Int.ofNat 30726, Int.negSucc 65030, Int.ofNat 8798, Int.negSucc 1547,
    Int.negSucc 12964, Int.ofNat 71759, Int.negSucc 29259, Int.negSucc 19551, Int.ofNat 12317, Int.negSucc 48428, Int.ofNat 44007, Int.ofNat 49153,
    Int.negSucc 66116, Int.negSucc 17013, Int.ofNat 48059, Int.negSucc 3312, Int.negSucc 22435, Int.ofNat 6669, Int.ofNat 7155, Int.negSucc 3887,
    Int.negSucc 1452, Int.ofNat 1438, Int.ofNat 81, Int.negSucc 355, Int.ofNat 55, Int.ofNat 40, Int.ofNat 0, Int.ofNat 2
],
  [
    Int.negSucc 4392, Int.ofNat 11451, Int.negSucc 8666, Int.ofNat 11497, Int.negSucc 8155, Int.ofNat 11184, Int.negSucc 6800, Int.ofNat 9689,
    Int.negSucc 3937, Int.ofNat 5895, Int.ofNat 1034, Int.negSucc 1110, Int.ofNat 8048, Int.negSucc 10956, Int.ofNat 15554, Int.negSucc 20602,
    Int.ofNat 20054, Int.negSucc 24008, Int.ofNat 17088, Int.negSucc 15039, Int.ofNat 4499, Int.ofNat 5554, Int.negSucc 13039, Int.ofNat 24279,
    Int.negSucc 22757, Int.ofNat 21761, Int.negSucc 12211, Int.negSucc 4064, Int.ofNat 13002, Int.negSucc 24081, Int.ofNat 22860, Int.negSucc 9609,
    Int.negSucc 2001, Int.ofNat 17963, Int.negSucc 23326, Int.ofNat 10350, Int.ofNat 3593, Int.negSucc 17116, Int.ofNat 20940, Int.ofNat 848,
    Int.negSucc 21148, Int.ofNat 10174, Int.ofNat 9662, Int.negSucc 9278, Int.negSucc 1760, Int.ofNat 4606, Int.negSucc 579, Int.negSucc 1510,
    Int.ofNat 575, Int.ofNat 319, Int.negSucc 249, Int.negSucc 12, Int.ofNat 65, Int.negSucc 28, Int.ofNat 5, Int.ofNat 10
],
  [
    Int.negSucc 18252, Int.ofNat 20317, Int.negSucc 34888, Int.ofNat 17445, Int.negSucc 29811, Int.ofNat 11800, Int.negSucc 20789, Int.ofNat 3923,
    Int.negSucc 7760, Int.negSucc 4740, Int.ofNat 7862, Int.negSucc 11648, Int.ofNat 22169, Int.negSucc 13878, Int.ofNat 28797, Int.negSucc 10025,
    Int.ofNat 21708, Int.negSucc 2154, Int.ofNat 1269, Int.ofNat 4629, Int.negSucc 19989, Int.ofNat 6269, Int.negSucc 21758, Int.ofNat 3269,
    Int.ofNat 2642, Int.negSucc 2573, Int.ofNat 26259, Int.negSucc 10921, Int.ofNat 13406, Int.negSucc 11251, Int.negSucc 18592, Int.ofNat 11768,
    Int.negSucc 15102, Int.ofNat 22915, Int.ofNat 10138, Int.negSucc 20304, Int.ofNat 9166, Int.negSucc 16414, Int.negSucc 2710, Int.ofNat 34496,
    Int.negSucc 13081, Int.negSucc 24957, Int.ofNat 16905, Int.ofNat 9781, Int.negSucc 11089, Int.negSucc 1630, Int.ofNat 4794, Int.negSucc 485,
    Int.negSucc 1467, Int.ofNat 453, Int.ofNat 316, Int.negSucc 182, Int.negSucc 39, Int.ofNat 51, Int.negSucc 4, Int.negSucc 9
],
  [
    Int.negSucc 33464, Int.ofNat 49990, Int.negSucc 64579, Int.ofNat 46512, Int.negSucc 56917, Int.ofNat 38909, Int.negSucc 42412, Int.ofNat 26280,
    Int.negSucc 19670, Int.ofNat 8271, Int.ofNat 10616, Int.negSucc 13794, Int.ofNat 43149, Int.negSucc 35814, Int.ofNat 66552, Int.negSucc 50582,
    Int.ofNat 66234, Int.negSucc 49228, Int.ofNat 34363, Int.negSucc 25632, Int.negSucc 16494, Int.ofNat 15433, Int.negSucc 51216, Int.ofNat 49791,
    Int.negSucc 38246, Int.ofNat 40345, Int.ofNat 9957, Int.negSucc 20323, Int.ofNat 39281, Int.negSucc 61634, Int.ofNat 19527, Int.negSucc 3516,
    Int.negSucc 20261, Int.ofNat 64598, Int.negSucc 32733, Int.negSucc 7795, Int.ofNat 17144, Int.negSucc 51742, Int.ofNat 38828, Int.ofNat 43984,
    Int.negSucc 58880, Int.negSucc 11254, Int.ofNat 40995, Int.negSucc 5908, Int.negSucc 17897, Int.ofNat 7035, Int.ofNat 5122, Int.negSucc 3629,
    Int.negSucc 791, Int.ofNat 1230, Int.negSucc 74, Int.negSucc 267, Int.ofNat 77, Int.ofNat 11, Int.ofNat 4, Int.ofNat 8
],
  [
    Int.ofNat 44127, Int.negSucc 69052, Int.ofNat 85728, Int.negSucc 66189, Int.ofNat 77375, Int.negSucc 59548, Int.ofNat 61203, Int.negSucc 47596,
    Int.ofNat 35202, Int.negSucc 28852, Int.negSucc 405, Int.negSucc 3036, Int.negSucc 40167, Int.ofNat 27316, Int.negSucc 71498, Int.ofNat 55079,
    Int.negSucc 77622, Int.ofNat 67718, Int.negSucc 48468, Int.ofNat 50682, Int.ofNat 4523, Int.negSucc 7, Int.ofNat 46199, Int.negSucc 57587,
    Int.ofNat 44133, Int.negSucc 63557, Int.ofNat 5276, Int.ofNat 10507, Int.negSucc 30118, Int.ofNat 76899, Int.negSucc 34002, Int.ofNat 14927,
    Int.ofNat 3620, Int.negSucc 73083, Int.ofNat 51657, Int.ofNat 2961, Int.negSucc 8398, Int.ofNat 50160, Int.negSucc 62234, Int.negSucc 30294,
    Int.ofNat 75622, Int.negSucc 4050, Int.negSucc 46807, Int.ofNat 15391, Int.ofNat 18221, Int.negSucc 10964, Int.negSucc 4362, Int.ofNat 4779,
    Int.ofNat 312, Int.negSucc 1456, Int.ofNat 254, Int.ofNat 278, Int.negSucc 121, Int.ofNat 4, Int.negSucc 7, Int.negSucc 14
]
]

private def cd_HH_l2a_c7_snd_p3 : List (List Int) := [
  [
    Int.negSucc 23198, Int.ofNat 30475, Int.negSucc 44656, Int.ofNat 27794, Int.negSucc 39088, Int.ofNat 22273, Int.negSucc 28865, Int.ofNat 13905,
    Int.negSucc 13451, Int.ofNat 3324, Int.ofNat 6111, Int.negSucc 7773, Int.ofNat 25744, Int.negSucc 16718, Int.ofNat 37898, Int.negSucc 20734,
    Int.ofNat 34217, Int.negSucc 18118, Int.ofNat 12495, Int.negSucc 8847, Int.negSucc 15621, Int.ofNat 5063, Int.negSucc 27145, Int.ofNat 17051,
    Int.negSucc 9286, Int.ofNat 13823, Int.ofNat 17340, Int.negSucc 10886, Int.ofNat 17418, Int.negSucc 27301, Int.negSucc 4401, Int.ofNat 4870,
    Int.negSucc 11989, Int.ofNat 34518, Int.negSucc 5939, Int.negSucc 15113, Int.ofNat 8982, Int.negSucc 24173, Int.ofNat 13426, Int.ofNat 31869,
    Int.negSucc 28062, Int.negSucc 16468, Int.ofNat 23573, Int.ofNat 2947, Int.negSucc 12323, Int.ofNat 1638, Int.ofNat 4436, Int.negSucc 1550,
    Int.negSucc 1096, Int.ofNat 685, Int.ofNat 154, Int.negSucc 197, Int.ofNat 4, Int.ofNat 34, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.ofNat 49770, Int.negSucc 69208, Int.ofNat 96104, Int.negSucc 64225, Int.ofNat 85025, Int.negSucc 53742, Int.ofNat 64431, Int.negSucc 37284,
    Int.ofNat 32881, Int.negSucc 15365, Int.negSucc 7988, Int.ofNat 9541, Int.negSucc 50333, Int.ofNat 32681, Int.negSucc 78867, Int.ofNat 47785,
    Int.negSucc 75791, Int.ofNat 48532, Int.negSucc 34637, Int.ofNat 30282, Int.ofNat 23618, Int.negSucc 5731, Int.ofNat 53757, Int.negSucc 42148,
    Int.ofNat 26907, Int.negSucc 40850, Int.negSucc 23742, Int.ofNat 17971, Int.negSucc 33843, Int.ofNat 63971, Int.negSucc 3427, Int.negSucc 1917,
    Int.ofNat 17617, Int.negSucc 73597, Int.ofNat 24432, Int.ofNat 23367, Int.negSucc 14810, Int.ofNat 50964, Int.negSucc 39808, Int.negSucc 56485,
    Int.ofNat 65237, Int.ofNat 23323, Int.negSucc 49580, Int.ofNat 206, Int.ofNat 24040, Int.negSucc 5731, Int.negSucc 8012, Int.ofNat 3754,
    Int.ofNat 1760, Int.negSucc 1466, Int.negSucc 162, Int.ofNat 381, Int.negSucc 40, Int.negSucc 51, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 25191, Int.negSucc 39078, Int.ofNat 48553, Int.negSucc 36273, Int.ofNat 42557, Int.negSucc 30037, Int.ofNat 31110, Int.negSucc 19437,
    Int.ofNat 12970, Int.negSucc 3941, Int.negSucc 11490, Int.ofNat 15471, Int.negSucc 38161, Int.ofNat 35068, Int.negSucc 57779, Int.ofNat 47810,
    Int.negSucc 57919, Int.ofNat 44856, Int.negSucc 30988, Int.ofNat 20621, Int.ofNat 13936, Int.negSucc 18660, Int.ofNat 47343, Int.negSucc 48391,
    Int.ofNat 38963, Int.negSucc 35826, Int.negSucc 5913, Int.ofNat 20430, Int.negSucc 39090, Int.ofNat 55667, Int.negSucc 22409, Int.ofNat 4234,
    Int.ofNat 20968, Int.negSucc 56762, Int.ofNat 31879, Int.ofNat 2561, Int.negSucc 17384, Int.ofNat 48672, Int.negSucc 34240, Int.negSucc 37992,
    Int.ofNat 51690, Int.ofNat 7696, Int.negSucc 35060, Int.ofNat 6679, Int.ofNat 14689, Int.negSucc 6705, Int.negSucc 3898, Int.ofNat 3264,
    Int.ofNat 459, Int.negSucc 1055, Int.ofNat 133, Int.ofNat 211, Int.negSucc 80, Int.ofNat 0, Int.negSucc 6, Int.negSucc 10
],
  [
    Int.negSucc 36840, Int.ofNat 61106, Int.negSucc 71712, Int.ofNat 59144, Int.negSucc 65095, Int.ofNat 54214, Int.negSucc 51969, Int.ofNat 44497,
    Int.negSucc 30287, Int.ofNat 27928, Int.ofNat 272, Int.ofNat 3408, Int.ofNat 35583, Int.negSucc 27144, Int.ofNat 65015, Int.negSucc 56261,
    Int.ofNat 73320, Int.negSucc 69771, Int.ofNat 49588, Int.negSucc 51312, Int.ofNat 758, Int.ofNat 2603, Int.negSucc 43551, Int.ofNat 61795,
    Int.negSucc 49976, Int.ofNat 65851, Int.negSucc 14279, Int.negSucc 10180, Int.ofNat 31056, Int.negSucc 76998, Int.ofNat 43711, Int.negSucc 19026,
    Int.negSucc 2431, Int.ofNat 68896, Int.negSucc 57948, Int.ofNat 5456, Int.ofNat 8209, Int.negSucc 49541, Int.ofNat 64357, Int.ofNat 21547,
    Int.negSucc 73920, Int.ofNat 12340, Int.ofNat 42759, Int.negSucc 19469, Int.negSucc 14956, Int.ofNat 12065, Int.ofNat 2746, Int.negSucc 4829,
    Int.ofNat 248, Int.ofNat 1353, Int.negSucc 396, Int.negSucc 219, Int.ofNat 145, Int.negSucc 27, Int.ofNat 9, Int.ofNat 19
],
  [
    Int.ofNat 35709, Int.negSucc 50760, Int.ofNat 68854, Int.negSucc 46957, Int.ofNat 60554, Int.negSucc 38832, Int.ofNat 45020, Int.negSucc 25783,
    Int.ofNat 21016, Int.negSucc 7925, Int.negSucc 10389, Int.ofNat 12938, Int.negSucc 43304, Int.ofNat 32646, Int.negSucc 65799, Int.ofNat 44933,
    Int.negSucc 63386, Int.ofNat 42972, Int.negSucc 29708, Int.ofNat 22498, Int.ofNat 20023, Int.negSucc 12570, Int.ofNat 49265, Int.negSucc 42649,
    Int.ofNat 30156, Int.negSucc 35016, Int.negSucc 16672, Int.ofNat 19602, Int.negSucc 35511, Int.ofNat 56847, Int.negSucc 10254, Int.negSucc 609,
    Int.ofNat 19790, Int.negSucc 62929, Int.ofNat 25343, Int.ofNat 14387, Int.negSucc 16334, Int.ofNat 47687, Int.negSucc 33856, Int.negSucc 47102,
    Int.ofNat 55524, Int.ofNat 16675, Int.negSucc 40943, Int.ofNat 2373, Int.ofNat 19039, Int.negSucc 5682, Int.negSucc 5972, Int.ofNat 3328,
    Int.ofNat 1159, Int.negSucc 1219, Int.negSucc 38, Int.ofNat 292, Int.negSucc 54, Int.negSucc 27, Int.negSucc 2, Int.negSucc 3
],
  [
    Int.negSucc 66387, Int.ofNat 95631, Int.negSucc 128332, Int.ofNat 89405, Int.negSucc 113924, Int.ofNat 76038, Int.negSucc 86870, Int.ofNat 54391,
    Int.negSucc 44904, Int.ofNat 24366, Int.ofNat 10276, Int.negSucc 11570, Int.ofNat 68646, Int.negSucc 47298, Int.ofNat 109765, Int.negSucc 73084,
    Int.ofNat 108803, Int.negSucc 77054, Int.ofNat 54798, Int.negSucc 49025, Int.negSucc 26848, Int.ofNat 9658, Int.negSucc 75845, Int.ofNat 68694,
    Int.negSucc 47985, Int.ofNat 66464, Int.ofNat 22081, Int.negSucc 24871, Int.ofNat 50186, Int.negSucc 96936, Int.ofNat 18931, Int.negSucc 3804,
    Int.negSucc 22509, Int.ofNat 105067, Int.negSucc 46388, Int.negSucc 23532, Int.ofNat 20538, Int.negSucc 74746, Int.ofNat 64709, Int.ofNat 71326,
    Int.negSucc 96822, Int.negSucc 22468, Int.ofNat 69300, Int.negSucc 6514, Int.negSucc 31680, Int.ofNat 10346, Int.ofNat 9798, Int.negSucc 5771,
    Int.negSucc 1861, Int.ofNat 2076, Int.ofNat 43, Int.negSucc 494, Int.ofNat 94, Int.ofNat 46, Int.ofNat 3, Int.ofNat 6
],
  [
    Int.negSucc 21628, Int.ofNat 31337, Int.negSucc 41429, Int.ofNat 28174, Int.negSucc 35518, Int.ofNat 21403, Int.negSucc 24462, Int.ofNat 10500,
    Int.negSucc 7361, Int.negSucc 4383, Int.ofNat 15059, Int.negSucc 21416, Int.ofNat 38561, Int.negSucc 36278, Int.ofNat 54290, Int.negSucc 42473,
    Int.ofNat 50986, Int.negSucc 33753, Int.ofNat 22759, Int.negSucc 8888, Int.negSucc 19861, Int.ofNat 22933, Int.negSucc 47348, Int.ofNat 40843,
    Int.negSucc 32078, Int.ofNat 23390, Int.ofNat 14861, Int.negSucc 23382, Int.ofNat 40066, Int.negSucc 46074, Int.ofNat 11850, Int.ofNat 2172,
    Int.negSucc 26834, Int.ofNat 51293, Int.negSucc 20162, Int.negSucc 7361, Int.ofNat 19993, Int.negSucc 46410, Int.ofNat 21906, Int.ofNat 44086,
    Int.negSucc 42314, Int.negSucc 16175, Int.ofNat 31931, Int.negSucc 1081, Int.negSucc 14762, Int.ofNat 4345, Int.ofNat 4512, Int.negSucc 2587,
    Int.negSucc 813, Int.ofNat 935, Int.negSucc 5, Int.negSucc 214, Int.ofNat 50, Int.ofNat 13, Int.ofNat 3, Int.ofNat 5
],
  [
    Int.ofNat 57039, Int.negSucc 90599, Int.ofNat 110717, Int.negSucc 86627, Int.ofNat 99581, Int.negSucc 77350, Int.ofNat 77946, Int.negSucc 60523,
    Int.ofNat 43011, Int.negSucc 33992, Int.negSucc 5059, Int.ofNat 2539, Int.negSucc 58992, Int.ofNat 44978, Int.negSucc 101619, Int.ofNat 82258,
    Int.negSucc 109549, Int.ofNat 95861, Int.negSucc 67939, Int.ofNat 66176, Int.ofNat 8503, Int.negSucc 8641, Int.ofNat 70383, Int.negSucc 86787,
    Int.ofNat 68325, Int.negSucc 87681, Int.ofNat 7527, Int.ofNat 20070, Int.negSucc 50337, Int.ofNat 109913, Int.negSucc 51918, Int.ofNat 20403,
    Int.ofNat 11998, Int.negSucc 104126, Int.ofNat 74358, Int.ofNat 803, Int.negSucc 16479, Int.ofNat 76247, Int.negSucc 85480, Int.negSucc 45820,
    Int.ofNat 106056, Int.negSucc 5196, Int.negSucc 65564, Int.ofNat 22006, Int.ofNat 25198, Int.negSucc 15661, Int.negSucc 5818, Int.ofNat 6774,
    Int.ofNat 292, Int.negSucc 2036, Int.ofNat 405, Int.ofNat 375, Int.negSucc 181, Int.ofNat 15, Int.negSucc 11, Int.negSucc 22
]
]

private def cd_HH_l2a_c7_snd_p4 : List (List Int) := [
  [
    Int.negSucc 30514, Int.ofNat 45022, Int.negSucc 59021, Int.ofNat 42340, Int.negSucc 52470, Int.ofNat 36456, Int.negSucc 40050, Int.ofNat 26624,
    Int.negSucc 20563, Int.ofNat 12461, Int.ofNat 5383, Int.negSucc 5247, Int.ofNat 33250, Int.negSucc 23759, Int.ofNat 53419, Int.negSucc 37962,
    Int.ofNat 53820, Int.negSucc 40846, Int.ofNat 28462, Int.negSucc 25960, Int.negSucc 11592, Int.ofNat 6117, Int.negSucc 37894, Int.ofNat 37952,
    Int.negSucc 27449, Int.ofNat 35979, Int.ofNat 7013, Int.negSucc 12969, Int.ofNat 26239, Int.negSucc 50901, Int.ofNat 14841, Int.negSucc 3755,
    Int.negSucc 10747, Int.ofNat 52831, Int.negSucc 27775, Int.negSucc 8511, Int.ofNat 10623, Int.negSucc 38002, Int.ofNat 35081, Int.ofNat 32096,
    Int.negSucc 49847, Int.negSucc 7010, Int.ofNat 34157, Int.negSucc 5747, Int.negSucc 14853, Int.ofNat 6072, Int.ofNat 4264, Int.negSucc 3071,
    Int.negSucc 671, Int.ofNat 1038, Int.negSucc 55, Int.negSucc 228, Int.ofNat 62, Int.ofNat 12, Int.ofNat 3, Int.ofNat 6
],
  [
    Int.ofNat 48339, Int.negSucc 67381, Int.ofNat 93270, Int.negSucc 62329, Int.ofNat 82282, Int.negSucc 51686, Int.ofNat 61851, Int.negSucc 34942,
    Int.ofNat 30533, Int.negSucc 12605, Int.negSucc 10064, Int.ofNat 12746, Int.negSucc 52148, Int.ofNat 36035, Int.negSucc 80437, Int.ofNat 50463,
    Int.negSucc 76977, Int.ofNat 49296, Int.negSucc 34937, Int.ofNat 28304, Int.ofNat 24962, Int.negSucc 9573, Int.ofNat 56850, Int.negSucc 45038,
    Int.ofNat 29843, Int.negSucc 40434, Int.negSucc 24228, Int.ofNat 20509, Int.negSucc 37763, Int.ofNat 65397, Int.negSucc 4970, Int.negSucc 2299,
    Int.ofNat 20954, Int.negSucc 75089, Int.ofNat 25208, Int.ofNat 22336, Int.negSucc 17048, Int.ofNat 54128, Int.negSucc 39225, Int.negSucc 58861,
    Int.ofNat 65825, Int.ofNat 24109, Int.negSucc 50109, Int.ofNat 208, Int.ofNat 24210, Int.negSucc 5851, Int.negSucc 8010, Int.ofNat 3811,
    Int.ofNat 1733, Int.negSucc 1479, Int.negSucc 147, Int.ofNat 380, Int.negSucc 44, Int.negSucc 48, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 31192, Int.negSucc 42136, Int.ofNat 59665, Int.negSucc 37379, Int.ofNat 50945, Int.negSucc 27430, Int.ofNat 34860, Int.negSucc 11982,
    Int.ofNat 10422, Int.ofNat 8113, Int.negSucc 20910, Int.ofNat 29649, Int.negSucc 52720, Int.ofNat 46517, Int.negSucc 72460, Int.ofNat 50946,
    Int.negSucc 65139, Int.ofNat 37130, Int.negSucc 24597, Int.ofNat 6336, Int.ofNat 31808, Int.negSucc 29099, Int.ofNat 62389, Int.negSucc 46400,
    Int.ofNat 33844, Int.negSucc 23542, Int.negSucc 29084, Int.ofNat 31537, Int.negSucc 50812, Int.ofNat 55451, Int.negSucc 4127, Int.negSucc 8492,
    Int.ofNat 37312, Int.negSucc 66734, Int.ofNat 17030, Int.ofNat 17735, Int.negSucc 26832, Int.ofNat 58570, Int.negSucc 21881, Int.negSucc 64698,
    Int.ofNat 51933, Int.ofNat 29637, Int.negSucc 42654, Int.negSucc 3523, Int.ofNat 21281, Int.negSucc 3944, Int.negSucc 7163, Int.ofNat 3043,
    Int.ofNat 1572, Int.negSucc 1231, Int.negSucc 141, Int.ofNat 318, Int.negSucc 36, Int.negSucc 38, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 106481, Int.ofNat 159466, Int.negSucc 206038, Int.ofNat 150075, Int.negSucc 183418, Int.ofNat 129391, Int.negSucc 140447, Int.ofNat 94644,
    Int.negSucc 72838, Int.ofNat 44279, Int.ofNat 17551, Int.negSucc 19114, Int.ofNat 115285, Int.negSucc 85771, Int.ofNat 187169, Int.negSucc 137081,
    Int.ofNat 190909, Int.negSucc 147355, Int.ofNat 104316, Int.negSucc 93304, Int.negSucc 36235, Int.ofNat 22145, Int.negSucc 132604, Int.ofNat 135697,
    Int.negSucc 101501, Int.ofNat 128693, Int.ofNat 19078, Int.negSucc 43824, Int.ofNat 93266, Int.negSucc 178807, Int.ofNat 57405, Int.negSucc 17198,
    Int.negSucc 37239, Int.ofNat 183651, Int.negSucc 100314, Int.negSucc 23756, Int.ofNat 36370, Int.negSucc 135551, Int.ofNat 125074, Int.ofNat 110215,
    Int.negSucc 174782, Int.negSucc 21618, Int.ofNat 118322, Int.negSucc 21663, Int.negSucc 50773, Int.ofNat 21665, Int.ofNat 14292, Int.negSucc 10755,
    Int.negSucc 2128, Int.ofNat 3588, Int.negSucc 249, Int.negSucc 774, Int.ofNat 228, Int.ofNat 34, Int.ofNat 12, Int.ofNat 23
],
  [
    Int.ofNat 633, Int.negSucc 9025, Int.ofNat 2210, Int.negSucc 11923, Int.ofNat 5010, Int.negSucc 17373, Int.ofNat 9487, Int.negSucc 24321,
    Int.ofNat 14998, Int.negSucc 30453, Int.ofNat 20035, Int.negSucc 31955, Int.ofNat 21998, Int.negSucc 24467, Int.ofNat 17629, Int.negSucc 6112,
    Int.ofNat 4765, Int.ofNat 18069, Int.negSucc 14349, Int.ofNat 34273, Int.negSucc 29748, Int.ofNat 27271, Int.negSucc 25781, Int.negSucc 2383,
    Int.ofNat 4329, Int.negSucc 28570, Int.ofNat 36822, Int.negSucc 22431, Int.ofNat 25557, Int.ofNat 7095, Int.negSucc 27621, Int.ofNat 21813,
    Int.negSucc 34378, Int.ofNat 9107, Int.ofNat 27642, Int.negSucc 18602, Int.ofNat 19578, Int.negSucc 18232, Int.negSucc 29145, Int.ofNat 43858,
    Int.ofNat 8570, Int.negSucc 36513, Int.ofNat 6440, Int.ofNat 17817, Int.negSucc 7915, Int.negSucc 5461, Int.ofNat 4333, Int.ofNat 870,
    Int.negSucc 1569, Int.ofNat 90, Int.ofNat 412, Int.negSucc 118, Int.negSucc 73, Int.ofNat 52, Int.negSucc 5, Int.negSucc 12
],
  [
    Int.ofNat 85356, Int.negSucc 129778, Int.ofNat 165236, Int.negSucc 122442, Int.ofNat 147296, Int.negSucc 106119, Int.ofNat 113063, Int.negSucc 78310,
    Int.ofNat 58908, Int.negSucc 37346, Int.negSucc 13952, Int.ofNat 15121, Int.negSucc 93394, Int.ofNat 71317, Int.negSucc 152782, Int.ofNat 115483,
    Int.negSucc 157581, Int.ofNat 125090, Int.negSucc 88633, Int.ofNat 79379, Int.ofNat 26417, Int.negSucc 19214, Int.ofNat 108855, Int.negSucc 115836,
    Int.ofNat 88448, Int.negSucc 109660, Int.negSucc 9950, Int.ofNat 35710, Int.negSucc 77943, Int.ofNat 149664, Int.negSucc 54064, Int.ofNat 17414,
    Int.ofNat 29658, Int.negSucc 150981, Int.ofNat 87931, Int.ofNat 14505, Int.negSucc 29718, Int.ofNat 112821, Int.negSucc 106505, Int.negSucc 86469,
    Int.ofNat 145412, Int.ofNat 12757, Int.negSucc 96545, Int.ofNat 20714, Int.ofNat 40470, Int.negSucc 18819, Int.negSucc 10963, Int.ofNat 9029,
    Int.ofNat 1437, Int.negSucc 2938, Int.ofNat 294, Int.ofNat 612, Int.negSucc 205, Int.negSucc 15, Int.negSucc 11, Int.negSucc 22
],
  [
    Int.negSucc 17117, Int.ofNat 33491, Int.negSucc 33934, Int.ofNat 34450, Int.negSucc 32690, Int.ofNat 35681, Int.negSucc 29529, Int.ofNat 35664,
    Int.negSucc 23096, Int.ofNat 31960, Int.negSucc 12275, Int.ofNat 21623, Int.ofNat 2682, Int.ofNat 2772, Int.ofNat 18946, Int.negSucc 22298,
    Int.ofNat 30842, Int.negSucc 43769, Int.ofNat 31892, Int.negSucc 45277, Int.ofNat 18970, Int.negSucc 15651, Int.negSucc 4120, Int.ofNat 30539,
    Int.negSucc 26131, Int.ofNat 48636, Int.negSucc 29919, Int.ofNat 9120, Int.negSucc 1434, Int.negSucc 40464, Int.ofNat 38027, Int.negSucc 22512,
    Int.ofNat 20370, Int.ofNat 26380, Int.negSucc 44638, Int.ofNat 14324, Int.negSucc 8315, Int.negSucc 11584, Int.ofNat 48321, Int.negSucc 17773,
    Int.negSucc 39829, Int.ofNat 28971, Int.ofNat 15805, Int.negSucc 20430, Int.negSucc 1915, Int.ofNat 9113, Int.negSucc 1491, Int.negSucc 2809,
    Int.ofNat 1121, Int.ofNat 574, Int.negSucc 449, Int.negSucc 26, Int.ofNat 114, Int.negSucc 46, Int.ofNat 7, Int.ofNat 17
],
  [
    Int.negSucc 41423, Int.ofNat 63075, Int.negSucc 80174, Int.ofNat 59439, Int.negSucc 71423, Int.ofNat 51361, Int.negSucc 54733, Int.ofNat 37633,
    Int.negSucc 28343, Int.ofNat 17469, Int.ofNat 7150, Int.negSucc 8252, Int.ofNat 45846, Int.negSucc 35626, Int.ofNat 74768, Int.negSucc 56849,
    Int.ofNat 77063, Int.negSucc 60939, Int.ofNat 43317, Int.negSucc 38046, Int.negSucc 13069, Int.ofNat 10150, Int.negSucc 53605, Int.ofNat 56678,
    Int.negSucc 43607, Int.ofNat 52979, Int.ofNat 5073, Int.negSucc 17767, Int.ofNat 38753, Int.negSucc 72733, Int.ofNat 26320, Int.negSucc 8420,
    Int.negSucc 15253, Int.ofNat 73529, Int.negSucc 42502, Int.negSucc 6768, Int.ofNat 14865, Int.negSucc 55655, Int.ofNat 51373, Int.ofNat 42876,
    Int.negSucc 70572, Int.negSucc 6729, Int.ofNat 46973, Int.negSucc 9841, Int.negSucc 19729, Int.ofNat 9077, Int.ofNat 5359, Int.negSucc 4373,
    Int.negSucc 709, Int.ofNat 1426, Int.negSucc 140, Int.negSucc 297, Int.ofNat 99, Int.ofNat 7, Int.ofNat 5, Int.ofNat 11
]
]

private def cd_HH_l2a_c7_snd_p5 : List (List Int) := [
  [
    Int.ofNat 13647, Int.negSucc 25481, Int.ofNat 26880, Int.negSucc 25714, Int.ofNat 25359, Int.negSucc 25676, Int.ofNat 21969, Int.negSucc 24304,
    Int.ofNat 15716, Int.negSucc 20026, Int.ofNat 5955, Int.negSucc 11151, Int.negSucc 6641, Int.ofNat 2986, Int.negSucc 19150, Int.ofNat 20036,
    Int.negSucc 26479, Int.ofNat 32778, Int.negSucc 23637, Int.ofNat 30426, Int.negSucc 9832, Int.ofNat 6997, Int.ofNat 8794, Int.negSucc 25235,
    Int.ofNat 21305, Int.negSucc 34558, Int.ofNat 17685, Int.negSucc 2832, Int.negSucc 4378, Int.ofNat 32181, Int.negSucc 26453, Int.ofNat 14402,
    Int.negSucc 9662, Int.negSucc 23624, Int.ofNat 31688, Int.negSucc 8589, Int.ofNat 2750, Int.ofNat 13570, Int.negSucc 34151, Int.ofNat 5979,
    Int.ofNat 31215, Int.negSucc 16864, Int.negSucc 14258, Int.ofNat 13473, Int.ofNat 3061, Int.negSucc 6492, Int.ofNat 426, Int.ofNat 2155,
    Int.negSucc 636, Int.negSucc 489, Int.ofNat 296, Int.ofNat 42, Int.negSucc 81, Int.ofNat 28, Int.negSucc 5, Int.negSucc 12
],
  [
    Int.ofNat 13489, Int.negSucc 20230, Int.ofNat 26081, Int.negSucc 18941, Int.ofNat 23153, Int.negSucc 16124, Int.ofNat 17609, Int.negSucc 11442,
    Int.ofNat 8914, Int.negSucc 4749, Int.negSucc 2678, Int.ofNat 3519, Int.negSucc 15181, Int.ofNat 11964, Int.negSucc 24332, Int.ofNat 18081,
    Int.negSucc 24688, Int.ofNat 18641, Int.negSucc 13360, Int.ofNat 11053, Int.ofNat 4998, Int.negSucc 3723, Int.ofNat 17610, Int.negSucc 17432,
    Int.ofNat 13364, Int.negSucc 15735, Int.negSucc 2937, Int.ofNat 6043, Int.negSucc 12779, Int.ofNat 22492, Int.negSucc 7020, Int.ofNat 1986,
    Int.ofNat 5749, Int.negSucc 23404, Int.ofNat 12175, Int.ofNat 2880, Int.negSucc 5109, Int.ofNat 18065, Int.negSucc 15198, Int.negSucc 15129,
    Int.ofNat 21911, Int.ofNat 3577, Int.negSucc 15055, Int.ofNat 2347, Int.ofNat 6547, Int.negSucc 2614, Int.negSucc 1877, Int.ofNat 1333,
    Int.ofNat 295, Int.negSucc 451, Int.ofNat 24, Int.ofNat 99, Int.negSucc 27, Int.negSucc 5, Int.negSucc 1, Int.negSucc 2
],
  [
    Int.negSucc 5848, Int.ofNat 11082, Int.negSucc 11524, Int.ofNat 11194, Int.negSucc 10886, Int.ofNat 11191, Int.negSucc 9447, Int.ofNat 10596,
    Int.negSucc 6765, Int.ofNat 8701, Int.negSucc 2543, Int.ofNat 4751, Int.ofNat 2950, Int.negSucc 1537, Int.ofNat 8459, Int.negSucc 9080,
    Int.ofNat 11745, Int.negSucc 14625, Int.ofNat 10552, Int.negSucc 13389, Int.ofNat 4415, Int.negSucc 2840, Int.negSucc 4013, Int.ofNat 11410,
    Int.negSucc 9739, Int.ofNat 15326, Int.negSucc 8002, Int.ofNat 1145, Int.ofNat 2179, Int.negSucc 14310, Int.ofNat 11995, Int.negSucc 6466,
    Int.ofNat 4115, Int.ofNat 10441, Int.negSucc 14182, Int.ofNat 4063, Int.negSucc 1111, Int.negSucc 6196, Int.ofNat 15127, Int.negSucc 2671,
    Int.negSucc 13808, Int.ofNat 7573, Int.ofNat 6253, Int.negSucc 6036, Int.negSucc 1297, Int.ofNat 2897, Int.negSucc 221, Int.negSucc 956,
    Int.ofNat 294, Int.ofNat 214, Int.negSucc 134, Int.negSucc 17, Int.ofNat 36, Int.negSucc 13, Int.ofNat 2, Int.ofNat 5
],
  [
    Int.negSucc 3037, Int.ofNat 4301, Int.negSucc 5852, Int.ofNat 3942, Int.negSucc 5139, Int.ofNat 3187, Int.negSucc 3816, Int.ofNat 2004,
    Int.negSucc 1791, Int.ofNat 439, Int.ofNat 831, Int.negSucc 1307, Int.ofNat 3557, Int.negSucc 2841, Int.ofNat 5401, Int.negSucc 3645,
    Int.ofNat 5182, Int.negSucc 3260, Int.ofNat 2397, Int.negSucc 1537, Int.negSucc 1675, Int.ofNat 1059, Int.negSucc 4001, Int.ofNat 3108,
    Int.negSucc 2290, Int.ofNat 2433, Int.ofNat 1617, Int.negSucc 1518, Int.ofNat 2893, Int.negSucc 4174, Int.ofNat 398, Int.ofNat 132,
    Int.negSucc 1786, Int.ofNat 4855, Int.negSucc 1516, Int.negSucc 1212, Int.ofNat 1309, Int.negSucc 3917, Int.ofNat 2313, Int.ofNat 4185,
    Int.negSucc 4145, Int.negSucc 1788, Int.ofNat 3208, Int.ofNat 90, Int.negSucc 1562, Int.ofNat 340, Int.ofNat 520, Int.negSucc 235,
    Int.negSucc 113, Int.ofNat 92, Int.ofNat 10, Int.negSucc 24, Int.ofNat 2, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1509, Int.negSucc 3066, Int.ofNat 2993, Int.negSucc 3147, Int.ofNat 2882, Int.negSucc 3239, Int.ofNat 2593, Int.negSucc 3195,
    Int.ofNat 1995, Int.negSucc 2779, Int.ofNat 979, Int.negSucc 1723, Int.negSucc 439, Int.ofNat 115, Int.negSucc 1991, Int.ofNat 2454,
    Int.negSucc 3113, Int.ofNat 4305, Int.negSucc 3136, Int.ofNat 4148, Int.negSucc 1717, Int.ofNat 1102, Int.ofNat 714, Int.negSucc 3227,
    Int.ofNat 2845, Int.negSucc 4624, Int.ofNat 2849, Int.negSucc 635, Int.negSucc 277, Int.ofNat 4007, Int.negSucc 3823, Int.ofNat 2152,
    Int.negSucc 1604, Int.negSucc 2660, Int.ofNat 4352, Int.negSucc 1528, Int.ofNat 578, Int.ofNat 1464, Int.negSucc 4570, Int.ofNat 1451,
    Int.ofNat 3864, Int.negSucc 2692, Int.negSucc 1555, Int.ofNat 1953, Int.ofNat 193, Int.negSucc 882, Int.ofNat 145, Int.ofNat 273,
    Int.negSucc 110, Int.negSucc 55, Int.ofNat 44, Int.ofNat 2, Int.negSucc 11, Int.ofNat 4, Int.negSucc 0, Int.negSucc 1
],
  [
    Int.ofNat 508, Int.negSucc 596, Int.ofNat 970, Int.negSucc 503, Int.ofNat 825, Int.negSucc 321, Int.ofNat 566, Int.negSucc 64,
    Int.ofNat 193, Int.ofNat 223, Int.negSucc 255, Int.ofNat 460, Int.negSucc 672, Int.ofNat 544, Int.negSucc 878, Int.ofNat 410,
    Int.negSucc 694, Int.ofNat 106, Int.negSucc 106, Int.negSucc 190, Int.ofNat 554, Int.negSucc 287, Int.ofNat 699, Int.negSucc 147,
    Int.ofNat 44, Int.ofNat 108, Int.negSucc 732, Int.ofNat 341, Int.negSucc 500, Int.ofNat 299, Int.ofNat 489, Int.negSucc 304,
    Int.ofNat 535, Int.negSucc 639, Int.negSucc 313, Int.ofNat 483, Int.negSucc 303, Int.ofNat 589, Int.ofNat 126, Int.negSucc 1075,
    Int.ofNat 339, Int.ofNat 763, Int.negSucc 464, Int.negSucc 303, Int.ofNat 309, Int.ofNat 56, Int.negSucc 134, Int.ofNat 10,
    Int.ofNat 41, Int.negSucc 11, Int.negSucc 9, Int.ofNat 4, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 184, Int.ofNat 491, Int.negSucc 376, Int.ofNat 532, Int.negSucc 396, Int.ofNat 602, Int.negSucc 412, Int.ofNat 667,
    Int.negSucc 401, Int.ofNat 669, Int.negSucc 328, Int.ofNat 531, Int.negSucc 164, Int.ofNat 190, Int.ofNat 94, Int.negSucc 323,
    Int.ofNat 393, Int.negSucc 809, Int.ofNat 607, Int.negSucc 916, Int.ofNat 562, Int.negSucc 386, Int.ofNat 144, Int.ofNat 516,
    Int.negSucc 501, Int.ofNat 941, Int.negSucc 811, Int.ofNat 303, Int.negSucc 179, Int.negSucc 637, Int.ofNat 869, Int.negSucc 545,
    Int.ofNat 546, Int.ofNat 268, Int.negSucc 915, Int.ofNat 459, Int.negSucc 264, Int.negSucc 54, Int.ofNat 935, Int.negSucc 655,
    Int.negSucc 620, Int.ofNat 768, Int.ofNat 136, Int.negSucc 466, Int.ofNat 66, Int.ofNat 182, Int.negSucc 71, Int.negSucc 46,
    Int.ofNat 33, Int.ofNat 6, Int.negSucc 11, Int.ofNat 1, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 100, Int.ofNat 86, Int.negSucc 190, Int.ofNat 60, Int.negSucc 154, Int.ofNat 9, Int.negSucc 92, Int.negSucc 56,
    Int.negSucc 7, Int.negSucc 121, Int.ofNat 86, Int.negSucc 156, Int.ofNat 161, Int.negSucc 131, Int.ofNat 178, Int.negSucc 39,
    Int.ofNat 102, Int.ofNat 81, Int.negSucc 51, Int.ofNat 148, Int.negSucc 185, Int.ofNat 92, Int.negSucc 158, Int.negSucc 50,
    Int.ofNat 67, Int.negSucc 143, Int.ofNat 263, Int.negSucc 98, Int.ofNat 114, Int.ofNat 25, Int.negSucc 229, Int.ofNat 133,
    Int.negSucc 172, Int.ofNat 98, Int.ofNat 194, Int.negSucc 169, Int.ofNat 88, Int.negSucc 110, Int.negSucc 146, Int.ofNat 314,
    Int.ofNat 8, Int.negSucc 267, Int.ofNat 82, Int.ofNat 129, Int.negSucc 76, Int.negSucc 37, Int.ofNat 39, Int.ofNat 4,
    Int.negSucc 13, Int.ofNat 1, Int.ofNat 3, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l2a_c7_snd_p6 : List (List Int) := [
  [
    Int.negSucc 22, Int.negSucc 10, Int.negSucc 39, Int.negSucc 25, Int.negSucc 21, Int.negSucc 53, Int.ofNat 9, Int.negSucc 89,
    Int.ofNat 49, Int.negSucc 123, Int.ofNat 91, Int.negSucc 136, Int.ofNat 119, Int.negSucc 108, Int.ofNat 109, Int.negSucc 32,
    Int.ofNat 46, Int.ofNat 70, Int.negSucc 60, Int.ofNat 139, Int.negSucc 150, Int.ofNat 113, Int.negSucc 132, Int.negSucc 3,
    Int.ofNat 26, Int.negSucc 112, Int.ofNat 185, Int.negSucc 106, Int.ofNat 116, Int.ofNat 5, Int.negSucc 136, Int.ofNat 106,
    Int.negSucc 153, Int.ofNat 74, Int.ofNat 119, Int.negSucc 110, Int.ofNat 91, Int.negSucc 90, Int.negSucc 114, Int.ofNat 219,
    Int.ofNat 9, Int.negSucc 176, Int.ofNat 53, Int.ofNat 81, Int.negSucc 48, Int.negSucc 22, Int.ofNat 24, Int.ofNat 2,
    Int.negSucc 8, Int.ofNat 1, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 37, Int.negSucc 37, Int.ofNat 70, Int.negSucc 29, Int.ofNat 58, Int.negSucc 13, Int.ofNat 36, Int.ofNat 8,
    Int.ofNat 6, Int.ofNat 31, Int.negSucc 28, Int.ofNat 48, Int.negSucc 60, Int.ofNat 48, Int.negSucc 71, Int.ofNat 28,
    Int.negSucc 50, Int.negSucc 5, Int.ofNat 3, Int.negSucc 32, Int.ofNat 58, Int.negSucc 32, Int.ofNat 62, Int.negSucc 5,
    Int.negSucc 4, Int.ofNat 25, Int.negSucc 76, Int.ofNat 36, Int.negSucc 46, Int.ofNat 16, Int.ofNat 54, Int.negSucc 36,
    Int.ofNat 55, Int.negSucc 50, Int.negSucc 40, Int.ofNat 49, Int.negSucc 31, Int.ofNat 48, Int.ofNat 26, Int.negSucc 101,
    Int.ofNat 19, Int.ofNat 76, Int.negSucc 37, Int.negSucc 32, Int.ofNat 27, Int.ofNat 7, Int.negSucc 12, Int.ofNat 0,
    Int.ofNat 4, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15, Int.negSucc 15, Int.ofNat 28, Int.negSucc 11, Int.ofNat 22, Int.negSucc 4, Int.ofNat 12, Int.ofNat 5,
    Int.negSucc 2, Int.ofNat 18, Int.negSucc 20, Int.ofNat 28, Int.negSucc 36, Int.ofNat 32, Int.negSucc 43, Int.ofNat 25,
    Int.negSucc 32, Int.ofNat 7, Int.negSucc 2, Int.negSucc 13, Int.ofNat 31, Int.negSucc 26, Int.ofNat 42, Int.negSucc 20,
    Int.ofNat 11, Int.ofNat 2, Int.negSucc 34, Int.ofNat 26, Int.negSucc 35, Int.ofNat 24, Int.ofNat 13, Int.negSucc 16,
    Int.ofNat 34, Int.negSucc 38, Int.negSucc 5, Int.ofNat 20, Int.negSucc 22, Int.ofNat 35, Int.ofNat 3, Int.negSucc 52,
    Int.ofNat 22, Int.ofNat 32, Int.negSucc 24, Int.negSucc 10, Int.ofNat 14, Int.ofNat 0, Int.negSucc 5, Int.ofNat 1,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13, Int.ofNat 16, Int.negSucc 26, Int.ofNat 14, Int.negSucc 22, Int.ofNat 9, Int.negSucc 15, Int.ofNat 2,
    Int.negSucc 4, Int.negSucc 5, Int.ofNat 8, Int.negSucc 12, Int.ofNat 20, Int.negSucc 16, Int.ofNat 27, Int.negSucc 15,
    Int.ofNat 22, Int.negSucc 8, Int.ofNat 5, Int.ofNat 2, Int.negSucc 15, Int.ofNat 10, Int.negSucc 22, Int.ofNat 10,
    Int.negSucc 6, Int.ofNat 2, Int.ofNat 17, Int.negSucc 11, Int.ofNat 17, Int.negSucc 15, Int.negSucc 7, Int.ofNat 7,
    Int.negSucc 15, Int.ofNat 23, Int.ofNat 1, Int.negSucc 11, Int.ofNat 10, Int.negSucc 19, Int.ofNat 1, Int.ofNat 29,
    Int.negSucc 15, Int.negSucc 17, Int.ofNat 15, Int.ofNat 5, Int.negSucc 9, Int.negSucc 0, Int.ofNat 3, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 3, Int.ofNat 3, Int.negSucc 5, Int.ofNat 2, Int.negSucc 4, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 2, Int.ofNat 3, Int.negSucc 4, Int.ofNat 6, Int.negSucc 5, Int.ofNat 8, Int.negSucc 5,
    Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.ofNat 1, Int.negSucc 5, Int.ofNat 4, Int.negSucc 8, Int.ofNat 5,
    Int.negSucc 3, Int.ofNat 1, Int.ofNat 4, Int.negSucc 4, Int.ofNat 6, Int.negSucc 6, Int.negSucc 0, Int.ofNat 2,
    Int.negSucc 5, Int.ofNat 7, Int.negSucc 0, Int.negSucc 3, Int.ofNat 4, Int.negSucc 7, Int.ofNat 1, Int.ofNat 8,
    Int.negSucc 5, Int.negSucc 4, Int.ofNat 5, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3, Int.negSucc 4, Int.ofNat 6, Int.negSucc 3, Int.ofNat 5, Int.negSucc 2, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 5, Int.ofNat 4, Int.negSucc 6, Int.ofNat 4,
    Int.negSucc 6, Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.ofNat 3, Int.negSucc 2, Int.ofNat 5, Int.negSucc 3,
    Int.ofNat 2, Int.negSucc 1, Int.negSucc 3, Int.ofNat 2, Int.negSucc 4, Int.ofNat 4, Int.ofNat 0, Int.negSucc 1,
    Int.ofNat 3, Int.negSucc 6, Int.ofNat 0, Int.ofNat 2, Int.negSucc 2, Int.ofNat 5, Int.negSucc 1, Int.negSucc 6,
    Int.ofNat 4, Int.ofNat 3, Int.negSucc 4, Int.negSucc 0, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 1,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

def cd_HH_l2a_c7_snd_M : List (List Int) := cd_HH_l2a_c7_snd_p0 ++ cd_HH_l2a_c7_snd_p1 ++ cd_HH_l2a_c7_snd_p2 ++ cd_HH_l2a_c7_snd_p3 ++ cd_HH_l2a_c7_snd_p4 ++ cd_HH_l2a_c7_snd_p5 ++ cd_HH_l2a_c7_snd_p6
def cd_HH_l2a_c7_snd : List (List Int) × Nat := (cd_HH_l2a_c7_snd_M, 32361456391)

def cd_HH_l2a_c7 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_HH_l2a_c7_fst, cd_HH_l2a_c7_snd)
theorem cert_cd_HH_l2a_c7 :
    bTube2DPairEq (fBuildCdChunk false true 28 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      cd_HH_l2a_c7 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
