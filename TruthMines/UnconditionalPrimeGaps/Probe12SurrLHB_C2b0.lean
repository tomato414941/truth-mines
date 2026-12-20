import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_ccc4_p0 : List (List Int) := [
  [
    Int.ofNat 78386319991149, Int.negSucc 134240758369904, Int.ofNat 79293424279521, Int.negSucc 20582375887475, Int.negSucc 17040603983523, Int.ofNat 26523901256703, Int.negSucc 17506567026822, Int.ofNat 4673841545252,
    Int.ofNat 2870316459982, Int.negSucc 4143611661032, Int.ofNat 2414351714666, Int.negSucc 666382031809, Int.negSucc 103236163139, Int.ofNat 195369972250, Int.negSucc 98319727997, Int.ofNat 29832734689,
    Int.negSucc 6945598512, Int.ofNat 1792903286, Int.negSucc 406331035, Int.negSucc 46075958, Int.ofNat 88293293, Int.negSucc 10774642, Int.negSucc 19811496, Int.ofNat 12074724,
    Int.ofNat 10339898, Int.negSucc 6847637, Int.negSucc 1222509, Int.ofNat 4480710, Int.negSucc 3691391, Int.negSucc 2980969, Int.negSucc 1301975, Int.negSucc 5044535,
    Int.negSucc 2874893, Int.ofNat 323133, Int.ofNat 574704, Int.ofNat 3787864, Int.ofNat 5420668, Int.ofNat 902812, Int.negSucc 2212531, Int.negSucc 369819,
    Int.ofNat 552610, Int.negSucc 1333489, Int.negSucc 2102733, Int.negSucc 534360, Int.ofNat 1001225, Int.ofNat 999525, Int.ofNat 249784, Int.negSucc 159933,
    Int.negSucc 146848, Int.negSucc 25421, Int.ofNat 12483, Int.negSucc 15594, Int.negSucc 20967, Int.negSucc 6818, Int.ofNat 5177, Int.ofNat 7752,
    Int.ofNat 3073, Int.negSucc 14, Int.negSucc 1078, Int.negSucc 880, Int.negSucc 357, Int.negSucc 127, Int.negSucc 7, Int.ofNat 4,
    Int.ofNat 6, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 29470476090168, Int.negSucc 59046578570844, Int.ofNat 57458843015808, Int.negSucc 50594081451795, Int.ofNat 37330332168863, Int.negSucc 20880774388293, Int.ofNat 6642993743929, Int.ofNat 1661896234638,
    Int.negSucc 3992473078726, Int.ofNat 2916344993648, Int.negSucc 1169460302764, Int.ofNat 119169578818, Int.ofNat 172853071239, Int.negSucc 126395093216, Int.ofNat 44794008713, Int.negSucc 9139192384,
    Int.ofNat 1474493179, Int.negSucc 493308451, Int.ofNat 96123131, Int.ofNat 86395806, Int.negSucc 50290792, Int.ofNat 4324379, Int.ofNat 30124852, Int.negSucc 10024168,
    Int.ofNat 2526102, Int.ofNat 4910312, Int.negSucc 249190, Int.ofNat 913861, Int.negSucc 5644209, Int.negSucc 3091645, Int.negSucc 4731595, Int.negSucc 10797834,
    Int.negSucc 4224218, Int.ofNat 632212, Int.ofNat 381146, Int.ofNat 7925731, Int.ofNat 11163943, Int.ofNat 1429024, Int.negSucc 4507108, Int.negSucc 572655,
    Int.ofNat 1082098, Int.negSucc 2742851, Int.negSucc 4198663, Int.negSucc 988616, Int.ofNat 1994902, Int.ofNat 1973576, Int.ofNat 519360, Int.negSucc 342135,
    Int.negSucc 293125, Int.negSucc 40253, Int.ofNat 17120, Int.negSucc 27311, Int.negSucc 42957, Int.negSucc 14084, Int.ofNat 11803, Int.ofNat 14374,
    Int.ofNat 6667, Int.negSucc 221, Int.negSucc 2218, Int.negSucc 1656, Int.negSucc 782, Int.negSucc 212, Int.negSucc 30, Int.ofNat 15,
    Int.ofNat 11, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 144621696100887, Int.ofNat 246359932797420, Int.negSucc 141853101135413, Int.ofNat 30422706500778, Int.ofNat 40460775753713, Int.negSucc 57296361914366, Int.ofNat 38508806486832, Int.negSucc 12304071193989,
    Int.negSucc 3639147996545, Int.ofNat 7173589109454, Int.negSucc 4456822849301, Int.ofNat 1311312355601, Int.ofNat 152688917165, Int.negSucc 359650055639, Int.ofNat 188690614787, Int.negSucc 58599623352,
    Int.ofNat 13380102605, Int.negSucc 3257674305, Int.ofNat 792789800, Int.ofNat 61680325, Int.negSucc 147790263, Int.ofNat 31255148, Int.ofNat 53786830, Int.negSucc 26531732,
    Int.negSucc 2344224, Int.ofNat 12509024, Int.negSucc 59949, Int.negSucc 2543951, Int.negSucc 4960709, Int.negSucc 1813071, Int.negSucc 5725529, Int.negSucc 11159837,
    Int.negSucc 3368072, Int.ofNat 773763, Int.ofNat 167740, Int.ofNat 8242046, Int.ofNat 11213239, Int.ofNat 1008053, Int.negSucc 4600369, Int.negSucc 407351,
    Int.ofNat 1049740, Int.negSucc 2862539, Int.negSucc 4167585, Int.negSucc 864950, Int.ofNat 2036269, Int.ofNat 1944648, Int.ofNat 489607, Int.negSucc 360048,
    Int.negSucc 287360, Int.negSucc 33808, Int.ofNat 15130, Int.negSucc 26818, Int.negSucc 43218, Int.negSucc 13442, Int.ofNat 12540, Int.ofNat 14003,
    Int.ofNat 6627, Int.negSucc 378, Int.negSucc 2249, Int.negSucc 1613, Int.negSucc 781, Int.negSucc 194, Int.negSucc 32, Int.ofNat 17,
    Int.ofNat 10, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 80706221903103, Int.ofNat 162414786883607, Int.negSucc 159240682942513, Int.ofNat 140313351283247, Int.negSucc 102039148697322, Int.ofNat 54515831547038, Int.negSucc 14271432827517, Int.negSucc 7921262696320,
    Int.ofNat 12743309907956, Int.negSucc 8383414267841, Int.ofNat 2907615958541, Int.ofNat 56078449689, Int.negSucc 705811780257, Int.ofNat 438218939334, Int.negSucc 146775844119, Int.ofNat 28657807427,
    Int.negSucc 4254370437, Int.ofNat 1475261307, Int.negSucc 305940506, Int.negSucc 232610927, Int.ofNat 179524086, Int.ofNat 6674406, Int.negSucc 49800688, Int.ofNat 16898528,
    Int.ofNat 26526609, Int.negSucc 13499192, Int.negSucc 4685395, Int.ofNat 8987361, Int.negSucc 6984051, Int.negSucc 6411776, Int.negSucc 3377239, Int.negSucc 9660502,
    Int.negSucc 4958669, Int.ofNat 761645, Int.ofNat 1731035, Int.ofNat 8320906, Int.ofNat 10311754, Int.ofNat 843642, Int.negSucc 4460352, Int.negSucc 423297,
    Int.ofNat 946360, Int.negSucc 2944947, Int.negSucc 4092644, Int.negSucc 744154, Int.ofNat 2142063, Int.ofNat 1920122, Int.ofNat 390461, Int.negSucc 358657,
    Int.negSucc 278617, Int.negSucc 35838, Int.ofNat 24414, Int.negSucc 33438, Int.negSucc 41408, Int.negSucc 11320, Int.ofNat 11604, Int.ofNat 15144,
    Int.ofNat 5643, Int.negSucc 406, Int.negSucc 2204, Int.negSucc 1694, Int.negSucc 671, Int.negSucc 220, Int.negSucc 10, Int.ofNat 12,
    Int.ofNat 12, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 118740469639850, Int.negSucc 201378376418804, Int.ofNat 112466748686172, Int.negSucc 15463883404693, Int.negSucc 48948251729337, Int.ofNat 66445643092982, Int.negSucc 49872200578490, Int.ofNat 23036970757435,
    Int.negSucc 3422836094868, Int.negSucc 4337108839627, Int.ofNat 4302945204399, Int.negSucc 1999862941725, Int.ofNat 386096344221, Int.ofNat 138121962171, Int.negSucc 136405961530, Int.ofNat 51481423528,
    Int.negSucc 11065283431, Int.ofNat 1864284292, Int.negSucc 604067102, Int.ofNat 184031414, Int.ofNat 44904568, Int.negSucc 54399066, Int.ofNat 20663210, Int.ofNat 13559996,
    Int.negSucc 924393, Int.negSucc 4422810, Int.ofNat 3797438, Int.ofNat 2030077, Int.negSucc 8608176, Int.negSucc 2862681, Int.negSucc 4539647, Int.negSucc 11111140,
    Int.negSucc 3299444, Int.ofNat 1553056, Int.ofNat 1320221, Int.ofNat 8728185, Int.ofNat 10374617, Int.ofNat 5912, Int.negSucc 4659979, Int.negSucc 76941,
    Int.ofNat 865397, Int.negSucc 3201975, Int.negSucc 4006340, Int.negSucc 454842, Int.ofNat 2231358, Int.ofNat 1833208, Int.ofNat 322982, Int.negSucc 389815,
    Int.negSucc 267650, Int.negSucc 20228, Int.ofNat 19960, Int.negSucc 33426, Int.negSucc 41061, Int.negSucc 10127, Int.ofNat 13248, Int.ofNat 14336,
    Int.ofNat 5419, Int.negSucc 676, Int.negSucc 2290, Int.negSucc 1591, Int.negSucc 664, Int.negSucc 186, Int.negSucc 10, Int.ofNat 14,
    Int.ofNat 11, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 103775906923204, Int.negSucc 209579532399508, Int.ofNat 207214708293795, Int.negSucc 184365515506887, Int.ofNat 135260223936176, Int.negSucc 72593735153765, Int.ofNat 18424942541621, Int.ofNat 12093511414906,
    Int.negSucc 18996641508312, Int.ofNat 12909018753823, Int.negSucc 4912646540577, Int.ofNat 329064775570, Int.ofNat 872101386896, Int.negSucc 606001480641, Int.ofNat 210338669372, Int.negSucc 38428448389,
    Int.ofNat 3249863085, Int.negSucc 1242390549, Int.ofNat 617713017, Int.ofNat 150183339, Int.negSucc 218779297, Int.ofNat 51230960, Int.ofNat 64460805, Int.negSucc 39382019,
    Int.negSucc 1839522, Int.ofNat 15184025, Int.negSucc 1059102, Int.negSucc 4790215, Int.negSucc 4900741, Int.negSucc 1548536, Int.negSucc 7516157, Int.negSucc 10595061,
    Int.negSucc 1250514, Int.ofNat 1282956, Int.ofNat 1338752, Int.ofNat 9727653, Int.ofNat 9890936, Int.negSucc 1165682, Int.negSucc 4577577, Int.ofNat 338707,
    Int.ofNat 623089, Int.negSucc 3487199, Int.negSucc 3827618, Int.negSucc 103769, Int.ofNat 2312471, Int.ofNat 1726621, Int.ofNat 238478, Int.negSucc 430459,
    Int.negSucc 247859, Int.negSucc 1782, Int.ofNat 13249, Int.negSucc 32745, Int.negSucc 41079, Int.negSucc 8077, Int.ofNat 15063, Int.ofNat 13164,
    Int.ofNat 5301, Int.negSucc 1129, Int.negSucc 2337, Int.negSucc 1460, Int.negSucc 667, Int.negSucc 131, Int.negSucc 17, Int.ofNat 20,
    Int.ofNat 9, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 86977870321470, Int.ofNat 147189006877134, Int.negSucc 80036015177270, Int.ofNat 3809236049260, Int.ofNat 50589731486162, Int.negSucc 68822413620015, Int.ofNat 56821018431174, Int.negSucc 31973549519304,
    Int.ofNat 10293856305615, Int.ofNat 1204081977780, Int.negSucc 3942742610901, Int.ofNat 2649150695627, Int.negSucc 948970925152, Int.ofNat 100138661101, Int.ofNat 82554604837, Int.negSucc 46355718669,
    Int.ofNat 9152101077, Int.ofNat 65721523, Int.ofNat 57721531, Int.negSucc 295276633, Int.ofNat 107135522, Int.ofNat 42555798, Int.negSucc 42133138, Int.ofNat 4654817,
    Int.ofNat 25183213, Int.negSucc 10923120, Int.negSucc 3690964, Int.ofNat 5105315, Int.negSucc 7922469, Int.negSucc 5068545, Int.negSucc 5356666, Int.negSucc 9416339,
    Int.negSucc 2074923, Int.ofNat 1794408, Int.ofNat 2981677, Int.ofNat 9866035, Int.ofNat 8623559, Int.negSucc 1828559, Int.negSucc 4371578, Int.ofNat 519098,
    Int.ofNat 364273, Int.negSucc 3712978, Int.negSucc 3589535, Int.ofNat 240486, Int.ofNat 2437490, Int.ofNat 1608690, Int.ofNat 80991, Int.negSucc 437225,
    Int.negSucc 220968, Int.ofNat 3628, Int.ofNat 18396, Int.negSucc 39502, Int.negSucc 38544, Int.negSucc 4536, Int.ofNat 14813, Int.ofNat 13690,
    Int.ofNat 4045, Int.negSucc 1341, Int.negSucc 2284, Int.negSucc 1476, Int.negSucc 539, Int.negSucc 139, Int.ofNat 3, Int.ofNat 16,
    Int.ofNat 10, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 98917503692111, Int.ofNat 200246095729001, Int.negSucc 199093345007848, Int.ofNat 178208905677177, Int.negSucc 131265291283638, Int.ofNat 70154683498853, Int.negSucc 16557847792820, Int.negSucc 14010329523047,
    Int.ofNat 20901309150743, Int.negSucc 14387429486954, Int.ofNat 5721264592187, Int.negSucc 585097944445, Int.negSucc 877035908564, Int.ofNat 652405360518, Int.negSucc 226487170513, Int.ofNat 34808678589,
    Int.ofNat 1446756512, Int.ofNat 24418769, Int.negSucc 796183191, Int.ofNat 70969036, Int.ofNat 170093195, Int.negSucc 57344283, Int.negSucc 15958023, Int.ofNat 24937528,
    Int.ofNat 8518773, Int.negSucc 13830506, Int.ofNat 2519615, Int.ofNat 2928451, Int.negSucc 9658350, Int.negSucc 3883590, Int.negSucc 6019458, Int.negSucc 9310654,
    Int.negSucc 703743, Int.ofNat 2315566, Int.ofNat 3648737, Int.ofNat 10344264, Int.ofNat 7517584, Int.negSucc 2951234, Int.negSucc 4105064, Int.ofNat 916425,
    Int.negSucc 16807, Int.negSucc 4009919, Int.negSucc 3248840, Int.ofNat 687560, Int.ofNat 2519935, Int.ofNat 1425462, Int.negSucc 60821, Int.negSucc 446065,
    Int.negSucc 193056, Int.ofNat 17906, Int.ofNat 16699, Int.negSucc 44262, Int.negSucc 35592, Int.negSucc 1373, Int.ofNat 15657, Int.ofNat 13183,
    Int.ofNat 3033, Int.negSucc 1601, Int.negSucc 2298, Int.negSucc 1385, Int.negSucc 455, Int.negSucc 121, Int.ofNat 15, Int.ofNat 14,
    Int.ofNat 10, Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc4_p1 : List (List Int) := [
  [
    Int.ofNat 57971247111982, Int.negSucc 97709821960760, Int.ofNat 50964722020993, Int.ofNat 4451365133227, Int.negSucc 46851397979207, Int.ofNat 63384758686965, Int.negSucc 55143292321209, Int.ofNat 33822617909979,
    Int.negSucc 12963842982126, Int.ofNat 378980679740, Int.ofNat 3618010071990, Int.negSucc 2884922605531, Int.ofNat 1182545990591, Int.negSucc 188630706900, Int.negSucc 70949264088, Int.ofNat 46243769278,
    Int.negSucc 5745438633, Int.negSucc 2742589645, Int.ofNat 548776591, Int.ofNat 463583512, Int.negSucc 199284090, Int.negSucc 31997227, Int.ofNat 76459603, Int.negSucc 16925698,
    Int.negSucc 14037966, Int.ofNat 6953951, Int.ofNat 6502396, Int.negSucc 7491802, Int.negSucc 8819443, Int.negSucc 336752, Int.negSucc 8544787, Int.negSucc 9465433,
    Int.ofNat 2039066, Int.ofNat 2948684, Int.ofNat 3624812, Int.ofNat 10766130, Int.ofNat 6522286, Int.negSucc 4251939, Int.negSucc 3776372, Int.ofNat 1383129,
    Int.negSucc 492614, Int.negSucc 4307903, Int.negSucc 2806971, Int.ofNat 1224277, Int.ofNat 2524672, Int.ofNat 1184471, Int.negSucc 169441, Int.negSucc 470880,
    Int.negSucc 154986, Int.ofNat 41997, Int.ofNat 1927, Int.negSucc 42679, Int.negSucc 33607, Int.ofNat 1400, Int.ofNat 17999, Int.ofNat 11010,
    Int.ofNat 2719, Int.negSucc 2097, Int.negSucc 2326, Int.negSucc 1159, Int.negSucc 458, Int.negSucc 52, Int.ofNat 5, Int.ofNat 20,
    Int.ofNat 7, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 81457551520298, Int.negSucc 165883598949440, Int.ofNat 167087891601177, Int.negSucc 151437475523769, Int.ofNat 112327714547001, Int.negSucc 59598141028030, Int.ofNat 12500326590496, Int.ofNat 14565203772109,
    Int.negSucc 20382985628600, Int.ofNat 13932804302854, Int.negSucc 5516570716319, Int.ofNat 512185041171, Int.ofNat 897225849213, Int.negSucc 639856036492, Int.ofNat 198772511845, Int.negSucc 12932255361,
    Int.negSucc 9966705176, Int.ofNat 536344043, Int.ofNat 1807858781, Int.negSucc 427314454, Int.negSucc 198087514, Int.ofNat 139373014, Int.ofNat 6881839, Int.negSucc 42421741,
    Int.ofNat 20658076, Int.ofNat 5083896, Int.negSucc 6525088, Int.negSucc 5037182, Int.negSucc 4833237, Int.negSucc 3359656, Int.negSucc 9855602, Int.negSucc 6229374,
    Int.ofNat 3046340, Int.ofNat 2326185, Int.ofNat 5216396, Int.ofNat 11226634, Int.ofNat 4226120, Int.negSucc 5291488, Int.negSucc 2868392, Int.ofNat 1622780,
    Int.negSucc 1192543, Int.negSucc 4459179, Int.negSucc 2174852, Int.ofNat 1686086, Int.ofNat 2486318, Int.ofNat 944885, Int.negSucc 332516, Int.negSucc 452495,
    Int.negSucc 105125, Int.ofNat 45999, Int.negSucc 796, Int.negSucc 47353, Int.negSucc 29636, Int.ofNat 6328, Int.ofNat 17533, Int.ofNat 10425,
    Int.ofNat 1497, Int.negSucc 2425, Int.negSucc 2163, Int.negSucc 1093, Int.negSucc 344, Int.negSucc 40, Int.ofNat 15, Int.ofNat 18,
    Int.ofNat 6, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42992998609752, Int.ofNat 74564614354143, Int.negSucc 43689355496831, Int.ofNat 3265797129588, Int.ofNat 32611497754215, Int.negSucc 51602654871261, Int.ofNat 49829177461767, Int.negSucc 33686629999931,
    Int.ofNat 14681812317729, Int.negSucc 1661597269099, Int.negSucc 3245410343060, Int.ofNat 2966257222117, Int.negSucc 1294880564818, Int.ofNat 224653185176, Int.ofNat 65692915938, Int.negSucc 37409213879,
    Int.negSucc 4795857250, Int.ofNat 8004776422, Int.negSucc 1259760549, Int.negSucc 951488571, Int.ofNat 483218787, Int.ofNat 26115172, Int.negSucc 121287786, Int.ofNat 44310187,
    Int.ofNat 34181241, Int.negSucc 33514353, Int.negSucc 511267, Int.ofNat 6109660, Int.negSucc 11080569, Int.negSucc 6550846, Int.negSucc 6161046, Int.negSucc 4509649,
    Int.ofNat 2193515, Int.ofNat 3599339, Int.ofNat 7249737, Int.ofNat 10029158, Int.ofNat 1806649, Int.negSucc 5509378, Int.negSucc 1996613, Int.ofNat 1535832,
    Int.negSucc 1864632, Int.negSucc 4430257, Int.negSucc 1477613, Int.ofNat 2127957, Int.ofNat 2396921, Int.ofNat 642119, Int.negSucc 480418, Int.negSucc 401808,
    Int.negSucc 61248, Int.ofNat 49368, Int.negSucc 4862, Int.negSucc 53105, Int.negSucc 22769, Int.ofNat 10248, Int.ofNat 16955, Int.ofNat 9780,
    Int.negSucc 75, Int.negSucc 2475, Int.negSucc 2042, Int.negSucc 1006, Int.negSucc 211, Int.negSucc 47, Int.ofNat 33, Int.ofNat 11,
    Int.ofNat 7, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 57248204542311, Int.ofNat 118084735054507, Int.negSucc 122684937551040, Int.ofNat 115693486389459, Int.negSucc 90135575099102, Int.ofNat 51668495474811, Int.negSucc 14571630108838, Int.negSucc 8814943176046,
    Int.ofNat 15625174425955, Int.negSucc 11670733349131, Int.ofNat 5071958356592, Int.negSucc 752540327004, Int.negSucc 618441933890, Int.ofNat 477678486186, Int.negSucc 122366920083, Int.negSucc 17306159830,
    Int.ofNat 16448522988, Int.ofNat 1631505688, Int.negSucc 4128711078, Int.ofNat 1175207529, Int.ofNat 219390135, Int.negSucc 271430835, Int.ofNat 96394597, Int.ofNat 31946522,
    Int.negSucc 46284369, Int.ofNat 285207, Int.ofNat 19028184, Int.negSucc 15930569, Int.negSucc 10855283, Int.ofNat 1985551, Int.negSucc 9973006, Int.negSucc 5056327,
    Int.ofNat 6640004, Int.ofNat 4336397, Int.ofNat 6285701, Int.ofNat 9608099, Int.ofNat 356368, Int.negSucc 6405047, Int.negSucc 1163306, Int.ofNat 1730364,
    Int.negSucc 2650445, Int.negSucc 4387010, Int.negSucc 620008, Int.ofNat 2605576, Int.ofNat 2132562, Int.ofNat 290466, Int.negSucc 539345, Int.negSucc 365697,
    Int.negSucc 15055, Int.ofNat 61324, Int.negSucc 24307, Int.negSucc 49403, Int.negSucc 17485, Int.ofNat 13205, Int.ofNat 18071, Int.ofNat 6876,
    Int.negSucc 520, Int.negSucc 2749, Int.negSucc 1966, Int.negSucc 735, Int.negSucc 210, Int.ofNat 9, Int.ofNat 21, Int.ofNat 14,
    Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 36583459648155, Int.negSucc 66984461398868, Int.ofNat 48573233610769, Int.negSucc 20410001140007, Int.negSucc 9895267796400, Int.ofNat 31617027333389, Int.negSucc 37604746280740, Int.ofNat 29320837365884,
    Int.negSucc 15103066322010, Int.ofNat 3534385832276, Int.ofNat 1779463457085, Int.negSucc 2278679470261, Int.ofNat 1093683035697, Int.negSucc 204022985213, Int.negSucc 46040597364, Int.ofNat 17280931160,
    Int.ofNat 16245569228, Int.negSucc 11016054657, Int.ofNat 531851184, Int.ofNat 1852447126, Int.negSucc 785170360, Int.ofNat 74131393, Int.ofNat 109829348, Int.negSucc 92564602,
    Int.ofNat 14559152, Int.ofNat 21947386, Int.negSucc 12614547, Int.negSucc 14275427, Int.ofNat 434060, Int.negSucc 4493835, Int.negSucc 11339628, Int.ofNat 1538946,
    Int.ofNat 6747323, Int.ofNat 3023476, Int.ofNat 8287199, Int.ofNat 8506944, Int.negSucc 2832555, Int.negSucc 6171840, Int.ofNat 352287, Int.ofNat 1187991,
    Int.negSucc 3572693, Int.negSucc 3888311, Int.ofNat 361499, Int.ofNat 2850769, Int.ofNat 1780423, Int.negSucc 17123, Int.negSucc 601888, Int.negSucc 298666,
    Int.ofNat 37496, Int.ofNat 54791, Int.negSucc 37337, Int.negSucc 46868, Int.negSucc 10883, Int.ofNat 17066, Int.ofNat 16831, Int.ofNat 4951,
    Int.negSucc 1318, Int.negSucc 2942, Int.negSucc 1691, Int.negSucc 587, Int.negSucc 149, Int.ofNat 34, Int.ofNat 16, Int.ofNat 15,
    Int.ofNat 3, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 32629286335023, Int.negSucc 68811660281295, Int.ofNat 75421626450296, Int.negSucc 76257312948300, Int.ofNat 64943701908188, Int.negSucc 42818293252163, Int.ofNat 18044374430624, Int.ofNat 334845140616,
    Int.negSucc 8226660420621, Int.ofNat 7756435841801, Int.negSucc 4017495064016, Int.ofNat 973983498952, Int.ofNat 215268631312, Int.negSucc 248477492616, Int.ofNat 43761101930, Int.ofNat 30956994804,
    Int.negSucc 12785226003, Int.negSucc 5619642495, Int.ofNat 5109501376, Int.negSucc 661697001, Int.negSucc 578680365, Int.ofNat 333723335, Int.negSucc 131038932, Int.ofNat 18550238,
    Int.ofNat 50749569, Int.negSucc 40161372, Int.negSucc 4568785, Int.ofNat 2223663, Int.negSucc 8226387, Int.negSucc 7398993, Int.negSucc 4865577, Int.ofNat 3188997,
    Int.ofNat 5259529, Int.ofNat 4814725, Int.ofNat 9262314, Int.ofNat 5461694, Int.negSucc 4986342, Int.negSucc 4991733, Int.ofNat 1254251, Int.ofNat 319570,
    Int.negSucc 4157061, Int.negSucc 3148353, Int.ofNat 1307839, Int.ofNat 2928513, Int.ofNat 1368976, Int.negSucc 316083, Int.negSucc 644385, Int.negSucc 184126,
    Int.ofNat 75077, Int.ofNat 31988, Int.negSucc 40163, Int.negSucc 47106, Int.negSucc 1878, Int.ofNat 20362, Int.ofNat 13847, Int.ofNat 4075,
    Int.negSucc 2755, Int.negSucc 2706, Int.negSucc 1394, Int.negSucc 532, Int.negSucc 14, Int.ofNat 5, Int.ofNat 32, Int.ofNat 7,
    Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 30991878482434, Int.ofNat 59414194837103, Int.negSucc 50085661986990, Int.ofNat 32100806548515, Int.negSucc 8373205569922, Int.negSucc 12871625792170, Int.ofNat 23616441822751, Int.negSucc 22086651814648,
    Int.ofNat 13349539476393, Int.negSucc 4513428519387, Int.negSucc 350302054077, Int.ofNat 1399094892731, Int.negSucc 787399480784, Int.ofNat 175841623856, Int.ofNat 12768224044, Int.ofNat 2683888853,
    Int.negSucc 19142964413, Int.ofNat 7772785838, Int.ofNat 1968675986, Int.negSucc 2150341529, Int.ofNat 235311903, Int.ofNat 218940844, Int.negSucc 83871721, Int.ofNat 57616773,
    Int.negSucc 38658725, Int.negSucc 16216666, Int.ofNat 18612113, Int.negSucc 15766994, Int.negSucc 7342123, Int.negSucc 1860173, Int.negSucc 5781267, Int.ofNat 4885316,
    Int.ofNat 7214077, Int.ofNat 5078837, Int.ofNat 8423608, Int.ofNat 2954095, Int.negSucc 6445088, Int.negSucc 3845842, Int.ofNat 2055603, Int.negSucc 654399,
    Int.negSucc 4639453, Int.negSucc 2133623, Int.ofNat 2217651, Int.ofNat 2846633, Int.ofNat 833671, Int.negSucc 598691, Int.negSucc 566869, Int.negSucc 89768,
    Int.ofNat 90277, Int.ofNat 22606, Int.negSucc 54903, Int.negSucc 38895, Int.ofNat 6861, Int.ofNat 20656, Int.ofNat 12647, Int.ofNat 1381,
    Int.negSucc 3144, Int.negSucc 2491, Int.negSucc 1230, Int.negSucc 304, Int.negSucc 9, Int.ofNat 27, Int.ofNat 24, Int.ofNat 6,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13486144318907, Int.ofNat 29801447896925, Int.negSucc 36354325656869, Int.ofNat 41819355028163, Int.negSucc 41247079576056, Int.ofNat 32813603201543, Int.negSucc 19301424544476, Int.ofNat 6270975752765,
    Int.ofNat 1788758016224, Int.negSucc 4075167730073, Int.ofNat 2899849572178, Int.negSucc 1109787696553, Int.ofNat 139673513147, Int.ofNat 52930994221, Int.ofNat 5829515226, Int.negSucc 27294594196,
    Int.ofNat 5421367341, Int.ofNat 6682970846, Int.negSucc 3054290587, Int.negSucc 915075084, Int.ofNat 789646055, Int.ofNat 55878032, Int.negSucc 102684468, Int.negSucc 8743424,
    Int.negSucc 24476895, Int.ofNat 25520455, Int.negSucc 1510841, Int.negSucc 24506138, Int.ofNat 1633371, Int.negSucc 2204554, Int.negSucc 4644546, Int.ofNat 7898454,
    Int.ofNat 7363232, Int.ofNat 5319689, Int.ofNat 7099127, Int.negSucc 151933, Int.negSucc 6962863, Int.negSucc 2105312, Int.ofNat 2236333, Int.negSucc 1920788,
    Int.negSucc 4629978, Int.negSucc 853029, Int.ofNat 2940124, Int.ofNat 2518387, Int.ofNat 240322, Int.negSucc 764085, Int.negSucc 444146, Int.negSucc 13753,
    Int.ofNat 106083, Int.ofNat 1698, Int.negSucc 67395, Int.negSucc 24465, Int.ofNat 12617, Int.ofNat 20913, Int.ofNat 10502, Int.negSucc 1343,
    Int.negSucc 2953, Int.negSucc 2425, Int.negSucc 939, Int.negSucc 119, Int.negSucc 29, Int.ofNat 60, Int.ofNat 7, Int.ofNat 9,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc4_p2 : List (List Int) := [
  [
    Int.ofNat 24127285306052, Int.negSucc 47788742418748, Int.ofNat 44348465288296, Int.negSucc 34458045367943, Int.ofNat 18166527793784, Int.negSucc 708738238800, Int.negSucc 11084871071467, Int.ofNat 13984470046330,
    Int.negSucc 10167636565484, Int.ofNat 4527293919751, Int.negSucc 709655792064, Int.negSucc 570428381342, Int.ofNat 455003962771, Int.negSucc 126550366090, Int.ofNat 5079225331, Int.negSucc 8454955343,
    Int.ofNat 13351209280, Int.negSucc 2822206654, Int.negSucc 2660416892, Int.ofNat 827275372, Int.ofNat 776189421, Int.negSucc 314149699, Int.negSucc 186241589, Int.ofNat 91196273,
    Int.ofNat 26002179, Int.negSucc 9617946, Int.negSucc 25864971, Int.negSucc 6356025, Int.ofNat 7901096, Int.negSucc 9412184, Int.negSucc 289294, Int.ofNat 12653654,
    Int.ofNat 4926199, Int.ofNat 4140652, Int.ofNat 6817170, Int.negSucc 2873110, Int.negSucc 7686755, Int.negSucc 23175, Int.ofNat 2267602, Int.negSucc 3392575,
    Int.negSucc 4247470, Int.ofNat 690824, Int.ofNat 3418298, Int.ofNat 1847205, Int.negSucc 273146, Int.negSucc 794178, Int.negSucc 342376, Int.ofNat 89881,
    Int.ofNat 98959, Int.negSucc 37287, Int.negSucc 58028, Int.negSucc 16960, Int.ofNat 19817, Int.ofNat 20831, Int.ofNat 5495, Int.negSucc 1658,
    Int.negSucc 3623, Int.negSucc 1977, Int.negSucc 551, Int.negSucc 141, Int.ofNat 69, Int.ofNat 22, Int.ofNat 16, Int.ofNat 3,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1014775923028, Int.negSucc 3849701398626, Int.ofNat 9006161479647, Int.negSucc 15999562310755, Int.ofNat 21658573424917, Int.negSucc 22593621200239, Int.ofNat 17844483583361, Int.negSucc 9904901577551,
    Int.ofNat 2779755594840, Int.ofNat 1022319363085, Int.negSucc 1705449284565, Int.ofNat 994526263110, Int.negSucc 311334582209, Int.ofNat 54418762962, Int.negSucc 24717409593, Int.ofNat 19567864813,
    Int.negSucc 2921237259, Int.negSucc 3463210557, Int.ofNat 272713762, Int.ofNat 1254745269, Int.ofNat 107303255, Int.negSucc 698028134, Int.ofNat 121739961, Int.ofNat 208561748,
    Int.negSucc 86040934, Int.negSucc 41280422, Int.ofNat 7264476, Int.ofNat 6575232, Int.negSucc 6038537, Int.negSucc 8838940, Int.ofNat 10566060, Int.ofNat 10099575,
    Int.ofNat 1449033, Int.ofNat 6978390, Int.ofNat 4388210, Int.negSucc 7309239, Int.negSucc 5755393, Int.ofNat 2508073, Int.ofNat 696617, Int.negSucc 4691018,
    Int.negSucc 2890051, Int.ofNat 2162176, Int.ofNat 3326693, Int.ofNat 1106267, Int.negSucc 675797, Int.negSucc 778008, Int.negSucc 163860, Int.ofNat 155620,
    Int.ofNat 59215, Int.negSucc 56208, Int.negSucc 52939, Int.negSucc 4381, Int.ofNat 25569, Int.ofNat 16791, Int.ofNat 2823, Int.negSucc 2965,
    Int.negSucc 3636, Int.negSucc 1349, Int.negSucc 421, Int.negSucc 32, Int.ofNat 81, Int.ofNat 8, Int.ofNat 19, Int.negSucc 0,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 16645231588161, Int.ofNat 33811947491020, Int.negSucc 33724040357214, Int.ofNat 29790097088795, Int.negSucc 20666173451505, Int.ofNat 8743877992546, Int.ofNat 1403852062822, Int.negSucc 6436557527503,
    Int.ofNat 6358975410415, Int.negSucc 3732555098547, Int.ofNat 1247511826154, Int.negSucc 46779529092, Int.negSucc 162763983141, Int.ofNat 61339947632, Int.negSucc 2392344226, Int.ofNat 3300975991,
    Int.negSucc 6057753069, Int.ofNat 896642896, Int.ofNat 715545219, Int.ofNat 1001950659, Int.negSucc 983346899, Int.negSucc 355358145, Int.ofNat 661837039, Int.negSucc 100856253,
    Int.negSucc 211416915, Int.ofNat 86451912, Int.ofNat 20843176, Int.negSucc 31266944, Int.negSucc 1796193, Int.ofNat 7227723, Int.ofNat 7476247, Int.ofNat 5403999,
    Int.ofNat 5791055, Int.ofNat 5864592, Int.negSucc 1873491, Int.negSucc 7328659, Int.negSucc 2290807, Int.ofNat 2440971, Int.negSucc 1171136, Int.negSucc 4676893,
    Int.negSucc 1290007, Int.ofNat 3159758, Int.ofNat 2953320, Int.ofNat 328849, Int.negSucc 1017351, Int.negSucc 621781, Int.ofNat 42732, Int.ofNat 148724,
    Int.ofNat 19357, Int.negSucc 63854, Int.negSucc 49165, Int.ofNat 13499, Int.ofNat 25719, Int.ofNat 12421, Int.ofNat 915, Int.negSucc 4891,
    Int.negSucc 2504, Int.negSucc 1139, Int.negSucc 264, Int.ofNat 122, Int.negSucc 0, Int.ofNat 44, Int.negSucc 1, Int.ofNat 4,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 6133819970974, Int.negSucc 11428905243073, Int.ofNat 8133724777904, Int.negSucc 1542541978484, Int.negSucc 6810631814229, Int.ofNat 13117060293481, Int.negSucc 14274236163329, Int.ofNat 10530620360351,
    Int.negSucc 5003506442049, Int.ofNat 865443644813, Int.ofNat 795063489364, Int.negSucc 795498731458, Int.ofNat 361318186601, Int.negSucc 100823944452, Int.ofNat 29708580150, Int.negSucc 14946319448,
    Int.ofNat 4403584878, Int.negSucc 234845002, Int.ofNat 841141802, Int.negSucc 114462179, Int.negSucc 1301917452, Int.ofNat 898563839, Int.ofNat 297749485, Int.negSucc 571387256,
    Int.ofNat 103119163, Int.ofNat 150525846, Int.negSucc 97873546, Int.negSucc 10112955, Int.ofNat 26992167, Int.negSucc 5696700, Int.ofNat 7290164, Int.ofNat 11275812,
    Int.ofNat 1753812, Int.ofNat 1567894, Int.negSucc 2157575, Int.negSucc 6945915, Int.negSucc 1219549, Int.ofNat 2862627, Int.negSucc 2490463, Int.negSucc 4701789,
    Int.ofNat 583738, Int.ofNat 4009974, Int.ofNat 2112961, Int.negSucc 560973, Int.negSucc 1064904, Int.negSucc 334666, Int.ofNat 134982, Int.ofNat 134899,
    Int.negSucc 14067, Int.negSucc 81418, Int.negSucc 26580, Int.ofNat 23523, Int.ofNat 24069, Int.ofNat 8775, Int.negSucc 2958, Int.negSucc 4239,
    Int.negSucc 2196, Int.negSucc 791, Int.ofNat 19, Int.ofNat 47, Int.ofNat 40, Int.ofNat 21, Int.ofNat 0, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 8712836518671, Int.negSucc 18160289286614, Int.ofNat 19603067209448, Int.negSucc 19928158289548, Int.ofNat 17473386886975, Int.negSucc 12088329866502, Int.ofNat 5507761516289, Int.negSucc 217513653396,
    Int.negSucc 2297446908668, Int.ofNat 2353385675390, Int.negSucc 1347998864994, Int.ofNat 472501229560, Int.negSucc 91320560899, Int.ofNat 15445757202, Int.negSucc 11704861473, Int.ofNat 3921600208,
    Int.ofNat 1350192407, Int.negSucc 1157022312, Int.ofNat 1349418381, Int.negSucc 1775613832, Int.ofNat 373453973, Int.ofNat 1104052378, Int.negSucc 854465531, Int.negSucc 155472667,
    Int.ofNat 432288268, Int.negSucc 129764251, Int.negSucc 104382288, Int.ofNat 80124952, Int.negSucc 3617131, Int.negSucc 12046143, Int.ofNat 22639052, Int.ofNat 2872088,
    Int.negSucc 2585321, Int.ofNat 3968954, Int.negSucc 5283865, Int.negSucc 7254942, Int.ofNat 2341652, Int.ofNat 2114348, Int.negSucc 4851245, Int.negSucc 3291224,
    Int.ofNat 2864157, Int.ofNat 3878291, Int.ofNat 866836, Int.negSucc 1114250, Int.negSucc 867609, Int.negSucc 98331, Int.ofNat 189379, Int.ofNat 113619,
    Int.negSucc 66092, Int.negSucc 79853, Int.ofNat 1594, Int.ofNat 26474, Int.ofNat 21674, Int.ofNat 3620, Int.negSucc 5311, Int.negSucc 3167,
    Int.negSucc 2095, Int.negSucc 204, Int.ofNat 80, Int.ofNat 1, Int.ofNat 83, Int.negSucc 15, Int.ofNat 13, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 7972717966750, Int.ofNat 15799341565979, Int.negSucc 14395512202091, Int.ofNat 10144819440015, Int.negSucc 3219974121983, Int.negSucc 3791323768270, Int.ofNat 7803599491917, Int.negSucc 7711864163353,
    Int.ofNat 4964987055954, Int.negSucc 1974024201747, Int.ofNat 218374144001, Int.ofNat 279661677855, Int.negSucc 200466005302, Int.ofNat 68247273095, Int.negSucc 19263344863, Int.ofNat 9883228139,
    Int.negSucc 4945290519, Int.ofNat 1891576378, Int.negSucc 690674998, Int.negSucc 885612197, Int.ofNat 1696454905, Int.negSucc 610144274, Int.negSucc 705457202, Int.ofNat 664109782,
    Int.ofNat 15928098, Int.negSucc 288085628, Int.ofNat 105091305, Int.ofNat 53370170, Int.negSucc 47506499, Int.ofNat 20017508, Int.ofNat 16362903, Int.negSucc 8133621,
    Int.ofNat 4357675, Int.ofNat 802836, Int.negSucc 9979720, Int.negSucc 2530910, Int.ofNat 4566827, Int.negSucc 1328138, Int.negSucc 5482611, Int.negSucc 519970,
    Int.ofNat 4169977, Int.ofNat 2918236, Int.negSucc 283134, Int.negSucc 1289043, Int.negSucc 606259, Int.ofNat 98757, Int.ofNat 254630, Int.ofNat 17836,
    Int.negSucc 101599, Int.negSucc 43610, Int.ofNat 10155, Int.ofNat 33223, Int.ofNat 15307, Int.negSucc 2535, Int.negSucc 4164, Int.negSucc 3851,
    Int.negSucc 862, Int.negSucc 7, Int.negSucc 23, Int.ofNat 136, Int.negSucc 11, Int.ofNat 16, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2726551296469, Int.ofNat 6020112574630, Int.negSucc 7634342134520, Int.ofNat 9752746913064, Int.negSucc 11136498065684, Int.ofNat 10497079291793, Int.negSucc 7642399936659, Int.ofNat 3819189349013,
    Int.negSucc 740366335292, Int.negSucc 710139479389, Int.ofNat 836955398720, Int.negSucc 465573483497, Int.ofNat 164313727711, Int.negSucc 46329920659, Int.ofNat 17580909316, Int.negSucc 6847066974,
    Int.ofNat 539245629, Int.ofNat 1471717667, Int.negSucc 1971361151, Int.ofNat 1488609903, Int.ofNat 166423974, Int.negSucc 1242799928, Int.ofNat 619336241, Int.ofNat 351524673,
    Int.negSucc 458365873, Int.ofNat 24524544, Int.ofNat 166504795, Int.negSucc 61983404, Int.negSucc 18879866, Int.ofNat 36764309, Int.negSucc 1847282, Int.negSucc 3633184,
    Int.ofNat 4722368, Int.negSucc 6529291, Int.negSucc 7440048, Int.ofNat 2215369, Int.ofNat 2787406, Int.negSucc 3906114, Int.negSucc 4130100, Int.ofNat 1996161,
    Int.ofNat 4512226, Int.ofNat 1557971, Int.negSucc 1182646, Int.negSucc 1236624, Int.negSucc 240555, Int.ofNat 305149, Int.ofNat 172317, Int.negSucc 67588,
    Int.negSucc 86219, Int.negSucc 26095, Int.ofNat 26840, Int.ofNat 32372, Int.ofNat 5676, Int.negSucc 4022, Int.negSucc 5048, Int.negSucc 2750,
    Int.negSucc 73, Int.negSucc 141, Int.ofNat 146, Int.ofNat 68, Int.negSucc 18, Int.ofNat 24, Int.negSucc 9, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 7464236351898, Int.negSucc 15174059711765, Int.ofNat 14959600010877, Int.negSucc 12527719745339, Int.ofNat 7417418277983, Int.negSucc 1321956996579, Int.negSucc 3171590518403, Int.ofNat 4623150733337,
    Int.negSucc 3589098880648, Int.ofNat 1738951033528, Int.negSucc 400431077889, Int.negSucc 107635160665, Int.ofNat 130686552754, Int.negSucc 51102709894, Int.ofNat 13188355793, Int.negSucc 6544531504,
    Int.ofNat 4434277207, Int.negSucc 2011012887, Int.ofNat 249688915, Int.ofNat 1105146933, Int.negSucc 1369405225, Int.ofNat 230842832, Int.ofNat 706430620, Int.negSucc 476562480,
    Int.negSucc 156450982, Int.ofNat 263056422, Int.negSucc 14561745, Int.negSucc 82822892, Int.ofNat 38283790, Int.ofNat 24626866, Int.negSucc 11332369, Int.negSucc 896264,
    Int.negSucc 215771, Int.negSucc 7506076, Int.negSucc 2688898, Int.ofNat 3481607, Int.ofNat 40865, Int.negSucc 4998759, Int.negSucc 1811385, Int.ofNat 4128384,
    Int.ofNat 3851867, Int.negSucc 73018, Int.negSucc 1710141, Int.negSucc 855860, Int.ofNat 193016, Int.ofNat 320776, Int.ofNat 30229, Int.negSucc 80231,
    Int.negSucc 77310, Int.negSucc 5770, Int.ofNat 45239, Int.ofNat 19466, Int.ofNat 762, Int.negSucc 5833, Int.negSucc 5277, Int.negSucc 535,
    Int.negSucc 500, Int.ofNat 206, Int.ofNat 152, Int.negSucc 52, Int.ofNat 57, Int.negSucc 21, Int.ofNat 8, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
]
]

private def st_LHB_ccc4_p3 : List (List Int) := [
  [
    Int.negSucc 2019943683192, Int.ofNat 3805126829936, Int.negSucc 2487287127001, Int.negSucc 702162509303, Int.ofNat 5013198598426, Int.negSucc 8179077519862, Int.ofNat 8361826633558, Int.negSucc 5810107486210,
    Int.ofNat 2456317270697, Int.negSucc 123467941689, Int.negSucc 693244981408, Int.ofNat 580745229182, Int.negSucc 269608779478, Int.ofNat 86420348573, Int.negSucc 25445372186, Int.ofNat 8762944673,
    Int.negSucc 1734432029, Int.negSucc 1249148400, Int.ofNat 1789910458, Int.negSucc 1051370720, Int.negSucc 337219880, Int.ofNat 959905917, Int.negSucc 357613252, Int.negSucc 360213446,
    Int.ofNat 300630474, Int.ofNat 77309695, Int.negSucc 134498558, Int.ofNat 6122881, Int.ofNat 61101579, Int.negSucc 5611588, Int.negSucc 17957136, Int.ofNat 3339804,
    Int.negSucc 771166, Int.negSucc 6909658, Int.negSucc 36416, Int.ofNat 3240644, Int.negSucc 2486686, Int.negSucc 4719720, Int.ofNat 1319728, Int.ofNat 5217665,
    Int.ofNat 2092467, Int.negSucc 1538547, Int.negSucc 1606069, Int.negSucc 201629, Int.ofNat 380486, Int.ofNat 195860, Int.negSucc 22628, Int.negSucc 109625,
    Int.negSucc 58962, Int.ofNat 33964, Int.ofNat 39203, Int.ofNat 10486, Int.negSucc 4271, Int.negSucc 7178, Int.negSucc 2595, Int.negSucc 661,
    Int.ofNat 34, Int.ofNat 262, Int.negSucc 18, Int.ofNat 40, Int.ofNat 3, Int.negSucc 4, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4325644183548, Int.ofNat 8974020184087, Int.negSucc 9628324435336, Int.ofNat 9797958289675, Int.negSucc 8626693441293, Int.ofNat 5922174430507, Int.negSucc 2507215256610, Int.negSucc 283478614797,
    Int.ofNat 1589621346430, Int.negSucc 1545926534786, Int.ofNat 915397810036, Int.negSucc 362255075236, Int.ofNat 96094019318, Int.negSucc 19755586351, Int.ofNat 4622899594, Int.ofNat 689152707,
    Int.negSucc 2485953210, Int.ofNat 1661489262, Int.negSucc 265843605, Int.negSucc 854555749, Int.ofNat 984213252, Int.negSucc 153771206, Int.negSucc 510627575, Int.ofNat 298998355,
    Int.ofNat 144949602, Int.negSucc 147346046, Int.negSucc 32332389, Int.ofNat 74158459, Int.ofNat 19327305, Int.negSucc 32336467, Int.negSucc 5973406, Int.ofNat 9857617,
    Int.negSucc 4967351, Int.negSucc 6648063, Int.ofNat 2511411, Int.ofNat 2115104, Int.negSucc 4324550, Int.negSucc 2883522, Int.ofNat 4211982, Int.ofNat 4749984,
    Int.negSucc 198784, Int.negSucc 2284726, Int.negSucc 924398, Int.ofNat 315475, Int.ofNat 355196, Int.ofNat 85169, Int.negSucc 79884, Int.negSucc 127002,
    Int.negSucc 4557, Int.ofNat 54655, Int.ofNat 21896, Int.ofNat 5138, Int.negSucc 8817, Int.negSucc 6025, Int.negSucc 555, Int.negSucc 909,
    Int.ofNat 672, Int.negSucc 9, Int.negSucc 23, Int.ofNat 91, Int.negSucc 55, Int.ofNat 27, Int.negSucc 10, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3762005219516, Int.negSucc 7570340979022, Int.ofNat 7069091033478, Int.negSucc 4927369205019, Int.ofNat 1123730696246, Int.ofNat 2836466962477, Int.negSucc 5080876176936, Int.ofNat 4909229409966,
    Int.negSucc 3170433759062, Int.ofNat 1304104580911, Int.negSucc 193574089742, Int.negSucc 147863094696, Int.ofNat 123950641009, Int.negSucc 49466669622, Int.ofNat 15543722905, Int.negSucc 5882447649,
    Int.ofNat 1624438189, Int.ofNat 658006078, Int.negSucc 1244010751, Int.ofNat 747054534, Int.ofNat 176773317, Int.negSucc 648402779, Int.ofNat 279300446, Int.ofNat 201578561,
    Int.negSucc 163911204, Int.negSucc 39186963, Int.ofNat 59140776, Int.ofNat 42853189, Int.negSucc 25157572, Int.negSucc 30451988, Int.ofNat 16361133, Int.ofNat 8003394,
    Int.negSucc 15299399, Int.negSucc 3280374, Int.ofNat 8118511, Int.negSucc 1087945, Int.negSucc 7038053, Int.ofNat 1224473, Int.ofNat 6760790, Int.ofNat 2117883,
    Int.negSucc 2426485, Int.negSucc 1828466, Int.ofNat 6832, Int.ofNat 442223, Int.ofNat 249505, Int.ofNat 4437, Int.negSucc 176659, Int.negSucc 60447,
    Int.ofNat 46491, Int.ofNat 34270, Int.ofNat 21727, Int.negSucc 7180, Int.negSucc 9790, Int.negSucc 1606, Int.negSucc 1953, Int.ofNat 930,
    Int.ofNat 99, Int.negSucc 104, Int.ofNat 181, Int.negSucc 88, Int.ofNat 34, Int.negSucc 8, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1190944336452, Int.negSucc 2581297235419, Int.ofNat 3319778345486, Int.negSucc 4632780463393, Int.ofNat 5910863581319, Int.negSucc 6152140104570, Int.ofNat 4887295038740, Int.negSucc 2696646048820,
    Int.ofNat 702960058560, Int.ofNat 363033833115, Int.negSucc 553636954214, Int.ofNat 350380733267, Int.negSucc 142245391740, Int.ofNat 42341456138, Int.negSucc 11198610484, Int.ofNat 2111273570,
    Int.ofNat 921611394, Int.negSucc 1129244591, Int.ofNat 266015591, Int.ofNat 523453906, Int.negSucc 696223637, Int.ofNat 192262724, Int.ofNat 297114905, Int.negSucc 226352811,
    Int.negSucc 15242111, Int.ofNat 60106569, Int.ofNat 24502525, Int.ofNat 7395891, Int.negSucc 50285538, Int.ofNat 3121575, Int.ofNat 32091278, Int.negSucc 19284072,
    Int.negSucc 16516660, Int.ofNat 14456351, Int.ofNat 4611859, Int.negSucc 10791466, Int.negSucc 2244739, Int.ofNat 7554117, Int.ofNat 4325762, Int.negSucc 1614984,
    Int.negSucc 2492524, Int.negSucc 669399, Int.ofNat 375912, Int.ofNat 439134, Int.ofNat 153472, Int.negSucc 179641, Int.negSucc 136350, Int.ofNat 22580,
    Int.ofNat 37493, Int.ofNat 37282, Int.ofNat 6210, Int.negSucc 14621, Int.negSucc 4057, Int.negSucc 2718, Int.ofNat 261, Int.ofNat 807,
    Int.negSucc 431, Int.ofNat 326, Int.negSucc 68, Int.negSucc 22, Int.ofNat 37, Int.negSucc 23, Int.ofNat 10, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3361605845636, Int.ofNat 6878988506480, Int.negSucc 6916123604523, Int.ofNat 6000361393984, Int.negSucc 3808957028598, Int.ofNat 993190261345, Int.ofNat 1270794072609, Int.negSucc 2194263587965,
    Int.ofNat 1882241712685, Int.negSucc 1049307717884, Int.ofNat 358394988552, Int.negSucc 36307550348, Int.negSucc 31604889942, Int.ofNat 18770355173, Int.negSucc 6592747156, Int.ofNat 2997648478,
    Int.negSucc 1130987504, Int.negSucc 310966560, Int.ofNat 772790746, Int.negSucc 509743006, Int.negSucc 66652562, Int.ofNat 435650761, Int.negSucc 259001205, Int.negSucc 44495324,
    Int.ofNat 119953162, Int.negSucc 29807724, Int.ofNat 30153172, Int.negSucc 36415910, Int.negSucc 32856259, Int.ofNat 54901561, Int.negSucc 9115101, Int.negSucc 38160104,
    Int.ofNat 18581671, Int.ofNat 14319421, Int.negSucc 15208618, Int.negSucc 5438983, Int.ofNat 8189737, Int.ofNat 5080583, Int.negSucc 199427, Int.negSucc 2128579,
    Int.negSucc 1696441, Int.negSucc 104890, Int.ofNat 704753, Int.ofNat 395361, Int.negSucc 181298, Int.negSucc 198265, Int.negSucc 429, Int.ofNat 11959,
    Int.ofNat 49374, Int.ofNat 31423, Int.negSucc 16995, Int.negSucc 7352, Int.negSucc 4809, Int.negSucc 422, Int.ofNat 1622, Int.negSucc 950,
    Int.ofNat 646, Int.negSucc 97, Int.negSucc 89, Int.ofNat 104, Int.negSucc 61, Int.ofNat 26, Int.negSucc 8, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 468827042978, Int.negSucc 864865895479, Int.ofNat 405811111359, Int.ofNat 766971868977, Int.negSucc 2406690455892, Int.ofNat 3657543890090, Int.negSucc 3769175937737, Int.ofNat 2768329501305,
    Int.negSucc 1373266927113, Int.ofNat 325165451200, Int.ofNat 124142471143, Int.negSucc 167142096915, Int.ofNat 87812307737, Int.negSucc 30529343598, Int.ofNat 9204203828, Int.negSucc 2449971129,
    Int.negSucc 222228887, Int.ofNat 716347500, Int.negSucc 194276888, Int.negSucc 340952081, Int.ofNat 492666330, Int.negSucc 175395448, Int.negSucc 167148765, Int.ofNat 219786779,
    Int.negSucc 61660429, Int.negSucc 8470930, Int.ofNat 22455620, Int.negSucc 67245012, Int.ofNat 50205267, Int.ofNat 20521928, Int.negSucc 59517712, Int.ofNat 13039699,
    Int.ofNat 29336899, Int.negSucc 18555426, Int.negSucc 10075165, Int.ofNat 9624569, Int.ofNat 4670428, Int.ofNat 805948, Int.negSucc 424857, Int.negSucc 2687385,
    Int.negSucc 1233274, Int.ofNat 1028550, Int.ofNat 757479, Int.negSucc 203856, Int.negSucc 230114, Int.negSucc 20253, Int.negSucc 29436, Int.ofNat 43765,
    Int.ofNat 61274, Int.negSucc 6425, Int.negSucc 14710, Int.negSucc 7208, Int.negSucc 1077, Int.ofNat 1530, Int.negSucc 743, Int.ofNat 611,
    Int.ofNat 32, Int.negSucc 180, Int.ofNat 138, Int.negSucc 56, Int.ofNat 10, Int.ofNat 3, Int.negSucc 3, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3030363781162, Int.negSucc 6263054558369, Int.ofNat 6455154510233, Int.negSucc 5836475264996, Int.ofNat 4083804245442, Int.negSucc 1745256402261, Int.negSucc 194978355753, Int.ofNat 1093742129259,
    Int.negSucc 1028565201839, Int.ofNat 541437456504, Int.negSucc 127590704116, Int.negSucc 43547635408, Int.ofNat 52441757305, Int.negSucc 21837941196, Int.ofNat 5409623835, Int.negSucc 1934208122,
    Int.ofNat 1032274856, Int.negSucc 6595642, Int.negSucc 482356908, Int.ofNat 382460978, Int.ofNat 33269217, Int.negSucc 313360891, Int.ofNat 256153752, Int.negSucc 2518075,
    Int.negSucc 109790772, Int.ofNat 85363649, Int.negSucc 59761680, Int.ofNat 4456777, Int.ofNat 57059653, Int.negSucc 63781226, Int.negSucc 7305727, Int.ofNat 46549549,
    Int.negSucc 16656992, Int.negSucc 18777225, Int.ofNat 11639773, Int.ofNat 5274674, Int.ofNat 367762, Int.ofNat 1798263, Int.negSucc 2901341, Int.negSucc 2897486,
    Int.ofNat 1134940, Int.ofNat 1310685, Int.negSucc 220299, Int.negSucc 287976, Int.ofNat 2866, Int.negSucc 73421, Int.negSucc 2709, Int.ofNat 99580,
    Int.ofNat 16801, Int.negSucc 25919, Int.negSucc 6848, Int.negSucc 4057, Int.ofNat 964, Int.ofNat 366, Int.negSucc 104, Int.ofNat 623,
    Int.negSucc 468, Int.ofNat 191, Int.ofNat 3, Int.negSucc 61, Int.ofNat 49, Int.negSucc 25, Int.ofNat 9, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2934786772301, Int.ofNat 5977897718737, Int.negSucc 5542933045429, Int.ofNat 3352113673639, Int.ofNat 419034931081, Int.negSucc 3921076910889, Int.ofNat 5266392975694, Int.negSucc 4187876791862,
    Int.ofNat 2005101186494, Int.negSucc 245425608157, Int.negSucc 479728306211, Int.ofNat 463855631808, Int.negSucc 234910014282, Int.ofNat 77963230329, Int.negSucc 19733005431, Int.ofNat 5241580611,
    Int.negSucc 1135685932, Int.negSucc 311562914, Int.ofNat 335367509, Int.ofNat 121926270, Int.negSucc 352976167, Int.ofNat 206920340, Int.ofNat 113261087, Int.negSucc 219282026,
    Int.ofNat 101376455, Int.ofNat 10248706, Int.negSucc 68925104, Int.ofNat 74417020, Int.negSucc 35043985, Int.negSucc 39928946, Int.ofNat 55755519, Int.negSucc 3944353,
    Int.negSucc 31471960, Int.ofNat 11344878, Int.ofNat 9746318, Int.negSucc 1325224, Int.ofNat 2510064, Int.negSucc 1765925, Int.negSucc 4280464, Int.ofNat 572400,
    Int.ofNat 1893432, Int.negSucc 56333, Int.negSucc 373856, Int.ofNat 19206, Int.negSucc 105457, Int.negSucc 63184, Int.ofNat 124221, Int.ofNat 48062,
    Int.negSucc 31370, Int.negSucc 7173, Int.negSucc 6947, Int.negSucc 1975, Int.ofNat 2317, Int.negSucc 351, Int.ofNat 590, Int.negSucc 363,
    Int.ofNat 98, Int.ofNat 77, Int.negSucc 100, Int.ofNat 60, Int.negSucc 23, Int.ofNat 6, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc4_p4 : List (List Int) := [
  [
    Int.ofNat 21681873247, Int.ofNat 32612353890, Int.negSucc 690429056688, Int.ofNat 2434804001577, Int.negSucc 4646314210792, Int.ofNat 5779219418488, Int.negSucc 4866881915414, Int.ofNat 2504428534443,
    Int.negSucc 207836731406, Int.negSucc 964848324211, Int.ofNat 1031545760846, Int.negSucc 621425512728, Int.ofNat 253392188676, Int.negSucc 74233264482, Int.ofNat 17698983025, Int.negSucc 4097473014,
    Int.ofNat 553286123, Int.ofNat 242414476, Int.negSucc 41432923, Int.negSucc 162741280, Int.ofNat 93207166, Int.ofNat 147819875, Int.negSucc 222132477, Int.ofNat 56661958,
    Int.ofNat 93812753, Int.negSucc 122310505, Int.ofNat 56673546, Int.ofNat 18453520, Int.negSucc 71286636, Int.ofNat 49334397, Int.ofNat 19415412, Int.negSucc 45322594,
    Int.ofNat 6642880, Int.ofNat 19644273, Int.negSucc 4080246, Int.negSucc 33982, Int.ofNat 1379693, Int.negSucc 4623276, Int.negSucc 1194186, Int.ofNat 2307084,
    Int.ofNat 597108, Int.negSucc 504369, Int.negSucc 120570, Int.negSucc 43202, Int.negSucc 111607, Int.ofNat 91996, Int.ofNat 102992, Int.negSucc 35436,
    Int.negSucc 7969, Int.negSucc 4092, Int.negSucc 13429, Int.ofNat 7981, Int.negSucc 457, Int.negSucc 874, Int.ofNat 1132, Int.negSucc 834,
    Int.ofNat 454, Int.negSucc 128, Int.negSucc 38, Int.ofNat 70, Int.negSucc 48, Int.ofNat 22, Int.negSucc 8, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1802721827926, Int.negSucc 3745586391864, Int.ofNat 4027611470200, Int.negSucc 4051901908861, Int.ofNat 3348859471934, Int.negSucc 1808497294867, Int.negSucc 55915060845, Int.ofNat 1424666123717,
    Int.negSucc 1823601054972, Int.ofNat 1433058962803, Int.negSucc 792441004847, Int.ofNat 313320393283, Int.negSucc 86857954730, Int.ofNat 16838510702, Int.negSucc 2415725448, Int.negSucc 35498536,
    Int.ofNat 326775195, Int.negSucc 94401300, Int.negSucc 15088640, Int.negSucc 17416138, Int.ofNat 105713626, Int.negSucc 109305155, Int.negSucc 33491252, Int.ofNat 133737716,
    Int.negSucc 105279807, Int.negSucc 198465, Int.ofNat 67702828, Int.negSucc 76256937, Int.ofNat 23269786, Int.ofNat 43583548, Int.negSucc 51582850, Int.negSucc 2732529,
    Int.ofNat 31254802, Int.negSucc 6404515, Int.negSucc 4923995, Int.ofNat 5821206, Int.negSucc 4199708, Int.negSucc 3879545, Int.ofNat 2666174, Int.ofNat 1622454,
    Int.negSucc 698561, Int.negSucc 379259, Int.ofNat 92261, Int.negSucc 146110, Int.ofNat 28615, Int.ofNat 160574, Int.negSucc 43396, Int.ofNat 3220,
    Int.negSucc 659, Int.negSucc 32188, Int.ofNat 17336, Int.negSucc 1739, Int.negSucc 2127, Int.ofNat 3184, Int.negSucc 2587, Int.ofNat 1383,
    Int.negSucc 312, Int.negSucc 193, Int.ofNat 254, Int.negSucc 157, Int.ofNat 66, Int.negSucc 21, Int.ofNat 4, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 761918504485, Int.ofNat 1563049815965, Int.negSucc 1422251578024, Int.ofNat 649635125647, Int.ofNat 787200341360, Int.negSucc 2286237340026, Int.ofNat 3059986700126, Int.negSucc 2792685555788,
    Int.ofNat 1842774511449, Int.negSucc 851741374102, Int.ofNat 230027773369, Int.ofNat 4868657596, Int.negSucc 36309949644, Int.ofNat 18255447023, Int.negSucc 5998528906, Int.ofNat 1784549713,
    Int.negSucc 328625134, Int.negSucc 70874644, Int.ofNat 37465198, Int.ofNat 22202224, Int.negSucc 13274634, Int.negSucc 72145169, Int.ofNat 104921090, Int.negSucc 40107369,
    Int.negSucc 61267458, Int.ofNat 87672369, Int.negSucc 46574732, Int.negSucc 17780883, Int.ofNat 58454770, Int.negSucc 42480386, Int.negSucc 17532704, Int.ofNat 40344589,
    Int.negSucc 4899626, Int.negSucc 11664454, Int.ofNat 9536314, Int.negSucc 2703012, Int.negSucc 6669843, Int.ofNat 2822225, Int.ofNat 2648122, Int.negSucc 836152,
    Int.negSucc 589225, Int.ofNat 153880, Int.negSucc 164909, Int.negSucc 4558, Int.ofNat 189696, Int.negSucc 53054, Int.ofNat 21218, Int.ofNat 9220,
    Int.negSucc 53841, Int.ofNat 21290, Int.ofNat 906, Int.negSucc 3601, Int.ofNat 4607, Int.negSucc 4122, Int.ofNat 2193, Int.negSucc 234,
    Int.negSucc 612, Int.ofNat 568, Int.negSucc 275, Int.ofNat 73, Int.ofNat 1, Int.negSucc 13, Int.ofNat 8, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 943920496027, Int.ofNat 1963290451408, Int.negSucc 2198887890648, Int.ofNat 2533437167390, Int.negSucc 2733144628753, Int.ofNat 2515635103678, Int.negSucc 1823608716495, Int.ofNat 925302964392,
    Int.negSucc 201735270244, Int.negSucc 148844303680, Int.ofNat 193781104852, Int.negSucc 116444297634, Int.ofNat 45687982307, Int.negSucc 12934264242, Int.ofNat 2910203417, Int.negSucc 364257831,
    Int.negSucc 156769355, Int.ofNat 88542557, Int.negSucc 14857520, Int.ofNat 7702806, Int.negSucc 38393184, Int.ofNat 31855956, Int.ofNat 22107056, Int.negSucc 79492748,
    Int.ofNat 62006403, Int.ofNat 2824568, Int.negSucc 52287069, Int.ofNat 53162905, Int.negSucc 17281468, Int.negSucc 33380555, Int.ofNat 42429098, Int.ofNat 1987519,
    Int.negSucc 19473527, Int.ofNat 11318323, Int.ofNat 166946, Int.negSucc 9242425, Int.ofNat 2694969, Int.ofNat 3522282, Int.negSucc 909424, Int.negSucc 600184,
    Int.ofNat 78064, Int.negSucc 270822, Int.ofNat 79633, Int.ofNat 231414, Int.negSucc 133478, Int.ofNat 48602, Int.ofNat 59617, Int.negSucc 95466,
    Int.ofNat 15443, Int.ofNat 15165, Int.negSucc 8297, Int.ofNat 5747, Int.negSucc 5435, Int.ofNat 2782, Int.ofNat 437, Int.negSucc 1665,
    Int.ofNat 1223, Int.negSucc 451, Int.ofNat 15, Int.ofNat 97, Int.negSucc 76, Int.ofNat 37, Int.negSucc 14, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 785017862017, Int.negSucc 1629415041283, Int.ofNat 1673426929800, Int.negSucc 1432059711702, Int.ofNat 780587236493, Int.ofNat 91164779898, Int.negSucc 794947729267, Int.ofNat 1047357627635,
    Int.negSucc 869187050677, Int.ofNat 508558458143, Int.negSucc 206989217737, Int.ofNat 51599769389, Int.negSucc 2948286984, Int.negSucc 3646770346, Int.ofNat 2319551475, Int.negSucc 1024105407,
    Int.ofNat 180224989, Int.ofNat 109789931, Int.negSucc 66650676, Int.negSucc 9233788, Int.ofNat 5869443, Int.ofNat 33635511, Int.negSucc 56416579, Int.ofNat 15489946,
    Int.ofNat 43767349, Int.negSucc 61463892, Int.ofNat 25087149, Int.ofNat 16841886, Int.negSucc 41805948, Int.ofNat 32384112, Int.ofNat 14406854, Int.negSucc 25957736,
    Int.ofNat 9298610, Int.ofNat 4793284, Int.negSucc 11252440, Int.ofNat 2035395, Int.ofNat 4367675, Int.negSucc 1010848, Int.negSucc 381557, Int.negSucc 78034,
    Int.negSucc 584097, Int.ofNat 341904, Int.ofNat 339135, Int.negSucc 352629, Int.ofNat 94496, Int.ofNat 168657, Int.negSucc 162184, Int.negSucc 5467,
    Int.ofNat 41643, Int.negSucc 10917, Int.ofNat 2025, Int.negSucc 5578, Int.ofNat 4321, Int.ofNat 370, Int.negSucc 2569, Int.ofNat 1916,
    Int.negSucc 635, Int.negSucc 60, Int.ofNat 200, Int.negSucc 133, Int.ofNat 57, Int.negSucc 18, Int.ofNat 4, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1127911865397, Int.negSucc 2316851775969, Int.ofNat 2336399962797, Int.negSucc 2033272314908, Int.ofNat 1371948686378, Int.negSucc 636515301282, Int.ofNat 156224708055, Int.negSucc 25456473372,
    Int.ofNat 96873505836, Int.negSucc 175546568785, Int.ofNat 173585735828, Int.negSucc 113922186968, Int.ofNat 51508169658, Int.negSucc 15256605656, Int.ofNat 2689369953, Int.negSucc 636291561,
    Int.ofNat 508402886, Int.negSucc 192427333, Int.negSucc 57688990, Int.ofNat 74721151, Int.negSucc 685360, Int.negSucc 37221524, Int.negSucc 5015068, Int.ofNat 52768448,
    Int.negSucc 45829654, Int.negSucc 10026457, Int.ofNat 44157660, Int.negSucc 35874988, Int.ofNat 10143331, Int.ofNat 28744641, Int.negSucc 27271082, Int.ofNat 1569084,
    Int.ofNat 11456106, Int.negSucc 12063319, Int.negSucc 182226, Int.ofNat 5904554, Int.negSucc 1082704, Int.negSucc 362897, Int.negSucc 118991, Int.negSucc 1056918,
    Int.ofNat 694818, Int.ofNat 563991, Int.negSucc 692888, Int.ofNat 99652, Int.ofNat 362241, Int.negSucc 227915, Int.negSucc 76102, Int.ofNat 90052,
    Int.negSucc 1666, Int.negSucc 17312, Int.negSucc 356, Int.ofNat 6865, Int.negSucc 1490, Int.negSucc 2437, Int.ofNat 2033, Int.negSucc 469,
    Int.negSucc 290, Int.ofNat 309, Int.negSucc 134, Int.ofNat 22, Int.ofNat 11, Int.negSucc 11, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2360777146356, Int.ofNat 4849934256027, Int.negSucc 4621245544836, Int.ofNat 3057779122814, Int.negSucc 286456512272, Int.negSucc 2271015539006, Int.ofNat 3214174921645, Int.negSucc 2414703590526,
    Int.ofNat 903815275821, Int.ofNat 216842757473, Int.negSucc 573486192690, Int.ofNat 438193961965, Int.negSucc 205967078645, Int.ofNat 65543013650, Int.negSucc 15685622340, Int.ofNat 4051591467,
    Int.negSucc 1138521497, Int.negSucc 60050511, Int.ofNat 283555773, Int.negSucc 93980441, Int.negSucc 66197250, Int.ofNat 51114577, Int.ofNat 26263790, Int.negSucc 38379726,
    Int.negSucc 20643446, Int.ofNat 53117072, Int.negSucc 21211950, Int.negSucc 14427541, Int.ofNat 38764850, Int.negSucc 21336665, Int.negSucc 11652760, Int.ofNat 19021733,
    Int.negSucc 10129013, Int.negSucc 5429201, Int.ofNat 8848620, Int.negSucc 486786, Int.negSucc 1773645, Int.ofNat 328572, Int.negSucc 1217489, Int.ofNat 769886,
    Int.ofNat 880650, Int.negSucc 1027201, Int.ofNat 21185, Int.ofNat 624091, Int.negSucc 273076, Int.negSucc 202916, Int.ofNat 156537, Int.ofNat 25611,
    Int.negSucc 53990, Int.ofNat 7797, Int.ofNat 13062, Int.negSucc 5990, Int.negSucc 1711, Int.ofNat 2261, Int.negSucc 383, Int.negSucc 519,
    Int.ofNat 422, Int.negSucc 126, Int.negSucc 24, Int.ofNat 49, Int.negSucc 32, Int.ofNat 14, Int.negSucc 5, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1375961658544, Int.negSucc 2803902366410, Int.ofNat 2347151692122, Int.negSucc 502071025411, Int.negSucc 2324946666801, Int.ofNat 4437399388641, Int.negSucc 4474011753805, Int.ofNat 2696193077724,
    Int.negSucc 555330567407, Int.negSucc 721837463068, Int.ofNat 939367193226, Int.negSucc 614316490449, Int.ofNat 265695142917, Int.negSucc 81098572441, Int.ofNat 19527844492, Int.negSucc 4753579757,
    Int.ofNat 887665100, Int.ofNat 270651546, Int.negSucc 263823270, Int.negSucc 19047503, Int.ofNat 122955104, Int.negSucc 47717246, Int.negSucc 32373296, Int.ofNat 15658756,
    Int.ofNat 29403301, Int.negSucc 10529240, Int.negSucc 20428564, Int.ofNat 34668823, Int.negSucc 12149324, Int.negSucc 22071840, Int.ofNat 23652379, Int.negSucc 5942431,
    Int.negSucc 12438857, Int.ofNat 12993335, Int.ofNat 859000, Int.negSucc 5683335, Int.ofNat 1996827, Int.negSucc 402888, Int.negSucc 306165, Int.ofNat 1300301,
    Int.negSucc 945441, Int.negSucc 281978, Int.ofNat 824365, Int.negSucc 189408, Int.negSucc 374686, Int.ofNat 184661, Int.ofNat 103436, Int.negSucc 108451,
    Int.ofNat 7393, Int.ofNat 32154, Int.negSucc 17842, Int.ofNat 1452, Int.ofNat 2584, Int.negSucc 1489, Int.ofNat 575, Int.negSucc 326,
    Int.ofNat 192, Int.negSucc 55, Int.negSucc 22, Int.ofNat 36, Int.negSucc 23, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc4_p5 : List (List Int) := [
  [
    Int.ofNat 596533555635, Int.negSucc 1275490003306, Int.ofNat 1674878643361, Int.negSucc 2471774746568, Int.ofNat 3177958053507, Int.negSucc 3025200533555, Int.ofNat 1801747497919, Int.negSucc 163205354628,
    Int.negSucc 979542504829, Int.ofNat 1243604421617, Int.negSucc 907335172527, Int.ofNat 456471634768, Int.negSucc 164468639348, Int.ofNat 43668958631, Int.negSucc 9624310994, Int.ofNat 2010775949,
    Int.negSucc 129188260, Int.negSucc 213685112, Int.ofNat 56528457, Int.ofNat 86943526, Int.negSucc 73739993, Int.negSucc 12034775, Int.ofNat 44813587, Int.negSucc 5545902,
    Int.negSucc 3235119, Int.negSucc 8454010, Int.ofNat 14628007, Int.negSucc 1230991, Int.negSucc 22213648, Int.ofNat 18924216, Int.ofNat 657153, Int.negSucc 16708329,
    Int.ofNat 14224138, Int.ofNat 2978942, Int.negSucc 10047747, Int.ofNat 4080975, Int.ofNat 1222748, Int.negSucc 2589042, Int.ofNat 1854042, Int.negSucc 164763,
    Int.negSucc 1025413, Int.ofNat 893949, Int.ofNat 173024, Int.negSucc 639705, Int.ofNat 140452, Int.ofNat 268183, Int.negSucc 190092, Int.negSucc 5559,
    Int.ofNat 67224, Int.negSucc 38277, Int.ofNat 9202, Int.ofNat 491, Int.negSucc 2724, Int.ofNat 3527, Int.negSucc 2962, Int.ofNat 1493,
    Int.negSucc 264, Int.negSucc 254, Int.ofNat 286, Int.negSucc 168, Int.ofNat 70, Int.negSucc 22, Int.ofNat 5, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1587716086783, Int.ofNat 3303339952078, Int.negSucc 3325216698884, Int.ofNat 2565755940079, Int.negSucc 836430689910, Int.negSucc 1218686472385, Int.ofNat 2601829024588, Int.negSucc 2775035285212,
    Int.ofNat 2006972003995, Int.negSucc 1003682701599, Int.ofNat 302941858517, Int.negSucc 10461716345, Int.negSucc 39581583777, Int.ofNat 20851139912, Int.negSucc 6219051825, Int.ofNat 1792905634,
    Int.negSucc 574186638, Int.ofNat 28886090, Int.ofNat 116633884, Int.negSucc 56359031, Int.negSucc 28699351, Int.ofNat 59633408, Int.negSucc 11246362, Int.negSucc 16721321,
    Int.ofNat 7245784, Int.ofNat 1195939, Int.ofNat 2845209, Int.negSucc 14736870, Int.ofNat 8531315, Int.ofNat 7654607, Int.negSucc 16777095, Int.ofNat 10314831,
    Int.ofNat 6852088, Int.negSucc 12794277, Int.ofNat 4115125, Int.ofNat 3802753, Int.negSucc 4834727, Int.ofNat 1807481, Int.ofNat 1259076, Int.negSucc 1946934,
    Int.ofNat 680003, Int.ofNat 838318, Int.negSucc 949901, Int.negSucc 25948, Int.ofNat 526338, Int.negSucc 271419, Int.negSucc 55005, Int.ofNat 119940,
    Int.negSucc 56090, Int.ofNat 12251, Int.negSucc 1169, Int.negSucc 3398, Int.ofNat 7111, Int.negSucc 6612, Int.ofNat 3186, Int.negSucc 277,
    Int.negSucc 811, Int.ofNat 728, Int.negSucc 364, Int.ofNat 118, Int.negSucc 18, Int.negSucc 5, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1014660988822, Int.negSucc 2075799276777, Int.ofNat 1713439807974, Int.negSucc 195364916340, Int.negSucc 2209324101544, Int.ofNat 4136684222027, Int.negSucc 4384635125019, Int.ofNat 3020091748647,
    Int.negSucc 1162234520567, Int.negSucc 116399350868, Int.ofNat 526700633601, Int.negSucc 411157933723, Int.ofNat 192767984554, Int.negSucc 61578408641, Int.ofNat 14938096167, Int.negSucc 3530678513,
    Int.ofNat 731161190, Int.ofNat 110968341, Int.negSucc 161753311, Int.ofNat 9481602, Int.ofNat 76678252, Int.negSucc 32651397, Int.negSucc 31260006, Int.ofNat 30648209,
    Int.negSucc 3627698, Int.negSucc 8297280, Int.ofNat 104272, Int.ofNat 835331, Int.ofNat 7198878, Int.negSucc 10944876, Int.ofNat 4404053, Int.ofNat 9215737,
    Int.negSucc 12719021, Int.ofNat 2347848, Int.ofNat 6578527, Int.negSucc 6301108, Int.ofNat 844066, Int.ofNat 3108349, Int.negSucc 2633572, Int.negSucc 40378,
    Int.ofNat 1760104, Int.negSucc 1141868, Int.negSucc 442666, Int.ofNat 912194, Int.negSucc 310845, Int.negSucc 200919, Int.ofNat 221929, Int.negSucc 69943,
    Int.negSucc 3011, Int.ofNat 7991, Int.negSucc 8196, Int.ofNat 12687, Int.negSucc 10938, Int.ofNat 4079, Int.ofNat 1163, Int.negSucc 2481,
    Int.ofNat 1625, Int.negSucc 576, Int.ofNat 38, Int.ofNat 97, Int.negSucc 77, Int.ofNat 38, Int.negSucc 14, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 76801964284, Int.ofNat 98239908537, Int.ofNat 327253396840, Int.negSucc 1400337869753, Int.ofNat 2679174596582, Int.negSucc 3193894332451, Int.ofNat 2431795555190, Int.negSucc 888380266040,
    Int.negSucc 446949573678, Int.ofNat 983800989747, Int.negSucc 839948117811, Int.ofNat 465947110137, Int.negSucc 181703682536, Int.ofNat 50978744930, Int.negSucc 11053853370, Int.ofNat 2283670238,
    Int.negSucc 384156845, Int.negSucc 91924062, Int.ofNat 104007081, Int.ofNat 3478762, Int.negSucc 43197178, Int.ofNat 1491060, Int.ofNat 25606393, Int.negSucc 11557267,
    Int.negSucc 10608951, Int.ofNat 12171203, Int.negSucc 5543111, Int.ofNat 2055908, Int.negSucc 10311, Int.negSucc 2208067, Int.ofNat 7226671, Int.negSucc 7595508,
    Int.negSucc 639889, Int.ofNat 6990920, Int.negSucc 5378977, Int.negSucc 435705, Int.ofNat 4091786, Int.negSucc 2684761, Int.negSucc 910641, Int.ofNat 2603270,
    Int.negSucc 1152388, Int.negSucc 1057193, Int.ofNat 1383427, Int.negSucc 287836, Int.negSucc 454435, Int.ofNat 375086, Int.negSucc 75252, Int.negSucc 39542,
    Int.ofNat 26705, Int.negSucc 15480, Int.ofNat 21003, Int.negSucc 17921, Int.ofNat 5379, Int.ofNat 4054, Int.negSucc 5764, Int.ofNat 3360,
    Int.negSucc 931, Int.negSucc 180, Int.ofNat 364, Int.negSucc 236, Int.ofNat 105, Int.negSucc 36, Int.ofNat 9, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 49919356657, Int.negSucc 36743216791, Int.negSucc 236034716363, Int.ofNat 736363610520, Int.negSucc 1130987408044, Int.ofNat 963441541671, Int.negSucc 183368464271, Int.negSucc 728651421229,
    Int.ofNat 1217796142495, Int.negSucc 1133438898626, Int.ofNat 733411112667, Int.negSucc 345843003148, Int.ofNat 118931528547, Int.negSucc 29378961922, Int.ofNat 5382946655, Int.negSucc 988431179,
    Int.ofNat 237900127, Int.ofNat 19298024, Int.negSucc 75167646, Int.ofNat 13656588, Int.ofNat 24819685, Int.negSucc 12845972, Int.negSucc 4359180, Int.ofNat 1027999,
    Int.ofNat 6249591, Int.negSucc 6312664, Int.ofNat 918024, Int.ofNat 6019012, Int.negSucc 6806735, Int.ofNat 3797859, Int.negSucc 559670, Int.negSucc 3883719,
    Int.ofNat 5190915, Int.negSucc 1769254, Int.negSucc 2253506, Int.ofNat 3430091, Int.negSucc 1296193, Int.negSucc 1703217, Int.ofNat 2713148, Int.negSucc 806111,
    Int.negSucc 1619079, Int.ofNat 1721084, Int.negSucc 164037, Int.negSucc 765646, Int.ofNat 520876, Int.negSucc 31563, Int.negSucc 110224, Int.ofNat 45114,
    Int.negSucc 9191, Int.ofNat 22309, Int.negSucc 25425, Int.ofNat 8375, Int.ofNat 6845, Int.negSucc 9677, Int.ofNat 5371, Int.negSucc 1121,
    Int.negSucc 663, Int.ofNat 784, Int.negSucc 432, Int.ofNat 157, Int.negSucc 35, Int.ofNat 0, Int.ofNat 3, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 480664671609, Int.ofNat 965752905583, Int.negSucc 884648514332, Int.ofNat 612497983359, Int.negSucc 281146657289, Int.ofNat 170951865545, Int.negSucc 380180086031, Int.ofNat 699828062198,
    Int.negSucc 842701789951, Int.ofNat 717895551711, Int.negSucc 451647944315, Int.ofNat 212093365502, Int.negSucc 73481576637, Int.ofNat 18453003449, Int.negSucc 3645627523, Int.ofNat 904513665,
    Int.negSucc 267763375, Int.negSucc 36317002, Int.ofNat 78527135, Int.negSucc 3656382, Int.negSucc 35764188, Int.ofNat 17021081, Int.ofNat 7449508, Int.negSucc 9246841,
    Int.ofNat 303932, Int.ofNat 2926440, Int.ofNat 2902953, Int.negSucc 6231710, Int.ofNat 2025711, Int.ofNat 2980021, Int.negSucc 5006681, Int.ofNat 2740925,
    Int.ofNat 1759482, Int.negSucc 3704338, Int.ofNat 1807644, Int.ofNat 1214199, Int.negSucc 2545823, Int.ofNat 1867236, Int.ofNat 200559, Int.negSucc 2036466,
    Int.ofNat 1679761, Int.ofNat 119507, Int.negSucc 1060061, Int.ofNat 610315, Int.ofNat 64329, Int.negSucc 212878, Int.ofNat 65533, Int.ofNat 11833,
    Int.ofNat 11565, Int.negSucc 29099, Int.ofNat 11265, Int.ofNat 9605, Int.negSucc 13617, Int.ofNat 6931, Int.negSucc 554, Int.negSucc 1754,
    Int.ofNat 1477, Int.negSucc 654, Int.ofNat 142, Int.ofNat 32, Int.negSucc 49, Int.ofNat 29, Int.negSucc 12, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 249105997022, Int.negSucc 537072352952, Int.ofNat 584749946368, Int.negSucc 523769927780, Int.ofNat 339263981139, Int.negSucc 141475754170, Int.ofNat 44439633708, Int.negSucc 58217315584,
    Int.ofNat 107090434616, Int.negSucc 121878160091, Int.ofNat 93036370160, Int.negSucc 50391078682, Int.ofNat 19870638097, Int.negSucc 6138112058, Int.ofNat 1916646875, Int.negSucc 667794995,
    Int.ofNat 92088480, Int.ofNat 90318614, Int.negSucc 36941739, Int.negSucc 28311357, Int.ofNat 26272380, Int.ofNat 4412618, Int.negSucc 16603612, Int.ofNat 6304740,
    Int.ofNat 4582318, Int.negSucc 2839939, Int.negSucc 2809326, Int.ofNat 1768702, Int.ofNat 2278443, Int.negSucc 3554969, Int.ofNat 828399, Int.ofNat 2971941,
    Int.negSucc 3392573, Int.negSucc 17325, Int.ofNat 3251060, Int.negSucc 2903660, Int.ofNat 395772, Int.ofNat 1656412, Int.negSucc 2274636, Int.ofNat 1155990,
    Int.ofNat 629681, Int.negSucc 1276924, Int.ofNat 571074, Int.ofNat 209393, Int.negSucc 308801, Int.ofNat 69558, Int.ofNat 41299, Int.negSucc 290,
    Int.negSucc 34008, Int.ofNat 14738, Int.ofNat 12529, Int.negSucc 17649, Int.ofNat 8286, Int.ofNat 257, Int.negSucc 2944, Int.ofNat 2147,
    Int.negSucc 822, Int.ofNat 91, Int.ofNat 114, Int.negSucc 102, Int.ofNat 53, Int.negSucc 21, Int.ofNat 7, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 784212627712, Int.negSucc 1576764235120, Int.ofNat 1458705527661, Int.negSucc 996913577594, Int.ofNat 252302691077, Int.ofNat 408890149174, Int.negSucc 651123498148, Int.ofNat 465406502460,
    Int.negSucc 118426065361, Int.negSucc 123728050735, Int.ofNat 180959686470, Int.negSucc 126671756950, Int.ofNat 57620306656, Int.negSucc 17507598005, Int.ofNat 3539714245, Int.negSucc 734698832,
    Int.ofNat 327450960, Int.negSucc 79119448, Int.negSucc 59977019, Int.ofNat 51479649, Int.ofNat 6686289, Int.negSucc 29543019, Int.ofNat 9502684, Int.ofNat 11658201,
    Int.negSucc 9371986, Int.negSucc 2606907, Int.ofNat 5208450, Int.negSucc 148946, Int.negSucc 2931702, Int.ofNat 792412, Int.ofNat 2636218, Int.negSucc 2363148,
    Int.negSucc 1445499, Int.ofNat 4247388, Int.negSucc 2454327, Int.negSucc 1426668, Int.ofNat 3033047, Int.negSucc 1990980, Int.ofNat 79594, Int.ofNat 1254231,
    Int.negSucc 1253621, Int.ofNat 301146, Int.ofNat 421040, Int.negSucc 369903, Int.ofNat 22658, Int.ofNat 102134, Int.negSucc 21171, Int.negSucc 42767,
    Int.ofNat 25233, Int.ofNat 9941, Int.negSucc 18576, Int.ofNat 8646, Int.ofNat 607, Int.negSucc 3099, Int.ofNat 1937, Int.negSucc 541,
    Int.negSucc 63, Int.ofNat 143, Int.negSucc 77, Int.ofNat 23, Int.negSucc 2, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc4_p6 : List (List Int) := [
  [
    Int.negSucc 1595718303608, Int.ofNat 3258995907454, Int.negSucc 2998879557290, Int.ofNat 1707041947429, Int.ofNat 425729203547, Int.negSucc 2235519091862, Int.ofNat 2681700942893, Int.negSucc 1797114664662,
    Int.ofNat 492154598913, Int.ofNat 370556496603, Int.negSucc 572511908419, Int.ofNat 397203395543, Int.negSucc 178467038198, Int.ofNat 55363900975, Int.negSucc 12927637446, Int.ofNat 3120261663,
    Int.negSucc 804881404, Int.negSucc 46388403, Int.ofNat 187680952, Int.negSucc 44079636, Int.negSucc 62040072, Int.ofNat 45175643, Int.ofNat 14979337, Int.negSucc 28121791,
    Int.ofNat 812229, Int.ofNat 14592670, Int.negSucc 6479076, Int.negSucc 4577159, Int.ofNat 5189699, Int.ofNat 661848, Int.negSucc 2793652, Int.negSucc 894417,
    Int.ofNat 4393145, Int.negSucc 2305388, Int.negSucc 2761113, Int.ofNat 4267917, Int.negSucc 1459961, Int.negSucc 1429518, Int.ofNat 1917662, Int.negSucc 810966,
    Int.negSucc 313000, Int.ofNat 635577, Int.negSucc 273143, Int.negSucc 134554, Int.ofNat 188951, Int.negSucc 28530, Int.negSucc 70661, Int.ofNat 49854,
    Int.negSucc 483, Int.negSucc 17203, Int.ofNat 10425, Int.negSucc 1681, Int.negSucc 1305, Int.ofNat 1000, Int.negSucc 312, Int.ofNat 36,
    Int.negSucc 1, Int.ofNat 13, Int.negSucc 15, Int.ofNat 11, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 998230396083, Int.negSucc 2037744182948, Int.ofNat 1687668793026, Int.negSucc 281762435136, Int.negSucc 1827043810417, Int.ofNat 3310576613703, Int.negSucc 3168844238629, Int.ofNat 1696229488806,
    Int.negSucc 63604555448, Int.negSucc 814960316160, Int.ofNat 862672862438, Int.negSucc 529412914275, Int.ofNat 221506416717, Int.negSucc 66136053854, Int.ofNat 15606466080, Int.negSucc 3731646461,
    Int.ofNat 715391696, Int.ofNat 190577716, Int.negSucc 192875733, Int.negSucc 16021312, Int.ofNat 89699230, Int.negSucc 24721665, Int.negSucc 36186012, Int.ofNat 21683510,
    Int.ofNat 13110671, Int.negSucc 15381394, Int.negSucc 1944900, Int.ofNat 10321173, Int.negSucc 4317756, Int.negSucc 2957957, Int.ofNat 2309236, Int.ofNat 2246712,
    Int.negSucc 2467702, Int.negSucc 2145112, Int.ofNat 4531542, Int.negSucc 1480274, Int.negSucc 2369418, Int.ofNat 2569869, Int.negSucc 332127, Int.negSucc 1115369,
    Int.ofNat 842131, Int.ofNat 50994, Int.negSucc 472016, Int.ofNat 281366, Int.ofNat 53822, Int.negSucc 174943, Int.ofNat 101820, Int.negSucc 6367,
    Int.negSucc 29468, Int.ofNat 24441, Int.negSucc 12035, Int.ofNat 3835, Int.ofNat 513, Int.negSucc 2213, Int.ofNat 2040, Int.negSucc 1091,
    Int.ofNat 290, Int.ofNat 72, Int.negSucc 130, Int.ofNat 83, Int.negSucc 36, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 683970536678, Int.negSucc 1427811556956, Int.ofNat 1601129007383, Int.negSucc 1780856273167, Int.ofNat 1699584871134, Int.negSucc 1142809279208, Int.ofNat 238422213742, Int.ofNat 579543119584,
    Int.negSucc 941232045905, Int.ofNat 829398521983, Int.negSucc 503006811822, Int.ofNat 218938287272, Int.negSucc 68503660975, Int.ofNat 15994828373, Int.negSucc 3424016392, Int.ofNat 679987982,
    Int.ofNat 99178484, Int.negSucc 155662356, Int.ofNat 7726194, Int.ofNat 66039171, Int.negSucc 31629127, Int.negSucc 24628862, Int.ofNat 25736974, Int.ofNat 5203985,
    Int.negSucc 13481000, Int.negSucc 387162, Int.ofNat 9472475, Int.negSucc 5140290, Int.negSucc 2831875, Int.ofNat 4320511, Int.negSucc 208026, Int.negSucc 1867732,
    Int.negSucc 824995, Int.ofNat 3177514, Int.negSucc 1129430, Int.negSucc 2305959, Int.ofNat 2475850, Int.ofNat 53816, Int.negSucc 1609785, Int.ofNat 901784,
    Int.ofNat 451402, Int.negSucc 860760, Int.ofNat 341875, Int.ofNat 231445, Int.negSucc 352056, Int.ofNat 164958, Int.ofNat 11550, Int.negSucc 64483,
    Int.ofNat 49352, Int.negSucc 26528, Int.ofNat 10625, Int.ofNat 400, Int.negSucc 6133, Int.ofNat 6305, Int.negSucc 3570, Int.ofNat 971,
    Int.ofNat 284, Int.negSucc 505, Int.ofNat 338, Int.negSucc 155, Int.ofNat 53, Int.negSucc 13, Int.ofNat 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1790148061249, Int.ofNat 3693004699218, Int.negSucc 3514184914826, Int.ofNat 2199006687868, Int.ofNat 196207514301, Int.negSucc 2491561888327, Int.ofNat 3433903284323, Int.negSucc 2797943051696,
    Int.ofNat 1403700699257, Int.negSucc 241823515478, Int.negSucc 266185905170, Int.ofNat 285957375445, Int.negSucc 151075682796, Int.ofNat 51569969859, Int.negSucc 12886552047, Int.ofNat 3190088148,
    Int.negSucc 805021763, Int.negSucc 36007561, Int.ofNat 170820871, Int.negSucc 45806491, Int.negSucc 54032863, Int.ofNat 47571255, Int.ofNat 9023903, Int.negSucc 26194363,
    Int.ofNat 2239665, Int.ofNat 12900332, Int.negSucc 5714436, Int.negSucc 5263016, Int.ofNat 6658119, Int.negSucc 518282, Int.negSucc 3526205, Int.ofNat 1152089,
    Int.ofNat 2393853, Int.negSucc 1540454, Int.negSucc 1712786, Int.ofNat 2164540, Int.ofNat 375802, Int.negSucc 1908699, Int.ofNat 762197, Int.ofNat 981794,
    Int.negSucc 1251021, Int.ofNat 285388, Int.ofNat 540542, Int.negSucc 575052, Int.ofNat 186110, Int.ofNat 90182, Int.negSucc 127321, Int.ofNat 70874,
    Int.negSucc 30185, Int.ofNat 11509, Int.ofNat 2342, Int.negSucc 11367, Int.ofNat 11534, Int.negSucc 6149, Int.ofNat 1093, Int.ofNat 1118,
    Int.negSucc 1230, Int.ofNat 683, Int.negSucc 246, Int.ofNat 48, Int.ofNat 5, Int.negSucc 10, Int.ofNat 5, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1239357837475, Int.negSucc 2519288555574, Int.ofNat 2067402522221, Int.negSucc 302820519737, Int.negSucc 2381993064008, Int.ofNat 4379547463759, Int.negSucc 4400410877559, Int.ofNat 2690597945428,
    Int.negSucc 626306935202, Int.negSucc 622921896230, Int.ofNat 861530872513, Int.negSucc 573353037506, Int.ofNat 250954525708, Int.negSucc 77272892566, Int.ofNat 18411757107, Int.negSucc 4261507410,
    Int.ofNat 803000371, Int.ofNat 177434781, Int.negSucc 197774923, Int.negSucc 4237324, Int.ofNat 86419769, Int.negSucc 28757586, Int.negSucc 35154617, Int.ofNat 25322440,
    Int.ofNat 9596254, Int.negSucc 14763632, Int.negSucc 189291, Int.ofNat 8232005, Int.negSucc 2961808, Int.negSucc 4573771, Int.ofNat 4063716, Int.ofNat 1635576,
    Int.negSucc 3723714, Int.ofNat 594970, Int.ofNat 1955224, Int.negSucc 618877, Int.negSucc 1373457, Int.ofNat 648632, Int.ofNat 1330643, Int.negSucc 1607284,
    Int.ofNat 142541, Int.ofNat 1038909, Int.negSucc 921829, Int.ofNat 181837, Int.ofNat 266075, Int.negSucc 261635, Int.ofNat 113759, Int.negSucc 28661,
    Int.ofNat 983, Int.ofNat 16509, Int.negSucc 27530, Int.ofNat 23006, Int.negSucc 9210, Int.negSucc 1622, Int.ofNat 4951, Int.negSucc 3601,
    Int.ofNat 1442, Int.negSucc 181, Int.negSucc 202, Int.ofNat 190, Int.negSucc 101, Int.ofNat 40, Int.negSucc 12, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 297038733831, Int.negSucc 683283874973, Int.ofNat 1087234957643, Int.negSucc 1862646744408, Int.ofNat 2531756245134, Int.negSucc 2377993541346, Int.ofNat 1237634578387, Int.ofNat 240011463863,
    Int.negSucc 1203935364937, Int.ofNat 1333957377871, Int.negSucc 929404767774, Int.ofNat 457049152303, Int.negSucc 162427232070, Int.ofNat 42421733437, Int.negSucc 8962047914, Int.ofNat 1791807828,
    Int.negSucc 151993461, Int.negSucc 169306034, Int.ofNat 71888591, Int.ofNat 48789255, Int.negSucc 51825001, Int.negSucc 11023155, Int.ofNat 30419750, Int.negSucc 901264,
    Int.negSucc 16371971, Int.ofNat 6864745, Int.ofNat 5132262, Int.negSucc 5295389, Int.negSucc 1532250, Int.ofNat 3538334, Int.ofNat 1360914, Int.negSucc 4799184,
    Int.ofNat 2232870, Int.ofNat 1885288, Int.negSucc 2360928, Int.ofNat 275553, Int.ofNat 269143, Int.ofNat 1062228, Int.negSucc 1343252, Int.negSucc 246951,
    Int.ofNat 1583119, Int.negSucc 1239505, Int.ofNat 80222, Int.ofNat 560375, Int.negSucc 469190, Int.ofNat 173686, Int.negSucc 15790, Int.negSucc 28370,
    Int.ofNat 50677, Int.negSucc 60402, Int.ofNat 42713, Int.negSucc 11471, Int.negSucc 9633, Int.ofNat 13622, Int.negSucc 8320, Int.ofNat 2562,
    Int.ofNat 313, Int.negSucc 910, Int.ofNat 635, Int.negSucc 295, Int.ofNat 103, Int.negSucc 27, Int.ofNat 4, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1492427712561, Int.ofNat 3088921094713, Int.negSucc 2924146677026, Int.ofNat 1699255556010, Int.ofNat 559621487100, Int.negSucc 2766010300363, Int.ofNat 3711988801940, Int.negSucc 3119735589686,
    Int.ofNat 1726624318499, Int.negSucc 496776103396, Int.negSucc 110925202358, Int.ofNat 213714528743, Int.negSucc 125829676914, Int.ofNat 45066683052, Int.negSucc 11559155339, Int.ofNat 2862479653,
    Int.negSucc 709650048, Int.negSucc 26927551, Int.ofNat 148535810, Int.negSucc 47605925, Int.negSucc 41591512, Int.ofNat 40076922, Int.ofNat 10356381, Int.negSucc 26340530,
    Int.ofNat 3671770, Int.ofNat 12016025, Int.negSucc 7684530, Int.negSucc 1446067, Int.ofNat 2900308, Int.ofNat 2441269, Int.negSucc 5082629, Int.ofNat 974800,
    Int.ofNat 4019062, Int.negSucc 4044216, Int.ofNat 789405, Int.ofNat 687472, Int.ofNat 332171, Int.negSucc 615375, Int.negSucc 918937, Int.ofNat 2003950,
    Int.negSucc 1177872, Int.negSucc 361987, Int.ofNat 1005851, Int.negSucc 655657, Int.ofNat 130941, Int.ofNat 95804, Int.negSucc 111913, Int.ofNat 96871,
    Int.negSucc 82156, Int.ofNat 44364, Int.ofNat 1673, Int.negSucc 26038, Int.ofNat 23828, Int.negSucc 10770, Int.ofNat 835, Int.ofNat 2607,
    Int.negSucc 2271, Int.ofNat 1103, Int.negSucc 331, Int.ofNat 30, Int.ofNat 32, Int.negSucc 25, Int.ofNat 11, Int.negSucc 4,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 821821339799, Int.negSucc 1628758552653, Int.ofNat 1146706314184, Int.ofNat 371540610888, Int.negSucc 2469081318976, Int.ofNat 3780456517071, Int.negSucc 3373774934072, Int.ofNat 1668901002469,
    Int.ofNat 76963662499, Int.negSucc 954206833540, Int.ofNat 948863486537, Int.negSucc 566995678421, Int.ofNat 233516131428, Int.negSucc 68991963720, Int.ofNat 15927341339, Int.negSucc 3517774712,
    Int.ofNat 581263317, Int.ofNat 180868612, Int.negSucc 157754330, Int.negSucc 19068114, Int.ofNat 74238488, Int.negSucc 14648844, Int.negSucc 32315264, Int.ofNat 13767393,
    Int.ofNat 15627765, Int.negSucc 15347750, Int.ofNat 508163, Int.ofNat 5808714, Int.negSucc 983015, Int.negSucc 3268833, Int.negSucc 35063, Int.ofNat 5282189,
    Int.negSucc 5113479, Int.ofNat 538191, Int.ofNat 2321056, Int.negSucc 1386037, Int.ofNat 188449, Int.negSucc 997523, Int.ofNat 1787692, Int.negSucc 717140,
    Int.negSucc 970047, Int.ofNat 1434417, Int.negSucc 712049, Int.negSucc 66025, Int.ofNat 321021, Int.negSucc 246131, Int.ofNat 139600, Int.negSucc 70724,
    Int.ofNat 8812, Int.ofNat 39667, Int.negSucc 50984, Int.ofNat 31126, Int.negSucc 6333, Int.negSucc 6505, Int.ofNat 7609, Int.negSucc 4162,
    Int.ofNat 1185, Int.ofNat 116, Int.negSucc 350, Int.ofNat 234, Int.negSucc 105, Int.ofNat 36, Int.negSucc 10, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc4_p7 : List (List Int) := [
  [
    Int.ofNat 631919195139, Int.negSucc 1320792390324, Int.ofNat 1367197009809, Int.negSucc 1147991783591, Int.ofNat 536591128966, Int.ofNat 294016128204, Int.negSucc 966422034297, Int.ofNat 1191212457742,
    Int.negSucc 978399914201, Int.ofNat 576288960096, Int.negSucc 237844633961, Int.ofNat 60235120413, Int.negSucc 3958397804, Int.negSucc 2991634607, Int.ofNat 1219536023, Int.negSucc 452779018,
    Int.ofNat 239837035, Int.negSucc 52987371, Int.negSucc 43479840, Int.ofNat 42672514, Int.negSucc 1356890, Int.negSucc 19409468, Int.ofNat 2547278, Int.ofNat 14313565,
    Int.negSucc 8824378, Int.negSucc 2935971, Int.ofNat 6071462, Int.negSucc 2439058, Int.negSucc 9247, Int.negSucc 2108318, Int.ofNat 4565703, Int.negSucc 2887029,
    Int.negSucc 1255107, Int.ofNat 3297326, Int.negSucc 2141259, Int.ofNat 685530, Int.negSucc 770692, Int.ofNat 935848, Int.ofNat 166630, Int.negSucc 1446707,
    Int.ofNat 1456229, Int.negSucc 466097, Int.negSucc 356152, Int.ofNat 513215, Int.negSucc 312092, Int.ofNat 122927, Int.negSucc 23566, Int.negSucc 37920,
    Int.ofNat 72285, Int.negSucc 64946, Int.ofNat 29595, Int.ofNat 2274, Int.negSucc 14406, Int.ofNat 11589, Int.negSucc 4908, Int.ofNat 566,
    Int.ofNat 837, Int.negSucc 770, Int.ofNat 397, Int.negSucc 145, Int.ofNat 37, Int.negSucc 5, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 404417701134, Int.ofNat 813934941453, Int.negSucc 650290372696, Int.ofNat 65807443974, Int.ofNat 804855658462, Int.negSucc 1444257310787, Int.ofNat 1442521271253, Int.negSucc 883665300064,
    Int.ofNat 212682150995, Int.ofNat 193945529260, Int.negSucc 273759759089, Int.ofNat 182878594681, Int.negSucc 80130676512, Int.ofNat 24675583582, Int.negSucc 5870678528, Int.ofNat 1346101535,
    Int.negSucc 242168496, Int.negSucc 66470266, Int.ofNat 68444116, Int.negSucc 656354, Int.negSucc 26302072, Int.ofNat 7001719, Int.ofNat 12695528, Int.negSucc 6703288,
    Int.negSucc 6768547, Int.ofNat 8913223, Int.negSucc 3437238, Int.ofNat 68865, Int.negSucc 1150911, Int.ofNat 2405728, Int.negSucc 432409, Int.negSucc 2874947,
    Int.ofNat 3849944, Int.negSucc 2058970, Int.ofNat 192884, Int.ofNat 106467, Int.negSucc 44485, Int.ofNat 806484, Int.negSucc 1533230, Int.ofNat 1133823,
    Int.negSucc 45534, Int.negSucc 646427, Int.ofNat 617202, Int.negSucc 284031, Int.ofNat 41044, Int.ofNat 54452, Int.negSucc 85567, Int.ofNat 87820,
    Int.negSucc 59123, Int.ofNat 15657, Int.ofNat 14389, Int.negSucc 20511, Int.ofNat 12483, Int.negSucc 3431, Int.negSucc 1028, Int.ofNat 1718,
    Int.negSucc 1039, Int.ofNat 387, Int.negSucc 75, Int.negSucc 12, Int.ofNat 18, Int.negSucc 9, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 114332460307, Int.ofNat 236076096938, Int.negSucc 259926928083, Int.ofNat 287853141095, Int.negSucc 278458057599, Int.ofNat 194067111174, Int.negSucc 50916097675, Int.negSucc 82560331473,
    Int.ofNat 144940473232, Int.negSucc 130820926666, Int.ofNat 80607004401, Int.negSucc 35764097814, Int.ofNat 11602360167, Int.negSucc 2904407630, Int.ofNat 651783269, Int.negSucc 105876222,
    Int.negSucc 31941807, Int.ofNat 27074503, Int.ofNat 3786843, Int.negSucc 13571424, Int.ofNat 4911726, Int.ofNat 2896538, Int.ofNat 397505, Int.negSucc 6375813,
    Int.ofNat 6077184, Int.negSucc 2041461, Int.negSucc 458121, Int.ofNat 599108, Int.negSucc 595844, Int.ofNat 1855699, Int.negSucc 3184302, Int.ofNat 2865541,
    Int.negSucc 1084533, Int.negSucc 490359, Int.ofNat 916277, Int.negSucc 879512, Int.ofNat 1112801, Int.negSucc 1180168, Int.ofNat 543440, Int.ofNat 362018,
    Int.negSucc 778663, Int.ofNat 585874, Int.negSucc 199204, Int.negSucc 46043, Int.ofNat 120678, Int.negSucc 118933, Int.ofNat 90838, Int.negSucc 45592,
    Int.negSucc 234, Int.ofNat 24952, Int.negSucc 24549, Int.ofNat 12234, Int.negSucc 1666, Int.negSucc 2566, Int.ofNat 2511, Int.negSucc 1263,
    Int.ofNat 360, Int.negSucc 0, Int.negSucc 65, Int.ofNat 43, Int.negSucc 18, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2309157110, Int.ofNat 5975876109, Int.negSucc 10308649505, Int.ofNat 18607201067, Int.negSucc 31488792423, Int.ofNat 46103759873, Int.negSucc 55475222867, Int.ofNat 53475624769,
    Int.negSucc 40700868806, Int.ofNat 24118032288, Int.negSucc 10936570447, Int.ofNat 3743824234, Int.negSucc 990083018, Int.ofNat 222724124, Int.negSucc 35470371, Int.negSucc 7822781,
    Int.ofNat 4557497, Int.ofNat 5519818, Int.negSucc 7739039, Int.ofNat 4449974, Int.negSucc 1726338, Int.ofNat 2290599, Int.negSucc 3428488, Int.ofNat 2098022,
    Int.ofNat 450067, Int.negSucc 1981110, Int.ofNat 2282845, Int.negSucc 2261220, Int.ofNat 2399802, Int.negSucc 2236267, Int.ofNat 1255460, Int.ofNat 179989,
    Int.negSucc 1206163, Int.ofNat 1416379, Int.negSucc 1181470, Int.ofNat 936403, Int.negSucc 578820, Int.negSucc 49633, Int.ofNat 631276, Int.negSucc 756200,
    Int.ofNat 456271, Int.negSucc 81032, Int.negSucc 126809, Int.ofNat 167055, Int.negSucc 133139, Int.ofNat 80667, Int.negSucc 26119, Int.negSucc 16177,
    Int.ofNat 32834, Int.negSucc 26063, Int.ofNat 10763, Int.ofNat 302, Int.negSucc 3932, Int.ofNat 3136, Int.negSucc 1408, Int.ofNat 311,
    Int.ofNat 78, Int.negSucc 117, Int.ofNat 68, Int.negSucc 28, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10185560550, Int.negSucc 20353048652, Int.ofNat 20253713684, Int.negSucc 19926945798, Int.ofNat 19063538798, Int.negSucc 17196291717, Int.ofNat 14022282433, Int.negSucc 9882669101,
    Int.ofNat 5774351906, Int.negSucc 2695266478, Int.ofNat 976833223, Int.negSucc 275917518, Int.ofNat 65465888, Int.negSucc 13135230, Int.ofNat 1637785, Int.negSucc 2420066,
    Int.ofNat 4544519, Int.negSucc 4248769, Int.ofNat 2526886, Int.negSucc 1039983, Int.ofNat 381401, Int.ofNat 123882, Int.negSucc 1195216, Int.ofNat 2374460,
    Int.negSucc 2848042, Int.ofNat 2622030, Int.negSucc 2082310, Int.ofNat 1443287, Int.negSucc 662191, Int.negSucc 298602, Int.ofNat 1160330, Int.negSucc 1558515,
    Int.ofNat 1401930, Int.negSucc 933907, Int.ofNat 437115, Int.ofNat 30084, Int.negSucc 467666, Int.ofNat 710819, Int.negSucc 610025, Int.ofNat 273398,
    Int.ofNat 42273, Int.negSucc 187913, Int.ofNat 187496, Int.negSucc 126731, Int.ofNat 59340, Int.negSucc 3861, Int.negSucc 29946, Int.ofNat 37166,
    Int.negSucc 24969, Int.ofNat 8225, Int.ofNat 2315, Int.negSucc 5019, Int.ofNat 3535, Int.negSucc 1454, Int.ofNat 238, Int.ofNat 155,
    Int.negSucc 166, Int.ofNat 91, Int.negSucc 36, Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2667152989, Int.ofNat 5231751684, Int.negSucc 4924224995, Int.ofNat 4414634981, Int.negSucc 3716180880, Int.ofNat 2870433047, Int.negSucc 1971260576, Int.ofNat 1159722364,
    Int.negSucc 562381953, Int.ofNat 217726671, Int.negSucc 67267932, Int.ofNat 18218742, Int.negSucc 5246835, Int.ofNat 2089933, Int.negSucc 1629172, Int.ofNat 1408077,
    Int.negSucc 591554, Int.negSucc 478493, Int.ofNat 1353927, Int.negSucc 1918031, Int.ofNat 2265855, Int.negSucc 2536993, Int.ofNat 2592933, Int.negSucc 2242195,
    Int.ofNat 1554312, Int.negSucc 746058, Int.negSucc 36979, Int.ofNat 721486, Int.negSucc 1244994, Int.ofNat 1489505, Int.negSucc 1365087, Int.ofNat 932247,
    Int.negSucc 377022, Int.negSucc 113459, Int.ofNat 457734, Int.negSucc 638483, Int.ofNat 616861, Int.negSucc 391971, Int.ofNat 83818, Int.ofNat 143822,
    Int.negSucc 218648, Int.ofNat 180296, Int.negSucc 102453, Int.ofNat 31277, Int.ofNat 17376, Int.negSucc 39572, Int.ofNat 37574, Int.negSucc 21586,
    Int.ofNat 4976, Int.ofNat 4171, Int.negSucc 5739, Int.ofNat 3677, Int.negSucc 1391, Int.ofNat 142, Int.ofNat 227, Int.negSucc 206,
    Int.ofNat 110, Int.negSucc 44, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 414327761, Int.negSucc 802805899, Int.ofNat 728398718, Int.negSucc 613964480, Int.ofNat 474239617, Int.negSucc 328371914, Int.ofNat 198166861, Int.negSucc 100549275,
    Int.ofNat 41582763, Int.negSucc 13593342, Int.ofNat 3555186, Int.negSucc 359892, Int.negSucc 610678, Int.ofNat 1172713, Int.negSucc 1504831, Int.ofNat 1971377,
    Int.negSucc 2302690, Int.ofNat 2485800, Int.negSucc 2451458, Int.ofNat 2216437, Int.negSucc 1859914, Int.ofNat 1329126, Int.negSucc 694664, Int.negSucc 13277,
    Int.ofNat 634249, Int.negSucc 1096853, Int.ofNat 1353030, Int.negSucc 1373058, Int.ofNat 1169482, Int.negSucc 767979, Int.ofNat 275544, Int.ofNat 180017,
    Int.negSucc 492656, Int.ofNat 622493, Int.negSucc 584418, Int.ofNat 412026, Int.negSucc 161746, Int.negSucc 72591, Int.ofNat 204520, Int.negSucc 214911,
    Int.ofNat 149318, Int.negSucc 66710, Int.ofNat 2183, Int.ofNat 34092, Int.negSucc 43858, Int.ofNat 34306, Int.negSucc 16568, Int.ofNat 1492,
    Int.ofNat 5664, Int.negSucc 6044, Int.ofNat 3565, Int.negSucc 1231, Int.ofNat 31, Int.ofNat 288, Int.negSucc 237, Int.ofNat 123,
    Int.negSucc 49, Int.ofNat 15, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 46405502, Int.ofNat 88817903, Int.negSucc 78018906, Int.ofNat 61958391, Int.negSucc 44032679, Int.ofNat 26905800, Int.negSucc 13633079, Int.ofNat 4817869,
    Int.negSucc 459848, Int.negSucc 1505342, Int.ofNat 2011083, Int.negSucc 2340129, Int.ofNat 2294737, Int.negSucc 2344054, Int.ofNat 2174128, Int.negSucc 2011560,
    Int.ofNat 1680508, Int.negSucc 1266261, Int.ofNat 799805, Int.negSucc 255602, Int.negSucc 224574, Int.ofNat 717875, Int.negSucc 1056896, Int.ofNat 1284621,
    Int.negSucc 1308408, Int.ofNat 1170560, Int.negSucc 885533, Int.ofNat 501643, Int.negSucc 92735, Int.negSucc 271918, Int.ofNat 516641, Int.negSucc 608101,
    Int.ofNat 551663, Int.negSucc 389100, Int.ofNat 176304, Int.ofNat 28578, Int.negSucc 170472, Int.ofNat 217564, Int.negSucc 180876, Int.ofNat 103253,
    Int.negSucc 27823, Int.negSucc 22466, Int.ofNat 43947, Int.negSucc 42675, Int.ofNat 28196, Int.negSucc 10777, Int.negSucc 1732, Int.ofNat 6635,
    Int.negSucc 5935, Int.ofNat 3232, Int.negSucc 996, Int.negSucc 83, Int.ofNat 336, Int.negSucc 255, Int.ofNat 130, Int.negSucc 51,
    Int.ofNat 16, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc4_p8 : List (List Int) := [
  [
    Int.ofNat 3119857, Int.negSucc 5748163, Int.ofNat 4645519, Int.negSucc 2954917, Int.ofNat 1296429, Int.ofNat 210863, Int.negSucc 1158967, Int.ofNat 1698764,
    Int.negSucc 1818159, Int.ofNat 1774157, Int.negSucc 1605750, Int.ofNat 1381147, Int.negSucc 1117415, Int.ofNat 791736, Int.negSucc 463945, Int.ofNat 79793,
    Int.ofNat 266341, Int.negSucc 622960, Int.ofNat 892286, Int.negSucc 1111030, Int.ofNat 1204855, Int.negSucc 1203487, Int.ofNat 1068168, Int.negSucc 841730,
    Int.ofNat 531288, Int.negSucc 199087, Int.negSucc 123386, Int.ofNat 376781, Int.negSucc 534056, Int.ofNat 570487, Int.negSucc 496862, Int.ofNat 342821,
    Int.negSucc 154608, Int.negSucc 21020, Int.ofNat 147303, Int.negSucc 203270, Int.ofNat 189089, Int.negSucc 127621, Int.ofNat 53178, Int.ofNat 6275,
    Int.negSucc 38823, Int.ofNat 46262, Int.negSucc 36938, Int.ofNat 20480, Int.negSucc 5099, Int.negSucc 4292, Int.ofNat 7004, Int.negSucc 5461,
    Int.ofNat 2738, Int.negSucc 719, Int.negSucc 191, Int.ofNat 366, Int.negSucc 261, Int.ofNat 131, Int.negSucc 51, Int.ofNat 16,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 141023, Int.negSucc 234715, Int.ofNat 377862, Int.negSucc 376026, Int.ofNat 517934, Int.negSucc 426000, Int.ofNat 469104, Int.negSucc 243324,
    Int.ofNat 203997, Int.ofNat 95240, Int.negSucc 170578, Int.ofNat 482842, Int.negSucc 572519, Int.ofNat 839462, Int.negSucc 916835, Int.ofNat 1074797,
    Int.negSucc 1098466, Int.ofNat 1097424, Int.negSucc 1025668, Int.ofNat 860867, Int.negSucc 681158, Int.ofNat 410062, Int.negSucc 166370, Int.negSucc 101091,
    Int.ofNat 307893, Int.negSucc 457139, Int.ofNat 526746, Int.negSucc 504920, Int.ofNat 415333, Int.negSucc 270069, Int.ofNat 109589, Int.ofNat 36440,
    Int.negSucc 140183, Int.ofNat 188394, Int.negSucc 181914, Int.ofNat 134645, Int.negSucc 69335, Int.ofNat 9372, Int.ofNat 30068, Int.negSucc 45465,
    Int.ofNat 42003, Int.negSucc 28306, Int.ofNat 12501, Int.negSucc 273, Int.negSucc 5940, Int.ofNat 6788, Int.negSucc 4711, Int.ofNat 2154,
    Int.negSucc 434, Int.negSucc 281, Int.ofNat 377, Int.negSucc 254, Int.ofNat 126, Int.negSucc 49, Int.ofNat 15, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 307689, Int.negSucc 764285, Int.ofNat 631385, Int.negSucc 798077, Int.ofNat 686554, Int.negSucc 872195, Int.ofNat 782136, Int.negSucc 971013,
    Int.ofNat 891029, Int.negSucc 1052836, Int.ofNat 969096, Int.negSucc 1069225, Int.ofNat 968984, Int.negSucc 976073, Int.ofNat 849237, Int.negSucc 748452,
    Int.ofNat 593166, Int.negSucc 401551, Int.ofNat 232123, Int.negSucc 4834, Int.negSucc 144569, Int.ofNat 328284, Int.negSucc 411482, Int.ofNat 483661,
    Int.negSucc 467336, Int.ofNat 412793, Int.negSucc 307719, Int.ofNat 178949, Int.negSucc 48415, Int.negSucc 64948, Int.ofNat 141982, Int.negSucc 175895,
    Int.ofNat 167834, Int.negSucc 128314, Int.ofNat 73045, Int.negSucc 18800, Int.negSucc 21334, Int.ofNat 41507, Int.negSucc 43381, Int.ofNat 33313,
    Int.negSucc 18701, Int.ofNat 5425, Int.ofNat 3229, Int.negSucc 6620, Int.ofNat 6089, Int.negSucc 3800, Int.ofNat 1552, Int.negSucc 174,
    Int.negSucc 344, Int.ofNat 370, Int.negSucc 238, Int.ofNat 116, Int.negSucc 45, Int.ofNat 14, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 415211, Int.ofNat 897557, Int.negSucc 825492, Int.ofNat 879506, Int.negSucc 807457, Int.ofNat 837569, Int.negSucc 765906, Int.ofNat 759973,
    Int.negSucc 684765, Int.ofNat 633197, Int.negSucc 548690, Int.ofNat 449525, Int.negSucc 351875, Int.ofNat 215322, Int.negSucc 107734, Int.negSucc 41760,
    Int.ofNat 144486, Int.negSucc 271662, Int.ofNat 343594, Int.negSucc 413120, Int.ofNat 426910, Int.negSucc 419155, Int.ofNat 363926, Int.negSucc 288647,
    Int.ofNat 185480, Int.negSucc 83096, Int.negSucc 18625, Int.ofNat 94990, Int.negSucc 146177, Int.ofNat 162263, Int.negSucc 149265, Int.ofNat 113413,
    Int.negSucc 66500, Int.ofNat 20163, Int.ofNat 16012, Int.negSucc 36752, Int.ofNat 41858, Int.negSucc 35259, Int.ofNat 22778, Int.negSucc 9834,
    Int.ofNat 22, Int.ofNat 5257, Int.negSucc 6446, Int.ofNat 5069, Int.negSucc 2847, Int.ofNat 996, Int.ofNat 37, Int.negSucc 377,
    Int.ofNat 347, Int.negSucc 214, Int.ofNat 102, Int.negSucc 40, Int.ofNat 12, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 134913, Int.negSucc 213153, Int.ofNat 254353, Int.negSucc 178159, Int.ofNat 207690, Int.negSucc 109578, Int.ofNat 129824, Int.negSucc 11502,
    Int.ofNat 23268, Int.ofNat 106960, Int.negSucc 103487, Int.ofNat 229554, Int.negSucc 232803, Int.ofNat 332692, Int.negSucc 337329, Int.ofNat 389079,
    Int.negSucc 385040, Int.ofNat 376096, Int.negSucc 351553, Int.ofNat 287454, Int.negSucc 236652, Int.ofNat 142940, Int.negSucc 75111, Int.negSucc 11485,
    Int.ofNat 71226, Int.negSucc 119555, Int.ofNat 144219, Int.negSucc 143957, Int.ofNat 126339, Int.negSucc 92298, Int.ofNat 53089, Int.negSucc 14942,
    Int.negSucc 14994, Int.ofNat 33115, Int.negSucc 38859, Int.ofNat 34586, Int.negSucc 24414, Int.ofNat 12718, Int.negSucc 2863, Int.negSucc 3412,
    Int.ofNat 5941, Int.negSucc 5648, Int.ofNat 3907, Int.negSucc 1955, Int.ofNat 529, Int.ofNat 190, Int.negSucc 380, Int.ofNat 312,
    Int.negSucc 185, Int.ofNat 87, Int.negSucc 33, Int.ofNat 10, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 98801, Int.negSucc 289627, Int.ofNat 206227, Int.negSucc 303851, Int.ofNat 230433, Int.negSucc 328312, Int.ofNat 265040, Int.negSucc 355064,
    Int.ofNat 301086, Int.negSucc 372682, Int.ofNat 326077, Int.negSucc 367916, Int.ofNat 325730, Int.negSucc 329129, Int.ofNat 287962, Int.negSucc 251396,
    Int.ofNat 208931, Int.negSucc 141715, Int.ofNat 98991, Int.negSucc 21216, Int.negSucc 15701, Int.ofNat 79133, Int.negSucc 100412, Int.ofNat 130488,
    Int.negSucc 128198, Int.ofNat 121584, Int.negSucc 97313, Int.ofNat 68023, Int.negSucc 35469, Int.ofNat 5767, Int.ofNat 17149, Int.negSucc 31003,
    Int.ofNat 35473, Int.negSucc 32148, Int.ofNat 23850, Int.negSucc 13790, Int.ofNat 4702, Int.ofNat 1729, Int.negSucc 5009, Int.ofNat 5604,
    Int.negSucc 4503, Int.ofNat 2768, Int.negSucc 1197, Int.ofNat 174, Int.ofNat 281, Int.negSucc 358, Int.ofNat 269, Int.negSucc 154,
    Int.ofNat 71, Int.negSucc 27, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 128628, Int.ofNat 293347, Int.negSucc 256356, Int.ofNat 287020, Int.negSucc 252436, Int.ofNat 272518, Int.negSucc 242077, Int.ofNat 246739,
    Int.negSucc 220438, Int.ofNat 206556, Int.negSucc 182839, Int.ofNat 150616, Int.negSucc 127193, Int.ofNat 81384, Int.negSucc 56827, Int.ofNat 6662,
    Int.ofNat 17659, Int.negSucc 60578, Int.ofNat 79564, Int.negSucc 105133, Int.ofNat 111672, Int.negSucc 115391, Int.ofNat 105095, Int.negSucc 90220,
    Int.ofNat 66348, Int.negSucc 42698, Int.ofNat 16298, Int.ofNat 4065, Int.negSucc 20873, Int.ofNat 29516, Int.negSucc 32024, Int.ofNat 28639,
    Int.negSucc 21648, Int.ofNat 13205, Int.negSucc 5328, Int.negSucc 613, Int.ofNat 4059, Int.negSucc 5184, Int.ofNat 4646, Int.negSucc 3269,
    Int.ofNat 1773, Int.negSucc 610, Int.negSucc 63, Int.ofNat 318, Int.negSucc 319, Int.ofNat 222, Int.negSucc 123, Int.ofNat 56,
    Int.negSucc 21, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 51782, Int.negSucc 75253, Int.ofNat 99025, Int.negSucc 64947, Int.ofNat 85308, Int.negSucc 44857, Int.ofNat 62337, Int.negSucc 16364,
    Int.ofNat 30693, Int.ofNat 17771, Int.negSucc 7465, Int.ofNat 53020, Int.negSucc 47523, Int.ofNat 83224, Int.negSucc 82195, Int.ofNat 101642,
    Int.negSucc 102735, Int.ofNat 102927, Int.negSucc 102030, Int.ofNat 85534, Int.negSucc 78815, Int.ofNat 53508, Int.negSucc 40533, Int.ofNat 16357,
    Int.negSucc 1669, Int.negSucc 13839, Int.ofNat 23301, Int.negSucc 27790, Int.ofNat 28273, Int.negSucc 24337, Int.ofNat 18385, Int.negSucc 11369,
    Int.ofNat 4866, Int.ofNat 199, Int.negSucc 3352, Int.ofNat 4635, Int.negSucc 4466, Int.ofNat 3441, Int.negSucc 2141, Int.ofNat 990,
    Int.negSucc 202, Int.negSucc 199, Int.ofNat 312, Int.negSucc 268, Int.ofNat 176, Int.negSucc 95, Int.ofNat 43, Int.negSucc 16,
    Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc4_p9 : List (List Int) := [
  [
    Int.ofNat 12734, Int.negSucc 70143, Int.ofNat 28589, Int.negSucc 74616, Int.ofNat 37514, Int.negSucc 82467, Int.ofNat 50863, Int.negSucc 91539,
    Int.ofNat 66177, Int.negSucc 98781, Int.ofNat 79899, Int.negSucc 100701, Int.ofNat 87749, Int.negSucc 94229, Int.ofNat 85725, Int.negSucc 77888,
    Int.ofNat 71712, Int.negSucc 52919, Int.ofNat 47167, Int.negSucc 23716, Int.ofNat 17800, Int.ofNat 3047, Int.negSucc 7890, Int.ofNat 20748,
    Int.negSucc 22356, Int.ofNat 25827, Int.negSucc 23151, Int.ofNat 19842, Int.negSucc 14357, Int.ofNat 8810, Int.negSucc 3632, Int.negSucc 381,
    Int.ofNat 2966, Int.negSucc 4119, Int.ofNat 4110, Int.negSucc 3352, Int.ofNat 2276, Int.negSucc 1233, Int.ofNat 435, Int.ofNat 47,
    Int.negSucc 254, Int.ofNat 278, Int.negSucc 215, Int.ofNat 134, Int.negSucc 70, Int.ofNat 31, Int.negSucc 11, Int.ofNat 3,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29617, Int.ofNat 80762, Int.negSucc 59786, Int.ofNat 79843, Int.negSucc 61091, Int.ofNat 77483, Int.negSucc 62130, Int.ofNat 72784,
    Int.negSucc 61353, Int.ofNat 64771, Int.negSucc 56996, Int.ofNat 52817, Int.negSucc 47681, Int.ofNat 37119, Int.negSucc 33211, Int.ofNat 19048,
    Int.negSucc 15269, Int.ofNat 1173, Int.ofNat 2516, Int.negSucc 13220, Int.ofNat 15645, Int.negSucc 21156, Int.ofNat 20809, Int.negSucc 21302,
    Int.ofNat 17835, Int.negSucc 15011, Int.ofNat 9963, Int.negSucc 6150, Int.ofNat 1918, Int.ofNat 854, Int.negSucc 2849, Int.ofNat 3683,
    Int.negSucc 3681, Int.ofNat 3088, Int.negSucc 2213, Int.ofNat 1319, Int.negSucc 583, Int.ofNat 87, Int.ofNat 173, Int.negSucc 254,
    Int.ofNat 230, Int.negSucc 164, Int.ofNat 98, Int.negSucc 50, Int.ofNat 22, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19024, Int.negSucc 32307, Int.ofNat 37181, Int.negSucc 29924, Int.ofNat 34495, Int.negSucc 25225, Int.ofNat 29786, Int.negSucc 18425,
    Int.ofNat 22883, Int.negSucc 10011, Int.ofNat 13881, Int.negSucc 841, Int.ofNat 3425, Int.ofNat 7871, Int.negSucc 7098, Int.ofNat 14734,
    Int.negSucc 15662, Int.ofNat 18528, Int.negSucc 20169, Int.ofNat 18599, Int.negSucc 19449, Int.ofNat 15157, Int.negSucc 14160, Int.ofNat 9372,
    Int.negSucc 6809, Int.ofNat 3158, Int.negSucc 495, Int.negSucc 1447, Int.ofNat 2843, Int.negSucc 3273, Int.ofNat 3233, Int.negSucc 2717,
    Int.ofNat 2007, Int.negSucc 1267, Int.ofNat 632, Int.negSucc 173, Int.negSucc 98, Int.ofNat 213, Int.negSucc 222, Int.ofNat 178,
    Int.negSucc 119, Int.ofNat 69, Int.negSucc 34, Int.ofNat 15, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5455, Int.negSucc 5737, Int.negSucc 9920, Int.negSucc 7209, Int.negSucc 7020, Int.negSucc 9898, Int.negSucc 2453, Int.negSucc 13297,
    Int.ofNat 3294, Int.negSucc 16677, Int.ofNat 9431, Int.negSucc 19187, Int.ofNat 14858, Int.negSucc 20032, Int.ofNat 18344, Int.negSucc 18721,
    Int.ofNat 18878, Int.negSucc 15284, Int.ofNat 16150, Int.negSucc 10355, Int.ofNat 10911, Int.negSucc 5037, Int.ofNat 4873, Int.negSucc 551,
    Int.ofNat 2, Int.ofNat 2196, Int.negSucc 2492, Int.ofNat 2976, Int.negSucc 2712, Int.ofNat 2303, Int.negSucc 1709, Int.ofNat 1114,
    Int.negSucc 593, Int.ofNat 201, Int.ofNat 47, Int.negSucc 171, Int.ofNat 201, Int.negSucc 177, Int.ofNat 130, Int.negSucc 83,
    Int.ofNat 46, Int.negSucc 23, Int.ofNat 9, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1575, Int.ofNat 16081, Int.negSucc 3695, Int.ofNat 16400, Int.negSucc 5240, Int.ofNat 16862, Int.negSucc 7513, Int.ofNat 17151,
    Int.negSucc 10048, Int.ofNat 16879, Int.negSucc 12210, Int.ofNat 15696, Int.negSucc 13299, Int.ofNat 13419, Int.negSucc 12755, Int.ofNat 10142,
    Int.negSucc 10430, Int.ofNat 6270, Int.negSucc 6778, Int.ofNat 2454, Int.negSucc 2803, Int.negSucc 591, Int.ofNat 342, Int.negSucc 2328,
    Int.ofNat 1941, Int.negSucc 2643, Int.ofNat 2048, Int.negSucc 1939, Int.ofNat 1319, Int.negSucc 929, Int.ofNat 488, Int.negSucc 183,
    Int.negSucc 26, Int.ofNat 138, Int.negSucc 176, Int.ofNat 165, Int.negSucc 130, Int.ofNat 90, Int.negSucc 55, Int.ofNat 30,
    Int.negSucc 14, Int.ofNat 6, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3036, Int.negSucc 10837, Int.ofNat 6189, Int.negSucc 10604, Int.ofNat 6495, Int.negSucc 10088, Int.ofNat 6852, Int.negSucc 9215,
    Int.ofNat 7048, Int.negSucc 7926, Int.ofNat 6830, Int.negSucc 6231, Int.ofNat 5990, Int.negSucc 4241, Int.ofNat 4468, Int.negSucc 2171,
    Int.ofNat 2459, Int.negSucc 294, Int.ofNat 415, Int.ofNat 1122, Int.negSucc 1114, Int.ofNat 1889, Int.negSucc 1764, Int.ofNat 1954,
    Int.negSucc 1574, Int.ofNat 1459, Int.negSucc 948, Int.ofNat 735, Int.negSucc 335, Int.ofNat 151, Int.ofNat 33, Int.negSucc 117,
    Int.ofNat 153, Int.negSucc 148, Int.ofNat 123, Int.negSucc 90, Int.ofNat 59, Int.negSucc 35, Int.ofNat 18, Int.negSucc 9,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2234, Int.ofNat 3506, Int.negSucc 4374, Int.ofNat 3212, Int.negSucc 4082, Int.ofNat 2645, Int.negSucc 3572, Int.ofNat 1854,
    Int.negSucc 2827, Int.ofNat 921, Int.negSucc 1857, Int.negSucc 30, Int.negSucc 727, Int.negSucc 862, Int.ofNat 418, Int.negSucc 1446,
    Int.ofNat 1368, Int.negSucc 1709, Int.ofNat 1904, Int.negSucc 1655, Int.ofNat 1907, Int.negSucc 1354, Int.ofNat 1452, Int.negSucc 912,
    Int.ofNat 802, Int.negSucc 450, Int.ofNat 252, Int.negSucc 86, Int.negSucc 48, Int.ofNat 101, Int.negSucc 134, Int.ofNat 129,
    Int.negSucc 111, Int.ofNat 84, Int.negSucc 59, Int.ofNat 37, Int.negSucc 21, Int.ofNat 11, Int.negSucc 5, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1196, Int.ofNat 544, Int.ofNat 2257, Int.ofNat 724, Int.ofNat 1859, Int.ofNat 1048, Int.ofNat 1228, Int.ofNat 1447,
    Int.ofNat 425, Int.ofNat 1826, Int.negSucc 450, Int.ofNat 2086, Int.negSucc 1261, Int.ofNat 2146, Int.negSucc 1850, Int.ofNat 1973,
    Int.negSucc 2084, Int.ofNat 1599, Int.negSucc 1917, Int.ofNat 1112, Int.negSucc 1431, Int.ofNat 624, Int.negSucc 818, Int.ofNat 233,
    Int.negSucc 296, Int.negSucc 10, Int.ofNat 7, Int.negSucc 111, Int.ofNat 107, Int.negSucc 114, Int.ofNat 95, Int.negSucc 75,
    Int.ofNat 54, Int.negSucc 36, Int.ofNat 22, Int.negSucc 12, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHB_ccc4_M : List (List Int) := st_LHB_ccc4_p0 ++ st_LHB_ccc4_p1 ++ st_LHB_ccc4_p2 ++ st_LHB_ccc4_p3 ++ st_LHB_ccc4_p4 ++ st_LHB_ccc4_p5 ++ st_LHB_ccc4_p6 ++ st_LHB_ccc4_p7 ++ st_LHB_ccc4_p8 ++ st_LHB_ccc4_p9
def st_LHB_ccc4 : List (List Int) × Nat := (st_LHB_ccc4_M, 963124514963932271)
private def c2_LHB_4_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 3041134675000476034, Int.negSucc 4580159358988640786, Int.ofNat 1142682005292215984, Int.ofNat 1945213678552302062, Int.negSucc 3037595345214999723, Int.ofNat 2183324276498510289, Int.negSucc 629264224853971307, Int.negSucc 438960617647149278,
    Int.ofNat 671011026451484265, Int.negSucc 404702261157374489, Int.ofNat 93624536022639995, Int.ofNat 55252636457117070, Int.negSucc 68322240736553237, Int.ofNat 36890035855367439, Int.negSucc 12672468924546177, Int.ofNat 3056497152933352,
    Int.negSucc 648718888159949, Int.ofNat 164530641307179, Int.negSucc 23662928808724, Int.negSucc 16391190972710, Int.ofNat 10292431423188, Int.ofNat 2306294705741, Int.negSucc 4350957713955, Int.ofNat 441468365628,
    Int.ofNat 1982674522075, Int.negSucc 433764437125, Int.negSucc 663784720087, Int.ofNat 698438999221, Int.ofNat 52346467846, Int.negSucc 447827341374, Int.ofNat 133390909019, Int.negSucc 123039614775,
    Int.negSucc 223220468986, Int.ofNat 31230913254, Int.negSucc 133627069203, Int.ofNat 16261948158, Int.ofNat 197516086072, Int.negSucc 38623067666, Int.ofNat 66907687111, Int.ofNat 285529799365,
    Int.negSucc 29325038973, Int.negSucc 238806672671, Int.negSucc 418640686, Int.ofNat 27500503747, Int.negSucc 199736454590, Int.negSucc 121761967000, Int.ofNat 203391508218, Int.ofNat 279221119304,
    Int.ofNat 43343141767, Int.negSucc 155715727227, Int.negSucc 140406574074, Int.negSucc 28438982339, Int.ofNat 39011550314, Int.ofNat 38699771613, Int.ofNat 14985653242, Int.ofNat 177071756,
    Int.negSucc 3076174613, Int.negSucc 1721974692, Int.negSucc 434939062, Int.negSucc 49176542, Int.negSucc 33812289, Int.negSucc 66396168, Int.negSucc 55661595, Int.negSucc 32319443,
    Int.negSucc 14292267, Int.negSucc 5184487, Int.negSucc 1592984, Int.negSucc 420923, Int.negSucc 97776, Int.negSucc 19893, Int.negSucc 3618, Int.negSucc 581,
    Int.negSucc 83, Int.negSucc 10, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1540734962421822141, Int.ofNat 1146102562159530765, Int.ofNat 3073402534291707545, Int.negSucc 6272644961459688354, Int.ofNat 6306093208362227172, Int.negSucc 3688123219619760110, Int.ofNat 602411358777867495, Int.ofNat 1167019859034628858,
    Int.negSucc 1342113486613244112, Int.ofNat 714630291929206812, Int.negSucc 117514179112324318, Int.negSucc 133419854695840767, Int.ofNat 134694297661286829, Int.negSucc 67395292763531774, Int.ofNat 21676158184435400, Int.negSucc 4880933971930153,
    Int.ofNat 1014836899208536, Int.negSucc 271256467039652, Int.ofNat 31306053926213, Int.ofNat 35513466553184, Int.negSucc 18528779940649, Int.negSucc 6060151888660, Int.ofNat 9860713841158, Int.negSucc 389807733156,
    Int.negSucc 3394502673044, Int.ofNat 1740657610603, Int.ofNat 1027151605733, Int.negSucc 499639155478, Int.negSucc 345133683087, Int.ofNat 198226011400, Int.ofNat 101003637461, Int.negSucc 791529382061,
    Int.negSucc 154683839609, Int.ofNat 290693660762, Int.negSucc 524248479512, Int.negSucc 16025421770, Int.ofNat 564024398997, Int.negSucc 106719551106, Int.ofNat 64928547514, Int.ofNat 600791973905,
    Int.negSucc 42847948518, Int.negSucc 491556586790, Int.negSucc 7794252625, Int.ofNat 64222102504, Int.negSucc 400854608698, Int.negSucc 245827938536, Int.ofNat 416384567657, Int.ofNat 555334071398,
    Int.ofNat 81069589058, Int.negSucc 311530354891, Int.negSucc 280925626950, Int.negSucc 54469868419, Int.ofNat 78671496109, Int.ofNat 76838325624, Int.ofNat 29949570413, Int.ofNat 2799599,
    Int.negSucc 6118433959, Int.negSucc 3402999358, Int.negSucc 886430824, Int.negSucc 73215653, Int.negSucc 78512571, Int.negSucc 128891683, Int.negSucc 112252588, Int.negSucc 64051959,
    Int.negSucc 28399378, Int.negSucc 10279929, Int.negSucc 3143958, Int.negSucc 833045, Int.negSucc 191965, Int.negSucc 39267, Int.negSucc 7068, Int.negSucc 1143,
    Int.negSucc 163, Int.negSucc 21, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 6689091279781400504, Int.ofNat 13028600889710894255, Int.negSucc 11658756550575729998, Int.ofNat 8832406040156427680, Int.negSucc 4901985118483139437, Int.ofNat 1121843365018865341, Int.ofNat 1233947541225406895, Int.negSucc 1805006977207603465,
    Int.ofNat 1220360072004169321, Int.negSucc 408963233885912519, Int.negSucc 74351936802627836, Int.ofNat 185806228102016755, Int.negSucc 122579954384096702, Int.ofNat 47831162281679727, Int.negSucc 11580952492801539, Int.ofNat 1754984796318293,
    Int.negSucc 359732274255314, Int.ofNat 139815776186882, Int.ofNat 6862116368409, Int.negSucc 41602402376870, Int.ofNat 14557752434348, Int.ofNat 8710959213287, Int.negSucc 8016899928309, Int.negSucc 820441420937,
    Int.ofNat 4215823889693, Int.negSucc 302079792575, Int.negSucc 1586992532669, Int.ofNat 1242180481646, Int.ofNat 236416614797, Int.negSucc 870475863480, Int.ofNat 179145610034, Int.negSucc 239568010136,
    Int.negSucc 388443905799, Int.ofNat 34634066527, Int.negSucc 284415910020, Int.ofNat 75788451930, Int.ofNat 393042776948, Int.negSucc 97164376009, Int.ofNat 153992145696, Int.ofNat 570467610529,
    Int.negSucc 87050682378, Int.negSucc 477313477167, Int.ofNat 12947076383, Int.ofNat 45989726464, Int.negSucc 406781435102, Int.negSucc 225118991176, Int.ofNat 424182100073, Int.ofNat 550984084900,
    Int.ofNat 68689301046, Int.negSucc 318706780990, Int.negSucc 275621798485, Int.negSucc 49812121592, Int.ofNat 80491156018, Int.ofNat 76467617618, Int.ofNat 28552312924, Int.negSucc 300626541,
    Int.negSucc 6206161816, Int.negSucc 3353045259, Int.negSucc 812740691, Int.negSucc 84563543, Int.negSucc 68906458, Int.negSucc 133182195, Int.negSucc 110330836, Int.negSucc 63290192,
    Int.negSucc 27752126, Int.negSucc 9982631, Int.negSucc 3044050, Int.negSucc 798360, Int.negSucc 184001, Int.negSucc 37157, Int.negSucc 6700, Int.negSucc 1066,
    Int.negSucc 152, Int.negSucc 19, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 8940026517874626208, Int.negSucc 15884539018567432030, Int.ofNat 10723230821120169652, Int.negSucc 4457852212418921349, Int.negSucc 650034369937804590, Int.ofNat 3238241564183522926, Int.negSucc 3353489803268716420, Int.ofNat 2088282399853117663,
    Int.negSucc 696935101968810798, Int.negSucc 117381666101895364, Int.ofNat 322517668331962292, Int.negSucc 221873905587660345, Int.ofNat 86136004117192801, Int.negSucc 15831229051870046, Int.negSucc 1961293775861436, Int.ofNat 1721319581327503,
    Int.negSucc 225712794130686, Int.negSucc 17317832855048, Int.negSucc 53118283153604, Int.ofNat 45548587416099, Int.negSucc 4954665290095, Int.negSucc 13383472027987, Int.ofNat 7875961891434, Int.ofNat 2909143090952,
    Int.negSucc 3580182315041, Int.ofNat 478870558245, Int.ofNat 1464758576022, Int.negSucc 142340622296, Int.negSucc 703213399171, Int.ofNat 167122605433, Int.ofNat 251730630800, Int.negSucc 852968619138,
    Int.negSucc 186974427097, Int.ofNat 327978511268, Int.negSucc 503455438598, Int.negSucc 1222089928, Int.ofNat 551601058531, Int.negSucc 106183794044, Int.ofNat 97459564453, Int.ofNat 582842206102,
    Int.negSucc 93030925662, Int.negSucc 484539545788, Int.ofNat 15800189878, Int.ofNat 43949999012, Int.negSucc 412030768070, Int.negSucc 208835312348, Int.ofNat 449600902026, Int.ofNat 540101195381,
    Int.ofNat 44710892430, Int.negSucc 325335299753, Int.negSucc 269983297049, Int.negSucc 40587890650, Int.ofNat 83488810291, Int.ofNat 74830316718, Int.ofNat 27103661521, Int.negSucc 1238347148,
    Int.negSucc 6228143800, Int.negSucc 3210039214, Int.negSucc 774508858, Int.negSucc 49183115, Int.negSucc 79661624, Int.negSucc 130539087, Int.negSucc 109863071, Int.negSucc 61468334,
    Int.negSucc 26732994, Int.negSucc 9525899, Int.negSucc 2868410, Int.negSucc 748469, Int.negSucc 169934, Int.negSucc 34189, Int.negSucc 6059, Int.negSucc 961,
    Int.negSucc 135, Int.negSucc 17, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 2549016178143892051, Int.ofNat 3151379620908597006, Int.ofNat 1446691350115595968, Int.negSucc 5894483152930774795, Int.ofNat 7822595567634946017, Int.negSucc 6740099233507437892, Int.ofNat 3935400870013975835, Int.negSucc 1210179327172037284,
    Int.negSucc 353144877702559138, Int.ofNat 732281954411444681, Int.negSucc 496703733842427512, Int.ofNat 183918944953786622, Int.negSucc 16838690813100660, Int.negSucc 22301377559283677, Int.ofNat 13780357828025922, Int.negSucc 3636365813908082,
    Int.ofNat 345210001780057, Int.negSucc 51948008907600, Int.ofNat 95177981366051, Int.negSucc 41092780738734, Int.negSucc 8287106025514, Int.ofNat 17403224893732, Int.negSucc 3503099803970, Int.negSucc 5579907593214,
    Int.ofNat 4018056510754, Int.ofNat 1534785145459, Int.negSucc 2060775827879, Int.ofNat 631234587230, Int.ofNat 563253351088, Int.negSucc 709630901819, Int.negSucc 86563284801, Int.negSucc 253045216524,
    Int.negSucc 199966112114, Int.negSucc 37859755198, Int.negSucc 342728010328, Int.ofNat 200918967960, Int.ofNat 388999460626, Int.negSucc 153257338681, Int.ofNat 211559444209, Int.ofNat 562699306831,
    Int.negSucc 169800407615, Int.negSucc 471273878634, Int.ofNat 52144571566, Int.ofNat 16702473135, Int.negSucc 424747320346, Int.negSucc 167056279240, Int.ofNat 472962485422, Int.ofNat 524194560120,
    Int.ofNat 14809730040, Int.negSucc 337617914852, Int.negSucc 258406442470, Int.negSucc 28988189873, Int.ofNat 86980622004, Int.ofNat 73240165427, Int.ofNat 24341871822, Int.negSucc 2115583355,
    Int.negSucc 6291794598, Int.negSucc 3068672756, Int.negSucc 650319449, Int.negSucc 48880434, Int.negSucc 73991448, Int.negSucc 134194300, Int.negSucc 107136884, Int.negSucc 59284944,
    Int.negSucc 25339176, Int.negSucc 8887947, Int.negSucc 2648477, Int.negSucc 679146, Int.negSucc 152821, Int.negSucc 30166, Int.negSucc 5294, Int.negSucc 822,
    Int.negSucc 114, Int.negSucc 14, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 5851433685032775246, Int.ofNat 12402656352993600039, Int.negSucc 13570187208021075139, Int.ofNat 13313367215828548380, Int.negSucc 10583588268475496779, Int.ofNat 6131607291756491246, Int.negSucc 1829996264887919939, Int.negSucc 810776583894286178,
    Int.ofNat 1539192132238840632, Int.negSucc 1111836714410118752, Int.ofNat 449789512745779941, Int.negSucc 44844632737876095, Int.negSucc 71189947744950814, Int.ofNat 52524437513672161, Int.negSucc 18149021525740823, Int.ofNat 2865698380369357,
    Int.negSucc 27854182876228, Int.ofNat 121212359291442, Int.negSucc 131433649185321, Int.ofNat 22881165713182, Int.ofNat 26620988633474, Int.negSucc 19714724114586, Int.negSucc 380130605487, Int.ofNat 8307456791954,
    Int.negSucc 2102709993272, Int.negSucc 2170165576231, Int.ofNat 1716996673069, Int.ofNat 793946084876, Int.negSucc 1247385885096, Int.negSucc 39901498279, Int.ofNat 525531058214, Int.negSucc 886085743471,
    Int.negSucc 268020296799, Int.ofNat 359661074992, Int.negSucc 429393561425, Int.ofNat 38468832584, Int.ofNat 500622015368, Int.negSucc 98617400838, Int.ofNat 170361614042, Int.ofNat 531949478021,
    Int.negSucc 192896936202, Int.negSucc 458203848541, Int.ofNat 59861286325, Int.negSucc 2114407551, Int.negSucc 426436800657, Int.negSucc 128857749417, Int.ofNat 508518934335, Int.ofNat 500921703222,
    Int.negSucc 27241523338, Int.negSucc 347148027964, Int.negSucc 244945784203, Int.negSucc 13688694192, Int.ofNat 91268155676, Int.ofNat 70020711391, Int.ofNat 21519360555, Int.negSucc 3420334746,
    Int.negSucc 6298025859, Int.negSucc 2808189864, Int.negSucc 567608138, Int.negSucc 12470725, Int.negSucc 84397989, Int.negSucc 133234032, Int.negSucc 104787857, Int.negSucc 56342650,
    Int.negSucc 23585477, Int.negSucc 8140850, Int.negSucc 2376121, Int.negSucc 600889, Int.negSucc 132386, Int.negSucc 25739, Int.negSucc 4418, Int.negSucc 673,
    Int.negSucc 91, Int.negSucc 11, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 8595699434159430564, Int.negSucc 16705563659175442733, Int.ofNat 14903447807002628078, Int.negSucc 11316600484567737755, Int.ofNat 6349297519632055182, Int.negSucc 1461471375347896114, Int.negSucc 1765516590849897765, Int.ofNat 2738807247948360631,
    Int.negSucc 2086644229203279262, Int.ofNat 952615637677671484, Int.negSucc 148289232090196985, Int.negSucc 146408658246579807, Int.ofNat 137616715546549509, Int.negSucc 59110682337238215, Int.ofNat 12685414180498877, Int.negSucc 219307241053271,
    Int.negSucc 209752528941029, Int.negSucc 271158957471537, Int.ofNat 142525487566494, Int.ofNat 15150039108292, Int.negSucc 43867126052546, Int.ofNat 16703300943704, Int.ofNat 9261342146515, Int.negSucc 10446569441283,
    Int.ofNat 810515189272, Int.ofNat 4371090999220, Int.negSucc 1733243990621, Int.negSucc 672245001871, Int.ofNat 785080052510, Int.negSucc 203018806652, Int.negSucc 483941992725, Int.negSucc 384493144192,
    Int.ofNat 134830923047, Int.negSucc 111861266873, Int.negSucc 452402160588, Int.ofNat 383378784693, Int.ofNat 387616105997, Int.negSucc 228766501001, Int.ofNat 294743479085, Int.ofNat 528370730887,
    Int.negSucc 296005384969, Int.negSucc 444380691181, Int.ofNat 108094563244, Int.negSucc 38360194663, Int.negSucc 440153476584, Int.negSucc 62525757121, Int.ofNat 541271175589, Int.ofNat 465735307339,
    Int.negSucc 73109850275, Int.negSucc 359190372003, Int.negSucc 224911051765, Int.ofNat 3984080977, Int.ofNat 94757843915, Int.ofNat 66608091107, Int.ofNat 17579626063, Int.negSucc 4639146989,
    Int.negSucc 6207383949, Int.negSucc 2570400495, Int.negSucc 411811689, Int.negSucc 7147996, Int.negSucc 85597107, Int.negSucc 135135020, Int.negSucc 101146351, Int.negSucc 52781938,
    Int.negSucc 21605415, Int.negSucc 7267947, Int.negSucc 2082187, Int.negSucc 514048, Int.negSucc 110989, Int.negSucc 21074, Int.negSucc 3529, Int.negSucc 525,
    Int.negSucc 68, Int.negSucc 8, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 4805418642869347721, Int.ofNat 8774662852041909842, Int.negSucc 6344150828111243143, Int.ofNat 2757932462994945729, Int.ofNat 954425796590059793, Int.negSucc 3504886718207723186, Int.ofNat 4142990339387734915, Int.negSucc 3155640284724202407,
    Int.ofNat 1559243759494791466, Int.negSucc 308739897474197424, Int.negSucc 241145163484529427, Int.ofNat 277976042416517828, Int.negSucc 142265178073635637, Int.ofNat 38383326546587126, Int.negSucc 1796601511064964, Int.negSucc 1736793365460184,
    Int.negSucc 181698283357611, Int.ofNat 461107322579867, Int.negSucc 89290144177666, Int.negSucc 68757956452690, Int.ofNat 54225472337347, Int.negSucc 6448381096102, Int.negSucc 16688225695462, Int.ofNat 10302548802986,
    Int.ofNat 3680378561993, Int.negSucc 5107570933749, Int.ofNat 487660783379, Int.ofNat 2311156713580, Int.negSucc 1471027121022, Int.negSucc 608288991495, Int.ofNat 767741188018, Int.negSucc 717308622565,
    Int.negSucc 387460756490, Int.ofNat 289537597456, Int.negSucc 255545546715, Int.ofNat 130300163660, Int.ofNat 367745316287, Int.negSucc 76382562672, Int.ofNat 293025688077, Int.ofNat 422988919366,
    Int.negSucc 335938790367, Int.negSucc 391445023126, Int.ofNat 115018467018, Int.negSucc 81538452003, Int.negSucc 426397287707, Int.ofNat 2384961911, Int.ofNat 575361228121, Int.ofNat 422280764264,
    Int.negSucc 130296082191, Int.negSucc 365033233137, Int.negSucc 200920004789, Int.ofNat 23584878668, Int.ofNat 98360274019, Int.ofNat 61195376174, Int.ofNat 13605775737, Int.negSucc 5947291400,
    Int.negSucc 6080118563, Int.negSucc 2192590603, Int.negSucc 303949621, Int.ofNat 17260272, Int.negSucc 95775036, Int.negSucc 135414693, Int.negSucc 96519728, Int.negSucc 48852067,
    Int.negSucc 19328533, Int.negSucc 6353157, Int.negSucc 1769121, Int.negSucc 426086, Int.negSucc 89639, Int.negSucc 16511, Int.negSucc 2697, Int.negSucc 385,
    Int.negSucc 49, Int.negSucc 6, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def c2_LHB_4_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 558903511058127923, Int.ofNat 1616166196214700608, Int.negSucc 2917102192575797925, Int.ofNat 4444788121851717899, Int.negSucc 5395443521314037171, Int.ofNat 5161911792610645565, Int.negSucc 3772609097733977626, Int.ofNat 1901440830076783278,
    Int.negSucc 376165225628405830, Int.negSucc 373963001288156038, Int.ofNat 462506048090558940, Int.negSucc 267359367812711659, Int.ofNat 85337625257506194, Int.negSucc 6577870933975316, Int.negSucc 5560154678137964, Int.ofNat 946077323073557,
    Int.ofNat 1026838254179672, Int.negSucc 463956556290716, Int.negSucc 55583420183456, Int.ofNat 118166101486002, Int.negSucc 46159464154929, Int.negSucc 10928148897025, Int.ofNat 25490259385026, Int.negSucc 7194065831731,
    Int.negSucc 7022267353132, Int.ofNat 5778074831603, Int.ofNat 808905021113, Int.negSucc 2303451297966, Int.ofNat 258384336132, Int.ofNat 764163039879, Int.negSucc 785469747072, Int.negSucc 751584812750,
    Int.ofNat 548581668575, Int.negSucc 98733054185, Int.negSucc 590888387432, Int.ofNat 554016546102, Int.ofNat 389543131769, Int.negSucc 279707289443, Int.ofNat 376833563359, Int.ofNat 432575901137,
    Int.negSucc 437444247062, Int.negSucc 373867375129, Int.ofNat 160302979017, Int.negSucc 123414434792, Int.negSucc 427680273647, Int.ofNat 93369117937, Int.ofNat 604873919654, Int.ofNat 358904680088,
    Int.negSucc 187204049254, Int.negSucc 368325521691, Int.negSucc 170440487991, Int.ofNat 44996522014, Int.ofNat 99473495393, Int.ofNat 55359330559, Int.ofNat 8949182528, Int.negSucc 7138048600,
    Int.negSucc 5704195909, Int.negSucc 1866925847, Int.negSucc 149693146, Int.ofNat 18993373, Int.negSucc 105242307, Int.negSucc 134326553, Int.negSucc 91603732, Int.negSucc 44157691,
    Int.negSucc 16994215, Int.negSucc 5392694, Int.negSucc 1459095, Int.negSucc 341212, Int.negSucc 69303, Int.negSucc 12434, Int.negSucc 1939, Int.negSucc 270,
    Int.negSucc 32, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 3047917915939386848, Int.negSucc 6140604791719398414, Int.ofNat 6155006669692868326, Int.negSucc 5841326880236621792, Int.ofNat 4918466324939736022, Int.negSucc 3380890472364947539, Int.ofNat 1608622835954542123, Int.negSucc 166057385482269986,
    Int.negSucc 575889263928134961, Int.ofNat 656250733224380940, Int.negSucc 403967609602956259, Int.ofNat 144268943525184955, Int.negSucc 14196323060505415, Int.negSucc 12247066398627571, Int.ofNat 4091454121940162, Int.ofNat 1695979120886509,
    Int.negSucc 1387220365605697, Int.ofNat 113472789976193, Int.ofNat 223258332783125, Int.negSucc 121989318654252, Int.ofNat 17118270374344, Int.ofNat 31629036538091, Int.negSucc 26821128071146, Int.negSucc 358698941291,
    Int.ofNat 12525183918964, Int.negSucc 4461584978270, Int.negSucc 3139925508438, Int.ofNat 3323592135926, Int.negSucc 583908018566, Int.negSucc 1436232110254, Int.ofNat 592740660363, Int.negSucc 186499177435,
    Int.negSucc 428813278666, Int.negSucc 10370592366, Int.ofNat 27626615417, Int.ofNat 318623226561, Int.ofNat 122940210573, Int.negSucc 40649987336, Int.ofNat 458482382948, Int.ofNat 234109719258,
    Int.negSucc 498114756808, Int.negSucc 264751788469, Int.ofNat 160750905763, Int.negSucc 195096858440, Int.negSucc 383084298416, Int.ofNat 186568727623, Int.ofNat 618480111739, Int.ofNat 287352974875,
    Int.negSucc 250971795722, Int.negSucc 361466889249, Int.negSucc 134358427278, Int.ofNat 65413761617, Int.ofNat 99777858348, Int.ofNat 47477234732, Int.ofNat 4359693014, Int.negSucc 7993767457,
    Int.negSucc 5333872503, Int.negSucc 1411020716, Int.negSucc 44820264, Int.ofNat 19069836, Int.negSucc 114395322, Int.negSucc 134284160, Int.negSucc 84596291, Int.negSucc 39466269,
    Int.negSucc 14504132, Int.negSucc 4456525, Int.negSucc 1164549, Int.negSucc 261832, Int.negSucc 51671, Int.negSucc 8804, Int.negSucc 1340, Int.negSucc 174,
    Int.negSucc 21, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 2345138288777569017, Int.ofNat 4528076024900160606, Int.negSucc 4019693393236465770, Int.ofNat 3139449882183619498, Int.negSucc 1953426606156404351, Int.ofNat 690196761809565484, Int.ofNat 315930760880838416, Int.negSucc 812429768320544610,
    Int.ofNat 795874593733512353, Int.negSucc 495629692066229914, Int.ofNat 187969247942600852, Int.negSucc 19331004776547948, Int.negSucc 21038698179538266, Int.ofNat 9175084493927587, Int.ofNat 2273082045605688, Int.negSucc 3065214786555480,
    Int.ofNat 626404057386940, Int.ofNat 385315344745093, Int.negSucc 272563146136882, Int.ofNat 66374677798716, Int.ofNat 22573927770184, Int.negSucc 46045848420516, Int.ofNat 22271399336311, Int.ofNat 10679157248807,
    Int.negSucc 13793067532039, Int.ofNat 1058773369952, Int.ofNat 5254994706584, Int.negSucc 2511941160910, Int.negSucc 1561768412640, Int.ofNat 1745882303702, Int.negSucc 547566074090, Int.negSucc 1310690370163,
    Int.ofNat 787785695772, Int.ofNat 97784485600, Int.negSucc 642908038057, Int.ofNat 589012242801, Int.ofNat 372437154489, Int.negSucc 227157304107, Int.ofNat 414892115858, Int.ofNat 230021355846,
    Int.negSucc 541111230899, Int.negSucc 237807263242, Int.ofNat 172897204145, Int.negSucc 232047535575, Int.negSucc 349762791808, Int.ofNat 292374762330, Int.ofNat 624072240548, Int.ofNat 190873642733,
    Int.negSucc 307753545175, Int.negSucc 345698424492, Int.negSucc 93760849210, Int.ofNat 86123732006, Int.ofNat 96001572429, Int.ofNat 39118003258, Int.negSucc 178654675, Int.negSucc 8719014437,
    Int.negSucc 4616061135, Int.negSucc 1038459913, Int.ofNat 65355773, Int.ofNat 10665254, Int.negSucc 130068346, Int.negSucc 129006916, Int.negSucc 78053606, Int.negSucc 34127804,
    Int.negSucc 12108421, Int.negSucc 3564070, Int.negSucc 892344, Int.negSucc 194161, Int.negSucc 36216, Int.negSucc 6014, Int.negSucc 847, Int.negSucc 108,
    Int.negSucc 11, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 669270229293513692, Int.negSucc 1202732890386706485, Int.ofNat 817265731343666561, Int.negSucc 257118007283317664, Int.negSucc 338123855503196828, Int.ofNat 787661183541756393, Int.negSucc 948288212055239023, Int.ofNat 805425407531914562,
    Int.negSucc 490020859733719509, Int.ofNat 187741249658166271, Int.negSucc 15087685195704797, Int.negSucc 29297339056789987, Int.ofNat 13966575591933268, Int.ofNat 2979347399327073, Int.negSucc 5391706025317853, Int.ofNat 1577747645797340,
    Int.ofNat 594200131001021, Int.negSucc 559611443509703, Int.ofNat 140680047322455, Int.ofNat 13875121543954, Int.negSucc 51999068894410, Int.ofNat 49849450331270, Int.negSucc 6871668998454, Int.negSucc 21794471571002,
    Int.ofNat 13519012807737, Int.ofNat 3626028851606, Int.negSucc 6701262998752, Int.ofNat 1512220725073, Int.ofNat 1549011306681, Int.negSucc 1708661196302, Int.negSucc 432644210951, Int.ofNat 582814055986,
    Int.negSucc 139821927928, Int.negSucc 573133947892, Int.ofNat 315983203707, Int.ofNat 624521983555, Int.negSucc 189177443455, Int.negSucc 8028568509, Int.ofNat 610609170245, Int.negSucc 29202759358,
    Int.negSucc 622872944766, Int.negSucc 80689508013, Int.ofNat 162932786458, Int.negSucc 321346120190, Int.negSucc 260502462858, Int.ofNat 403667541835, Int.ofNat 592537479160, Int.ofNat 89305312175,
    Int.negSucc 361523375894, Int.negSucc 317015892506, Int.negSucc 47736287491, Int.ofNat 101942961881, Int.ofNat 90546796094, Int.ofNat 29353886168, Int.negSucc 4474973711, Int.negSucc 8710256078,
    Int.negSucc 3972934534, Int.negSucc 593732194, Int.ofNat 136356700, Int.negSucc 18470956, Int.negSucc 135623047, Int.negSucc 126316020, Int.negSucc 69078460, Int.negSucc 29081327,
    Int.negSucc 9760566, Int.negSucc 2745249, Int.negSucc 661202, Int.negSucc 135443, Int.negSucc 24554, Int.negSucc 3751, Int.negSucc 518, Int.negSucc 59,
    Int.negSucc 6, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 292671067662094441, Int.negSucc 629843944484810847, Int.ofNat 742919201508633927, Int.negSucc 867516976916953929, Int.ofNat 926681625920129143, Int.negSucc 857906089155002733, Int.ofNat 654430461675770760, Int.negSucc 381240743687257789,
    Int.ofNat 139880038514578499, Int.negSucc 1781321573573796, Int.negSucc 32688164361884351, Int.ofNat 14924333655645605, Int.ofNat 4454656576996762, Int.negSucc 7781587564082279, Int.ofNat 2686107152384818, Int.ofNat 853734820657540,
    Int.negSucc 1017112557343487, Int.ofNat 262343940827625, Int.ofNat 32869182553037, Int.negSucc 51380063948900, Int.ofNat 62686627512674, Int.negSucc 38608831601951, Int.negSucc 13550878454715, Int.ofNat 28641363785437,
    Int.negSucc 5684290164077, Int.negSucc 9877270441134, Int.ofNat 6604711877815, Int.ofNat 693964457059, Int.negSucc 3706479590566, Int.ofNat 1513068453038, Int.ofNat 477437095980, Int.negSucc 1578970270519,
    Int.ofNat 461447396762, Int.ofNat 436105961586, Int.negSucc 378531655988, Int.ofNat 371004313434, Int.ofNat 269662237770, Int.ofNat 9938412653, Int.ofNat 364357898282, Int.negSucc 106815280945,
    Int.negSucc 537060506833, Int.negSucc 35144063451, Int.ofNat 103190518756, Int.negSucc 333360203020, Int.negSucc 167345431333, Int.ofNat 497520272461, Int.ofNat 548148420252, Int.negSucc 33103425037,
    Int.negSucc 399389528779, Int.negSucc 273998822776, Int.negSucc 2104875774, Int.ofNat 115619214052, Int.ofNat 80345702619, Int.ofNat 19394497451, Int.negSucc 7775522508, Int.negSucc 8619111053,
    Int.negSucc 3003369153, Int.negSucc 251463400, Int.ofNat 165993660, Int.negSucc 36922326, Int.negSucc 151360459, Int.negSucc 116210011, Int.negSucc 60979045, Int.negSucc 23793360,
    Int.negSucc 7615948, Int.negSucc 2042468, Int.negSucc 461648, Int.negSucc 91522, Int.negSucc 15191, Int.negSucc 2273, Int.negSucc 276, Int.negSucc 31,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 399078152456403411, Int.ofNat 790941666962442288, Int.negSucc 762147158693419071, Int.ofNat 694854068110857068, Int.negSucc 575048725290703792, Int.ofNat 407582294366908424, Int.negSucc 224405957686460371, Int.ofNat 73310386058584276,
    Int.ofNat 10490059077765468, Int.negSucc 27668775502697616, Int.ofNat 10248490191809371, Int.ofNat 6756347973001471, Int.negSucc 9227621772542751, Int.ofNat 3276484173301054, Int.ofNat 1212639829783038, Int.negSucc 1560054938967629,
    Int.ofNat 421362225052741, Int.ofNat 99510653458891, Int.negSucc 72727082009590, Int.ofNat 50621211834025, Int.negSucc 65823303217725, Int.ofNat 16707025007158, Int.ofNat 36123941565905, Int.negSucc 26444831766754,
    Int.negSucc 4862149590197, Int.ofNat 12864243401881, Int.negSucc 3578365846475, Int.negSucc 3602675486771, Int.ofNat 2923705796535, Int.negSucc 283627974990, Int.negSucc 2033705743800, Int.ofNat 938847399580,
    Int.ofNat 643907339162, Int.negSucc 1104233495679, Int.ofNat 378966759536, Int.ofNat 938956031415, Int.negSucc 392495922037, Int.ofNat 4305707261, Int.ofNat 615629179261, Int.negSucc 309116389659,
    Int.negSucc 616502210310, Int.ofNat 111313649388, Int.ofNat 83035282891, Int.negSucc 400296704939, Int.negSucc 32656577844, Int.ofNat 594784687054, Int.ofNat 450162813280, Int.negSucc 151794255968,
    Int.negSucc 419780146820, Int.negSucc 219275262118, Int.ofNat 45700199525, Int.ofNat 120578624051, Int.ofNat 68187049117, Int.ofNat 9534116036, Int.negSucc 10671037970, Int.negSucc 7590916091,
    Int.negSucc 2193757617, Int.ofNat 63036711, Int.ofNat 182988577, Int.negSucc 86907122, Int.negSucc 149484110, Int.negSucc 108942363, Int.negSucc 51092321, Int.negSucc 18988799,
    Int.negSucc 5719877, Int.negSucc 1436088, Int.negSucc 312195, Int.negSucc 56435, Int.negSucc 9150, Int.negSucc 1199, Int.negSucc 145, Int.negSucc 13,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 200322160946422034, Int.negSucc 386042726733635631, Int.ofNat 342517221207836067, Int.negSucc 272567473589641562, Int.ofNat 184585228949181640, Int.negSucc 94980012025861632, Int.ofNat 24466887945101496, Int.ofNat 12087074918364909,
    Int.negSucc 15587707622834303, Int.ofNat 2336237360126010, Int.ofNat 8547053868721547, Int.negSucc 8774311298985621, Int.ofNat 2775251723738402, Int.ofNat 1668169412853713, Int.negSucc 1969881655546328, Int.ofNat 537317187206807,
    Int.ofNat 201264012094931, Int.negSucc 124275283200432, Int.ofNat 16530965480087, Int.negSucc 65776428047280, Int.ofNat 59795108848004, Int.ofNat 22564491880710, Int.negSucc 50381663817870, Int.ofNat 12105949851258,
    Int.ofNat 17972792061715, Int.negSucc 12989405196493, Int.negSucc 912542219116, Int.ofNat 4979449441125, Int.negSucc 3099859468966, Int.negSucc 718195044571, Int.ofNat 1515239604991, Int.negSucc 731432760240,
    Int.negSucc 523447307218, Int.ofNat 574813458008, Int.ofNat 378735824936, Int.negSucc 48296726158, Int.negSucc 820101613, Int.ofNat 407209641850, Int.ofNat 210069468569, Int.negSucc 523451443216,
    Int.negSucc 376571142811, Int.ofNat 183493905640, Int.negSucc 65552989482, Int.negSucc 361283606673, Int.ofNat 129145609067, Int.ofNat 631512101534, Int.ofNat 336415132331, Int.negSucc 272900003293,
    Int.negSucc 416019913295, Int.negSucc 149558717818, Int.ofNat 85333693438, Int.ofNat 120939870639, Int.ofNat 52453622773, Int.ofNat 94518609, Int.negSucc 11725757200, Int.negSucc 6626167188,
    Int.negSucc 1225412794, Int.ofNat 287161336, Int.ofNat 123857268, Int.negSucc 106545701, Int.negSucc 157177027, Int.negSucc 94703659, Int.negSucc 42256586, Int.negSucc 14485755,
    Int.negSucc 4078546, Int.negSucc 976169, Int.negSucc 192844, Int.negSucc 33909, Int.negSucc 4785, Int.negSucc 621, Int.negSucc 61, Int.negSucc 6,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 57275943537819740, Int.ofNat 107343693568800059, Int.negSucc 87206372922177008, Int.ofNat 58638337101133688, Int.negSucc 28814668687427485, Int.ofNat 5843836475711097, Int.ofNat 4681516788126953, Int.negSucc 3169822882513697,
    Int.negSucc 3793757548442505, Int.ofNat 8116176201587530, Int.negSucc 6342402856625070, Int.ofNat 1337686041544278, Int.ofNat 2025020170814362, Int.negSucc 2011262146816591, Int.ofNat 511396299719341, Int.ofNat 294486278340126,
    Int.negSucc 172583091072574, Int.negSucc 25638792158382, Int.negSucc 40232780058925, Int.ofNat 103533759933518, Int.negSucc 17024606703182, Int.negSucc 64908424789053, Int.ofNat 42286526395936, Int.ofNat 13285527572667,
    Int.negSucc 24549291136517, Int.ofNat 5261393785728, Int.ofNat 6705418746625, Int.negSucc 6213527101638, Int.ofNat 687225062646, Int.ofNat 2283413026942, Int.negSucc 2589136960817, Int.ofNat 141343867121,
    Int.ofNat 1474949622224, Int.negSucc 929199779167, Int.ofNat 67923442217, Int.ofNat 931088754518, Int.negSucc 243769370700, Int.ofNat 19489742073, Int.ofNat 303575992157, Int.negSucc 497228582403,
    Int.negSucc 385758056796, Int.ofNat 211205490500, Int.negSucc 88958993076, Int.negSucc 336741286184, Int.ofNat 280691298278, Int.ofNat 658634536703, Int.ofNat 172219386229, Int.negSucc 374249618257,
    Int.negSucc 381475862130, Int.negSucc 76244586318, Int.ofNat 120976139531, Int.ofNat 110878381878, Int.ofNat 35594237104, Int.negSucc 7184541812, Int.negSucc 12393223139, Int.negSucc 4870541222,
    Int.negSucc 479796806, Int.ofNat 379850663, Int.ofNat 92281322, Int.negSucc 156354707, Int.negSucc 145114078, Int.negSucc 82833828, Int.negSucc 32996855, Int.negSucc 10564024,
    Int.negSucc 2799836, Int.negSucc 607345, Int.negSucc 116003, Int.negSucc 17668, Int.negSucc 2465, Int.negSucc 257, Int.negSucc 25, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 11246212903809242, Int.negSucc 20568835789697851, Int.ofNat 15522729131224486, Int.negSucc 9301286448756574, Int.ofNat 4332419926499743, Int.negSucc 2361447223498480, Int.ofNat 3321676894405560, Int.negSucc 5191877821719507,
    Int.ofNat 5422996139437913, Int.negSucc 3118317182014133, Int.negSucc 151350595758337, Int.ofNat 1993927046494302, Int.negSucc 1629967032940588, Int.ofNat 347860666185066, Int.ofNat 316425865167202, Int.negSucc 165142468323232,
    Int.negSucc 62459624484143, Int.negSucc 15827286393427, Int.ofNat 141105882999498, Int.negSucc 69543468911258, Int.negSucc 66335737491402, Int.ofNat 81164707625947, Int.negSucc 5855967220417, Int.negSucc 35483764013582,
    Int.ofNat 18717193765877, Int.ofNat 4796084918840, Int.negSucc 9273389270249, Int.ofNat 2970811308150, Int.ofNat 1346680684323, Int.negSucc 3024046543538, Int.ofNat 922497593313, Int.ofNat 1308730626088,
    Int.negSucc 1359098887261, Int.ofNat 72990706281, Int.ofNat 1326961028868, Int.negSucc 323895507886, Int.negSucc 390213358922, Int.ofNat 702811829149, Int.negSucc 13827010050, Int.negSucc 813689833323,
    Int.negSucc 94184428785, Int.ofNat 298041601427, Int.negSucc 270921953682, Int.negSucc 228432363968, Int.ofNat 471078582327, Int.ofNat 588972323212, Int.negSucc 500219793, Int.negSucc 447056972215,
    Int.negSucc 321584255855, Int.ofNat 4488747485, Int.ofNat 140266736255, Int.ofNat 95472439137, Int.ofNat 18508043335, Int.negSucc 13415716061, Int.negSucc 10935885104, Int.negSucc 3398918445,
    Int.ofNat 165618198, Int.ofNat 438658978, Int.negSucc 21598880, Int.negSucc 163399341, Int.negSucc 139375715, Int.negSucc 66913154, Int.negSucc 24881897, Int.negSucc 7363438,
    Int.negSucc 1765283, Int.negSucc 367136, Int.negSucc 60487, Int.negSucc 9072, Int.negSucc 1009, Int.negSucc 106, Int.negSucc 7, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3282738904496620, Int.ofNat 6222157274638925, Int.negSucc 5375206721229165, Int.ofNat 4455017562306265, Int.negSucc 3848295146377752, Int.ofNat 3578064695780148, Int.negSucc 3224697358661209, Int.ofNat 2261785065224660,
    Int.negSucc 647646554163655, Int.negSucc 923150235482566, Int.ofNat 1556930572258603, Int.negSucc 1066239308294394, Int.ofNat 191205335634254, Int.ofNat 224273143890686, Int.negSucc 92095173454692, Int.negSucc 70838385807147,
    Int.negSucc 30321510379277, Int.ofNat 178473092294201, Int.negSucc 115072107218142, Int.negSucc 61204100326974, Int.ofNat 119298660387048, Int.negSucc 35008071105986, Int.negSucc 42616837692785, Int.ofNat 38355341059796,
    Int.negSucc 1442877889261, Int.negSucc 14055055259611, Int.ofNat 7694014112956, Int.negSucc 638723129699, Int.negSucc 3150580150591, Int.ofNat 2758913461230, Int.negSucc 540786827601, Int.negSucc 1314623648472,
    Int.ofNat 1185751524618, Int.ofNat 359430610562, Int.negSucc 312743707867, Int.ofNat 247954279866, Int.ofNat 275947179813, Int.ofNat 103925473986, Int.negSucc 341332392504, Int.negSucc 489471033420,
    Int.ofNat 52293014462, Int.ofNat 124722403709, Int.negSucc 279335559478, Int.negSucc 55892222118, Int.ofNat 571284261438, Int.ofNat 489275506030, Int.negSucc 188101700595, Int.negSucc 481159927847,
    Int.negSucc 229070942860, Int.ofNat 73499680809, Int.ofNat 149371982971, Int.ofNat 72321413114, Int.ofNat 2155594042, Int.negSucc 15794518969, Int.negSucc 9429732871, Int.negSucc 1633907696,
    Int.ofNat 606749033, Int.ofNat 313026766, Int.negSucc 68156782, Int.negSucc 189767878, Int.negSucc 118422766, Int.negSucc 52984397, Int.negSucc 17724409, Int.negSucc 4738076,
    Int.negSucc 1076684, Int.negSucc 192452, Int.negSucc 31049, Int.negSucc 3689, Int.negSucc 415, Int.negSucc 29, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1334341827205180, Int.negSucc 2567870061693342, Int.ofNat 2293925576342282, Int.negSucc 1908043484444391, Int.ofNat 1444155580800342, Int.negSucc 882952504070525, Int.ofNat 202975653974690, Int.ofNat 506043252890888,
    Int.negSucc 1001293081984622, Int.ofNat 1039585615906729, Int.negSucc 639878012940645, Int.ofNat 146734140244607, Int.ofNat 82033505130593, Int.negSucc 34098908520993, Int.negSucc 9157986814869, Int.negSucc 104574898136806,
    Int.ofNat 215737190745769, Int.negSucc 130058472660420, Int.negSucc 68495467893985, Int.ofNat 153460155008703, Int.negSucc 66051445879839, Int.negSucc 44320522789131, Int.ofNat 59538957976993, Int.negSucc 12304503967761,
    Int.negSucc 18522111138170, Int.ofNat 13896746384100, Int.negSucc 2026797168193, Int.negSucc 3933683309169, Int.ofNat 4157149856898, Int.negSucc 2099080307181, Int.negSucc 1403586220910, Int.ofNat 2663205984627,
    Int.negSucc 707498356358, Int.negSucc 812064393837, Int.ofNat 1473514438805, Int.negSucc 73937600051, Int.negSucc 554149588611, Int.ofNat 470666987273, Int.negSucc 248620258820, Int.negSucc 670680817066,
    Int.ofNat 161050834695, Int.ofNat 174271585672, Int.negSucc 345978071705, Int.ofNat 105629381656, Int.ofNat 682169469495, Int.ofNat 297384035030, Int.negSucc 357750377344, Int.negSucc 458310639256,
    Int.negSucc 124883784472, Int.ofNat 135147287431, Int.ofNat 138741823940, Int.ofNat 46259302126, Int.negSucc 9965027169, Int.negSucc 17073565527, Int.negSucc 6396727833, Int.negSucc 323202447,
    Int.ofNat 732795245, Int.ofNat 243087071, Int.negSucc 172905231, Int.negSucc 175264819, Int.negSucc 100910437, Int.negSucc 38894099, Int.negSucc 11740158, Int.negSucc 2928937,
    Int.negSucc 570221, Int.negSucc 99054, Int.negSucc 12583, Int.negSucc 1506, Int.negSucc 113, Int.negSucc 8, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 95639173448525, Int.ofNat 145125467566093, Int.negSucc 15168381143202, Int.negSucc 176573641230670, Int.ofNat 401339889993043, Int.negSucc 621400824892346, Int.ofNat 782411430666168, Int.negSucc 814463596709458,
    Int.ofNat 673935178007048, Int.negSucc 398817440671019, Int.ofNat 120097669183955, Int.ofNat 41382239533843, Int.negSucc 86430926735687, Int.ofNat 124275296105442, Int.negSucc 199427627034462, Int.ofNat 219353176197011,
    Int.negSucc 89468592254631, Int.negSucc 104732784002169, Int.ofNat 180752512773927, Int.negSucc 84398845302103, Int.negSucc 47920451755667, Int.ofNat 80742383309211, Int.negSucc 27006355969353, Int.negSucc 20666395348272,
    Int.ofNat 21598819330405, Int.negSucc 4771667226269, Int.negSucc 4326302992697, Int.ofNat 4191011682434, Int.negSucc 2774633519858, Int.negSucc 369407682383, Int.ofNat 2628858512927, Int.negSucc 1351347940494,
    Int.negSucc 692263663981, Int.ofNat 1773677207296, Int.negSucc 99273947488, Int.negSucc 833619694197, Int.ofNat 663300805754, Int.ofNat 226032048537, Int.negSucc 927064206918, Int.negSucc 271409349978,
    Int.ofNat 444087517134, Int.negSucc 115888224551, Int.negSucc 304137438826, Int.ofNat 380853483826, Int.ofNat 641239330282, Int.ofNat 71782627935, Int.negSucc 480529059426, Int.negSucc 389715678076,
    Int.negSucc 5974448710, Int.ofNat 168636515825, Int.ofNat 116742415207, Int.ofNat 19948424753, Int.negSucc 19624785429, Int.negSucc 14354925036, Int.negSucc 3879507200, Int.ofNat 673006287,
    Int.ofNat 787972919, Int.ofNat 17251267, Int.negSucc 192598710, Int.negSucc 168349089, Int.negSucc 77228388, Int.negSucc 26816420, Int.negSucc 7393902, Int.negSucc 1575872,
    Int.negSucc 295218, Int.negSucc 40145, Int.negSucc 5110, Int.negSucc 404, Int.negSucc 32, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 326986883359820, Int.ofNat 660473733299048, Int.negSucc 674577945095231, Int.ofNat 684906218596529, Int.negSucc 672978707289907, Int.ofNat 620787428087254, Int.negSucc 512187730019055, Int.ofNat 347707119897761,
    Int.negSucc 149981902650565, Int.negSucc 32824290317512, Int.ofNat 159506741918119, Int.negSucc 220712508600157, Int.ofNat 241644709368600, Int.negSucc 227192550662546, Int.ofNat 148422022362226, Int.ofNat 6726787467532,
    Int.negSucc 157299475559192, Int.ofNat 186821927382735, Int.negSucc 73959229865142, Int.negSucc 61866727192557, Int.ofNat 98195318746031, Int.negSucc 38484368571355, Int.negSucc 23521671618548, Int.ofNat 31285290311498,
    Int.negSucc 9758982590265, Int.negSucc 4909926008139, Int.ofNat 5229530452401, Int.negSucc 3720437051549, Int.ofNat 1637626931073, Int.ofNat 1496045227225, Int.negSucc 2529229501487, Int.ofNat 938996410818,
    Int.ofNat 1277420161050, Int.negSucc 743371237612, Int.ofNat 95404015615, Int.ofNat 458527991119, Int.negSucc 95633413463, Int.negSucc 370718010168, Int.negSucc 435302671882, Int.negSucc 7013190999,
    Int.ofNat 206121665901, Int.negSucc 160337067238, Int.negSucc 112416270945, Int.ofNat 515070735771, Int.ofNat 545814673140, Int.negSucc 176545424439, Int.negSucc 545252922494, Int.negSucc 263588414706,
    Int.ofNat 94849484538, Int.ofNat 181560914076, Int.ofNat 81674240271, Int.negSucc 4413993465, Int.negSucc 22083219735, Int.negSucc 11426996191, Int.negSucc 1107790563, Int.ofNat 1270819836,
    Int.ofNat 489282457, Int.negSucc 75318846, Int.negSucc 235083808, Int.negSucc 136830762, Int.negSucc 56288888, Int.negSucc 17314790, Int.negSucc 4067136, Int.negSucc 823481,
    Int.negSucc 120084, Int.negSucc 16254, Int.negSucc 1352, Int.negSucc 111, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 178240376432612, Int.negSucc 345926689744508, Int.ofNat 314584256746980, Int.negSucc 259279052816837, Int.ofNat 180128201432057, Int.negSucc 77961106089298, Int.negSucc 37394579454646, Int.ofNat 151551082979970,
    Int.negSucc 241067102055614, Int.ofNat 288057618567303, Int.negSucc 281492919699611, Int.ofNat 227681851097382, Int.negSucc 133042619725476, Int.ofNat 10321474207626, Int.ofNat 116114359672721, Int.negSucc 188007764761515,
    Int.ofNat 155346239964955, Int.negSucc 32547004628320, Int.negSucc 83586550226024, Int.ofNat 104566571599259, Int.negSucc 38988634079092, Int.negSucc 28884393456303, Int.ofNat 39681765476426, Int.negSucc 13651423323637,
    Int.negSucc 6914077405680, Int.ofNat 7959268049177, Int.negSucc 4416957980790, Int.ofNat 2218509001228, Int.ofNat 725552951951, Int.negSucc 3628020406227, Int.ofNat 2775403467153, Int.ofNat 1023166269732,
    Int.negSucc 2023409305040, Int.ofNat 1276240894790, Int.ofNat 640852345598, Int.negSucc 1088526441148, Int.ofNat 250883667888, Int.ofNat 100940703955, Int.negSucc 775017161506, Int.ofNat 43144616940,
    Int.ofNat 388506157345, Int.negSucc 272922154105, Int.ofNat 12893965509, Int.ofNat 688612866217, Int.ofNat 321066518216, Int.negSucc 412160146441, Int.negSucc 513349825228, Int.negSucc 116690380487,
    Int.ofNat 178427186333, Int.ofNat 161656020219, Int.ofNat 42172824922, Int.negSucc 20231539881, Int.negSucc 22213003507, Int.negSucc 6343022283, Int.ofNat 778905537, Int.ofNat 1216314467,
    Int.ofNat 315905302, Int.negSucc 240868795, Int.negSucc 210291800, Int.negSucc 107946552, Int.negSucc 37559546, Int.negSucc 9810851, Int.negSucc 2153257, Int.negSucc 337449,
    Int.negSucc 48560, Int.negSucc 4249, Int.negSucc 366, Int.negSucc 11, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 77861130385727, Int.negSucc 161676413127996, Int.ofNat 180902033545037, Int.negSucc 208270936026346, Int.ofNat 240917433353489, Int.negSucc 268746812988056, Int.ofNat 284408664089016, Int.negSucc 275291099394523,
    Int.ofNat 236651251015987, Int.negSucc 165153098596157, Int.ofNat 71283027630834, Int.ofNat 31763150835401, Int.negSucc 120497688538279, Int.ofNat 172163001515212, Int.negSucc 161318238119929, Int.ofNat 84380588820874,
    Int.ofNat 25507216053668, Int.negSucc 101426011756680, Int.ofNat 95458402027930, Int.negSucc 27037903102088, Int.negSucc 35319319801521, Int.ofNat 43434121208178, Int.negSucc 14721208441923, Int.negSucc 8930440490047,
    Int.ofNat 9909168317853, Int.negSucc 4052126277256, Int.ofNat 1331862022046, Int.negSucc 85376088305, Int.negSucc 2916505385996, Int.ofNat 3579707575750, Int.ofNat 382298189598, Int.negSucc 2508019005861,
    Int.ofNat 1783648815582, Int.ofNat 849684758250, Int.negSucc 1503216278787, Int.ofNat 364605536296, Int.ofNat 606022701285, Int.negSucc 1030046507658, Int.negSucc 438958200192, Int.ofNat 647268109585,
    Int.ofNat 15037460401, Int.negSucc 352466284525, Int.ofNat 379755151011, Int.ofNat 655827262617, Int.ofNat 16948546058, Int.negSucc 561212513904, Int.negSucc 407073068954, Int.ofNat 45961606598,
    Int.ofNat 214228225794, Int.ofNat 122257213925, Int.ofNat 5542839245, Int.negSucc 30663047763, Int.negSucc 16181533668, Int.negSucc 2375594165, Int.ofNat 1781276570, Int.ofNat 1094027695,
    Int.negSucc 67840404, Int.negSucc 261747823, Int.negSucc 187122390, Int.negSucc 75246636, Int.negSucc 22127914, Int.negSucc 5285085, Int.negSucc 892464, Int.negSucc 136550,
    Int.negSucc 12559, Int.negSucc 1132, Int.negSucc 37, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 109456827285328, Int.ofNat 217428308110032, Int.negSucc 210256365947606, Int.ofNat 197642464904690, Int.negSucc 174914498103476, Int.ofNat 141541672822617, Int.negSucc 94036774556610, Int.ofNat 35710594743823,
    Int.ofNat 30212835541465, Int.negSucc 92056405458323, Int.ofNat 138886633340418, Int.negSucc 155880214920626, Int.ofNat 135932197168112, Int.negSucc 77936620463516, Int.negSucc 1686827798880, Int.ofNat 73113304007639,
    Int.negSucc 100231489811644, Int.ofNat 69243374133944, Int.negSucc 5604291918698, Int.negSucc 41626951393249, Int.ofNat 42117867369703, Int.negSucc 13318856931974, Int.negSucc 10015312082283, Int.ofNat 10676559992376,
    Int.negSucc 3898267715861, Int.ofNat 1208042066062, Int.negSucc 1426209804785, Int.negSucc 1226264248318, Int.ofNat 4114197273455, Int.negSucc 1681700253278, Int.negSucc 1702590152529, Int.ofNat 2413885201049,
    Int.ofNat 41883261545, Int.negSucc 992956439184, Int.ofNat 520291204009, Int.ofNat 168628099031, Int.negSucc 680985060996, Int.negSucc 443854509957, Int.ofNat 213436115652, Int.ofNat 253282972013,
    Int.negSucc 153290299290, Int.negSucc 59420667373, Int.ofNat 530757114761, Int.ofNat 497133063562, Int.negSucc 286598607272, Int.negSucc 615066923958, Int.negSucc 219477502884, Int.ofNat 172173853750,
    Int.ofNat 211584423883, Int.ofNat 67391330190, Int.negSucc 24794118468, Int.negSucc 29029096282, Int.negSucc 10261193713, Int.ofNat 1076949585, Int.ofNat 2167394660, Int.ofNat 451475787,
    Int.negSucc 204230803, Int.negSucc 287201709, Int.negSucc 138460594, Int.negSucc 46657490, Int.negSucc 12190025, Int.negSucc 2225126, Int.negSucc 362053, Int.negSucc 34987,
    Int.negSucc 3294, Int.negSucc 111, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 3772845621610, Int.ofNat 11518744215873, Int.negSucc 20929952657167, Int.ofNat 37650287664335, Int.negSucc 58142973652389, Int.ofNat 82626650214198, Int.negSucc 105178455546826, Int.ofNat 123275812815938,
    Int.negSucc 128817435091826, Int.ofNat 118898531661320, Int.negSucc 88749544312446, Int.ofNat 42752352518252, Int.ofNat 12114422172019, Int.negSucc 59585683846145, Int.ofNat 83752057975003, Int.negSucc 72856303325665,
    Int.ofNat 31408887761687, Int.ofNat 16785236239303, Int.negSucc 43564830218630, Int.ofNat 34892444337954, Int.negSucc 8460482371008, Int.negSucc 11114080473110, Int.ofNat 11168333231408, Int.negSucc 4386816121303,
    Int.ofNat 1693365637913, Int.negSucc 2132661987986, Int.negSucc 702024522311, Int.ofNat 4979917691200, Int.negSucc 3946710677996, Int.negSucc 791716823271, Int.ofNat 3875351565614, Int.negSucc 1598875837712,
    Int.negSucc 633281885979, Int.ofNat 1375173717600, Int.negSucc 862320864958, Int.negSucc 450737911843, Int.ofNat 316022665203, Int.negSucc 498183474595, Int.negSucc 60177094998, Int.ofNat 455911162558,
    Int.negSucc 155648823501, Int.ofNat 21256849230, Int.ofNat 684069478722, Int.ofNat 213923901718, Int.negSucc 562900760439, Int.negSucc 520384567719, Int.negSucc 13022887046, Int.ofNat 254816807087,
    Int.ofNat 162059054671, Int.ofNat 11308064484, Int.negSucc 37998531979, Int.negSucc 23971797972, Int.negSucc 2814466031, Int.ofNat 2949813889, Int.ofNat 1464096484, Int.ofNat 117948782,
    Int.negSucc 372696187, Int.negSucc 231668185, Int.negSucc 91891767, Int.negSucc 26444552, Int.negSucc 5237948, Int.negSucc 906617, Int.negSucc 92013, Int.negSucc 9041,
    Int.negSucc 312, Int.negSucc 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 50182197901591, Int.negSucc 99913034875445, Int.ofNat 100575638101605, Int.negSucc 99213569555890, Int.ofNat 96693818387646, Int.negSucc 89147216245609, Int.ofNat 76874569630907, Int.negSucc 56782469819112,
    Int.ofNat 30643267485192, Int.ofNat 838722179915, Int.negSucc 31858623391036, Int.ofNat 56457998516607, Int.negSucc 66987566129980, Int.ofNat 58683014574820, Int.negSucc 33090491652569, Int.negSucc 1420591820068,
    Int.ofNat 28610590474270, Int.negSucc 36764614795163, Int.ofNat 23059664820529, Int.negSucc 2110130384060, Int.negSucc 11110222167238, Int.ofNat 9981270564394, Int.negSucc 4264818249665, Int.ofNat 1685143720324,
    Int.negSucc 2013862579504, Int.negSucc 931401421685, Int.ofNat 5386898011238, Int.negSucc 4781491293410, Int.negSucc 366685112077, Int.ofNat 5020145963627, Int.negSucc 2864846707406, Int.negSucc 893239295494,
    Int.ofNat 2440086550535, Int.negSucc 1373021148239, Int.negSucc 711572765565, Int.ofNat 1070557559283, Int.negSucc 798228260096, Int.negSucc 698088573257, Int.ofNat 865954761306, Int.ofNat 176568782083,
    Int.negSucc 426249962878, Int.ofNat 445929385816, Int.ofNat 632653701162, Int.negSucc 204128270044, Int.negSucc 680070015806, Int.negSucc 317592400558, Int.ofNat 184283869115, Int.ofNat 258221013512,
    Int.ofNat 88900801603, Int.negSucc 29858859103, Int.negSucc 41317666120, Int.negSucc 12204150126, Int.ofNat 2051994527, Int.ofNat 2928768079, Int.ofNat 918703427, Int.negSucc 356001244,
    Int.negSucc 345648755, Int.negSucc 168736520, Int.negSucc 53991845, Int.negSucc 11657914, Int.negSucc 2147318, Int.negSucc 228780, Int.negSucc 23431, Int.negSucc 826,
    Int.negSucc 24, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13788634658795, Int.ofNat 26514374439511, Int.negSucc 22156157894840, Int.ofNat 15564056973902, Int.negSucc 5705908964972, Int.negSucc 6107770967027, Int.ofNat 19979224753812, Int.negSucc 33618320524491,
    Int.ofNat 45436323641760, Int.negSucc 52161893183166, Int.ofNat 51469618865351, Int.negSucc 41720522925326, Int.ofNat 23707150564478, Int.negSucc 1667660432074, Int.negSucc 18266993478169, Int.ofNat 28366607194813,
    Int.negSucc 26007516734115, Int.ofNat 12868543959908, Int.ofNat 964678650899, Int.negSucc 8888432523164, Int.ofNat 7578924866200, Int.negSucc 4440719364122, Int.ofNat 2646374950869, Int.negSucc 2325808859085,
    Int.negSucc 865399024524, Int.ofNat 5499813566726, Int.negSucc 5073324801547, Int.ofNat 230665373812, Int.ofNat 4894706523611, Int.negSucc 3529589587607, Int.negSucc 706147681819, Int.ofNat 2812432378824,
    Int.negSucc 1283709812444, Int.negSucc 887520322893, Int.ofNat 1002986602215, Int.negSucc 642699991069, Int.negSucc 874402118733, Int.ofNat 691622590645, Int.ofNat 463232361805, Int.negSucc 385148303522,
    Int.ofNat 42469002350, Int.ofNat 658468167170, Int.ofNat 285264396007, Int.negSucc 545538767974, Int.negSucc 620319401687, Int.negSucc 37405933430, Int.ofNat 296276184136, Int.ofNat 201682943158,
    Int.ofNat 12018140119, Int.negSucc 54441841195, Int.negSucc 28523272390, Int.negSucc 2819397194, Int.ofNat 4346440846, Int.ofNat 2398775947, Int.negSucc 74932651, Int.negSucc 440381242,
    Int.negSucc 287926583, Int.negSucc 103789842, Int.negSucc 24564183, Int.negSucc 4817085, Int.negSucc 538487, Int.negSucc 57430, Int.negSucc 2069, Int.negSucc 63,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17872859365521, Int.ofNat 36531158477244, Int.negSucc 37633858611757, Int.ofNat 39870343791690, Int.negSucc 41629965039365, Int.ofNat 43154532984710, Int.negSucc 42621597972329, Int.ofNat 39796009018093,
    Int.negSucc 33331472974339, Int.ofNat 23327323691897, Int.negSucc 10399823664607, Int.negSucc 3858332390560, Int.ofNat 15988678203805, Int.negSucc 23832862815683, Int.ofNat 23817036404078, Int.negSucc 17854712798305,
    Int.ofNat 6857978798528, Int.ofNat 2153669231621, Int.negSucc 7899329558806, Int.ofNat 7907975956356, Int.negSucc 6635535501594, Int.ofNat 4789378327207, Int.negSucc 2197608179202, Int.negSucc 2149557509363,
    Int.ofNat 6732182169963, Int.negSucc 6003706648469, Int.ofNat 732461439317, Int.ofNat 4821496239523, Int.negSucc 4432659091880, Int.ofNat 475986250911, Int.ofNat 2693764102518, Int.negSucc 1700540393847,
    Int.negSucc 391157004633, Int.ofNat 468490456175, Int.negSucc 657584999216, Int.negSucc 245172571043, Int.ofNat 213841038433, Int.ofNat 167687077399, Int.ofNat 129886419914, Int.negSucc 68872369420,
    Int.ofNat 241689691226, Int.ofNat 588453764602, Int.negSucc 114007192064, Int.negSucc 745970989771, Int.negSucc 372732115458, Int.ofNat 210375055272, Int.ofNat 315743963272, Int.ofNat 99351455979,
    Int.negSucc 49168411353, Int.negSucc 50228573079, Int.negSucc 14442545640, Int.ofNat 4454314053, Int.ofNat 4584947491, Int.ofNat 714219779, Int.negSucc 421743509, Int.negSucc 453949192,
    Int.negSucc 187876909, Int.negSucc 49061343, Int.negSucc 10247861, Int.negSucc 1201272, Int.negSucc 133280, Int.negSucc 4908, Int.negSucc 152, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13812627299003, Int.negSucc 27269950004466, Int.ofNat 25922964900673, Int.negSucc 23731441949120, Int.ofNat 20158274182362, Int.negSucc 15536996028016, Int.ofNat 9174990690076, Int.negSucc 2118089055640,
    Int.negSucc 6177999098756, Int.ofNat 13451567667328, Int.negSucc 20005592247362, Int.ofNat 22670021144907, Int.negSucc 22432867900317, Int.ofNat 16989788384693, Int.negSucc 9585600737760, Int.ofNat 242948549448,
    Int.ofNat 6544039689460, Int.negSucc 10690901795111, Int.ofNat 10656793931111, Int.negSucc 8341149969664, Int.ofNat 4297842968550, Int.ofNat 796326070383, Int.negSucc 5848900610414, Int.ofNat 8562795865896,
    Int.negSucc 5956261076063, Int.negSucc 355494201834, Int.ofNat 6172533925794, Int.negSucc 5499084816327, Int.ofNat 1257800013533, Int.ofNat 3066931997777, Int.negSucc 3011165054825, Int.ofNat 367577210535,
    Int.ofNat 554847688278, Int.negSucc 1222746275242, Int.ofNat 541291292732, Int.ofNat 29179025843, Int.negSucc 638745453393, Int.ofNat 666120796609, Int.ofNat 316591838325, Int.negSucc 329158238933,
    Int.ofNat 486917936243, Int.ofNat 421074815439, Int.negSucc 574362008411, Int.negSucc 698670299352, Int.negSucc 30361617380, Int.ofNat 372231496295, Int.ofNat 227176114642, Int.negSucc 8043192709,
    Int.negSucc 70565989059, Int.negSucc 34913169521, Int.ofNat 1035245925, Int.ofNat 7081209969, Int.ofNat 2308328052, Int.negSucc 117273590, Int.negSucc 654627584, Int.negSucc 320189358,
    Int.negSucc 92990486, Int.negSucc 20698819, Int.negSucc 2542635, Int.negSucc 293208, Int.negSucc 11033, Int.negSucc 349, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3716318947059, Int.negSucc 8142555200000, Int.ofNat 9004794483057, Int.negSucc 11192423268243, Int.ofNat 13262814495926, Int.negSucc 16275777460962, Int.ofNat 18487082602559, Int.negSucc 20803287297675,
    Int.ofNat 21199628076797, Int.negSucc 20594728187101, Int.ofNat 17126196718693, Int.negSucc 12275235129610, Int.ofNat 5123318243652, Int.ofNat 1825693053796, Int.negSucc 8451960248492, Int.ofNat 12057217490069,
    Int.negSucc 12997560575932, Int.ofNat 10158988852356, Int.negSucc 5493957184511, Int.negSucc 615671461708, Int.ofNat 5840709736230, Int.negSucc 8965260126716, Int.ofNat 8334726123854, Int.negSucc 3078984165889,
    Int.negSucc 3128551177705, Int.ofNat 7681293762375, Int.negSucc 5425276239273, Int.ofNat 298638382748, Int.ofNat 4041076986237, Int.negSucc 4000293400958, Int.ofNat 503082089066, Int.ofNat 1492908992636,
    Int.negSucc 1908607598698, Int.ofNat 581890247010, Int.ofNat 326186634495, Int.negSucc 1247451263921, Int.ofNat 789452767865, Int.ofNat 882971611391, Int.negSucc 644884573659, Int.ofNat 76325819676,
    Int.ofNat 768421708867, Int.negSucc 150378185143, Int.negSucc 853610595804, Int.negSucc 382393799518, Int.ofNat 308245310344, Int.ofNat 364492565005, Int.ofNat 82353172705, Int.negSucc 76502041079,
    Int.negSucc 63840742238, Int.negSucc 8955034077, Int.ofNat 8790777459, Int.ofNat 4977906951, Int.ofNat 738474239, Int.negSucc 847083125, Int.negSucc 513473586, Int.negSucc 167450032,
    Int.negSucc 39736047, Int.negSucc 5111261, Int.negSucc 612089, Int.negSucc 23530, Int.negSucc 762, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9455362325548, Int.ofNat 18606639512985, Int.negSucc 18693850470613, Int.ofNat 18029308774693, Int.negSucc 17547151830878, Int.ofNat 15929192199116, Int.negSucc 14186157692674, Int.ofNat 10887727249937,
    Int.negSucc 7379412045223, Int.ofNat 2312735573493, Int.ofNat 2316690931272, Int.negSucc 7606057650680, Int.ofNat 10904288807870, Int.negSucc 13313547590579, Int.ofNat 12310614310278, Int.negSucc 9726829624807,
    Int.ofNat 4389527911764, Int.ofNat 1077453070456, Int.negSucc 6181717895120, Int.ofNat 9042935955410, Int.negSucc 8367192612721, Int.ofNat 5068031905101, Int.ofNat 1177081600331, Int.negSucc 5585910156678,
    Int.ofNat 7321743355738, Int.negSucc 3697466084553, Int.negSucc 1529597933310, Int.ofNat 4627209378754, Int.negSucc 3561846762096, Int.negSucc 91336755897, Int.ofNat 2243300043703, Int.negSucc 2053883355598,
    Int.negSucc 123617232806, Int.ofNat 684393458652, Int.negSucc 1062429229174, Int.ofNat 518228914596, Int.ofNat 1038701541343, Int.negSucc 515001936553, Int.negSucc 252634739446, Int.ofNat 730720318627,
    Int.ofNat 296565226689, Int.negSucc 725837811542, Int.negSucc 720320188732, Int.ofNat 89931295101, Int.ofNat 455045943593, Int.ofNat 222041867349, Int.negSucc 50242981436, Int.negSucc 96548296677,
    Int.negSucc 28791140754, Int.ofNat 7735310568, Int.ofNat 8838652369, Int.ofNat 2494952775, Int.negSucc 943444049, Int.negSucc 774050628, Int.negSucc 286781451, Int.negSucc 72573467,
    Int.negSucc 9766925, Int.negSucc 1213625, Int.negSucc 47658, Int.negSucc 1576, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1469875921326, Int.negSucc 3275660632171, Int.ofNat 1974830455418, Int.negSucc 1362434594701, Int.negSucc 891142300590, Int.ofNat 2352099365915, Int.negSucc 5327717156767, Int.ofNat 7185237589555,
    Int.negSucc 10097094835946, Int.ofNat 11268894378340, Int.negSucc 12649764893908, Int.ofNat 11649474290830, Int.negSucc 10056021714660, Int.ofNat 6243513090193, Int.negSucc 1943108071203, Int.negSucc 2828370170493,
    Int.ofNat 6768348807840, Int.negSucc 8527467486957, Int.ofNat 8302303566148, Int.negSucc 4861812253352, Int.ofNat 655219908514, Int.ofNat 4177555917523, Int.negSucc 6212005041983, Int.ofNat 5396363159901,
    Int.negSucc 1413657766705, Int.negSucc 2524729622282, Int.ofNat 4251878263410, Int.negSucc 2344019641151, Int.negSucc 662312670918, Int.ofNat 1947482037511, Int.negSucc 1652358928464, Int.negSucc 630848080882,
    Int.ofNat 625421583769, Int.negSucc 310974740157, Int.ofNat 271887651348, Int.ofNat 495113293622, Int.negSucc 120725223453, Int.negSucc 103280527530, Int.ofNat 346218523653, Int.ofNat 467672258550,
    Int.negSucc 328750935832, Int.negSucc 880059519354, Int.negSucc 260214198734, Int.ofNat 432918919384, Int.ofNat 391206975425, Int.ofNat 26039159955, Int.negSucc 123361297633, Int.negSucc 60942097904,
    Int.ofNat 1136659888, Int.ofNat 13706815185, Int.ofNat 5540796159, Int.negSucc 802688386, Int.negSucc 1095115729, Int.negSucc 467626815, Int.negSucc 126217524, Int.negSucc 17754989,
    Int.negSucc 2287452, Int.negSucc 91751, Int.negSucc 3100, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 5155069286430, Int.negSucc 10848388212356, Int.ofNat 10576434451333, Int.negSucc 11286302445517, Int.ofNat 11097231477636, Int.negSucc 11598997705709, Int.ofNat 11038298671705, Int.negSucc 10704292202672,
    Int.ofNat 9167593195549, Int.negSucc 7384048718210, Int.ofNat 4546007913737, Int.negSucc 1345301602280, Int.negSucc 2125368456939, Int.ofNat 5376069000750, Int.negSucc 7504340962336, Int.ofNat 8429099007255,
    Int.negSucc 7191813719770, Int.ofNat 4618051990133, Int.negSucc 627980249170, Int.negSucc 2925946613719, Int.ofNat 5517675415449, Int.negSucc 5358938721871, Int.ofNat 3452790582735, Int.ofNat 362320939954,
    Int.negSucc 2672737177689, Int.ofNat 3492887523353, Int.negSucc 1699125211680, Int.negSucc 737144668950, Int.ofNat 1159050602640, Int.negSucc 1326430224480, Int.negSucc 248606111429, Int.ofNat 206918084781,
    Int.ofNat 143790288365, Int.ofNat 409421059997, Int.negSucc 391187737106, Int.ofNat 157640938520, Int.ofNat 584649061542, Int.negSucc 137034993185, Int.ofNat 187747283105, Int.ofNat 193932246787,
    Int.negSucc 740452195307, Int.negSucc 661924805626, Int.ofNat 249917084012, Int.ofNat 552085911328, Int.ofNat 163244603364, Int.negSucc 131050584572, Int.negSucc 105887533017, Int.negSucc 14107430905,
    Int.ofNat 19002078557, Int.ofNat 10220325820, Int.negSucc 236856138, Int.negSucc 1450529859, Int.negSucc 726760396, Int.negSucc 209205845, Int.negSucc 30727585, Int.negSucc 4101537,
    Int.negSucc 168037, Int.negSucc 5801, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3156937588688, Int.ofNat 6019489465695, Int.negSucc 5822648751609, Int.ofNat 5022216354759, Int.negSucc 4256256801067, Int.ofNat 2871883614534, Int.negSucc 1465602136242, Int.negSucc 481973113337,
    Int.ofNat 2365617254623, Int.negSucc 4489034223137, Int.ofNat 6190523343669, Int.negSucc 7551565835284, Int.ofNat 7942501706892, Int.negSucc 7378309914555, Int.ofNat 5628525229556, Int.negSucc 2873825110822,
    Int.negSucc 196401501805, Int.ofNat 3380471668603, Int.negSucc 4972672797526, Int.ofNat 5706761221221, Int.negSucc 3685032841793, Int.ofNat 1549386163806, Int.ofNat 1756185344320, Int.negSucc 3081954799151,
    Int.ofNat 2983985841167, Int.negSucc 1631272198919, Int.negSucc 738969954837, Int.ofNat 1053448252580, Int.negSucc 1479687641821, Int.ofNat 556573461588, Int.negSucc 52099751537, Int.negSucc 269633503188,
    Int.ofNat 866726512718, Int.negSucc 892374850993, Int.ofNat 67525482946, Int.ofNat 1439250644309, Int.negSucc 435453865343, Int.negSucc 456637910770, Int.ofNat 644007619563, Int.negSucc 300146504795,
    Int.negSucc 1008614415506, Int.negSucc 96697200135, Int.ofNat 661255833797, Int.ofNat 358728102306, Int.negSucc 106762074064, Int.negSucc 161277470175, Int.negSucc 40549651809, Int.ofNat 23772268400,
    Int.ofNat 16724344007, Int.ofNat 961376325, Int.negSucc 1792162225, Int.negSucc 1077680206, Int.negSucc 330731312, Int.negSucc 50659731, Int.negSucc 7001075, Int.negSucc 292969,
    Int.negSucc 10333, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2516546837739, Int.ofNat 4813332398484, Int.negSucc 5367399841524, Int.ofNat 5463057982978, Int.negSucc 6238870580291, Int.ofNat 6492286369708, Int.negSucc 7206359374400, Int.ofNat 7287145575736,
    Int.negSucc 7459185109385, Int.ofNat 6904731360085, Int.negSucc 5986771745756, Int.ofNat 4469792783713, Int.negSucc 2269459378592, Int.ofNat 119172936515, Int.ofNat 2623769560370, Int.negSucc 4082723675534,
    Int.ofNat 5679413650482, Int.negSucc 4873086369300, Int.ofNat 4048656562812, Int.negSucc 1163199872602, Int.negSucc 980747199484, Int.ofNat 3030659056309, Int.negSucc 3611151768294, Int.ofNat 2399502217251,
    Int.negSucc 971598598342, Int.negSucc 1256510944725, Int.ofNat 1759011367705, Int.negSucc 1785758900217, Int.ofNat 720654319429, Int.ofNat 233465597425, Int.negSucc 1200773262199, Int.ofNat 1245844841874,
    Int.negSucc 563002565384, Int.negSucc 335153186799, Int.ofNat 1915235698193, Int.negSucc 410792328845, Int.negSucc 1144932428666, Int.ofNat 875720642900, Int.ofNat 299976404099, Int.negSucc 1216795990461,
    Int.negSucc 550946022294, Int.ofNat 688299122356, Int.ofNat 593180206448, Int.negSucc 43478056881, Int.negSucc 221909547993, Int.negSucc 79108929357, Int.ofNat 26886231490, Int.ofNat 24984454205,
    Int.ofNat 2968355437, Int.negSucc 2053994246, Int.negSucc 1526386716, Int.negSucc 499035705, Int.negSucc 79611340, Int.negSucc 11383397, Int.negSucc 486563, Int.negSucc 17534,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2860057122677, Int.negSucc 5623701332169, Int.ofNat 5535013494928, Int.negSucc 5186121886898, Int.ofNat 4882931718943, Int.negSucc 4131632164769, Int.ofNat 3528498729708, Int.negSucc 2223393779851,
    Int.ofNat 1291088926887, Int.ofNat 547903762618, Int.negSucc 1599083173010, Int.ofNat 3557816185437, Int.negSucc 4140699470501, Int.ofNat 5356721964215, Int.negSucc 4708361557599, Int.ofNat 4341323421989,
    Int.negSucc 2287953705824, Int.ofNat 523540643832, Int.ofNat 1699984449838, Int.negSucc 3152019893419, Int.ofNat 3500842806871, Int.negSucc 2932839135932, Int.ofNat 1079518596183, Int.ofNat 605819438655,
    Int.negSucc 2114595132419, Int.ofNat 2175596802740, Int.negSucc 1605284380157, Int.negSucc 121843541083, Int.ofNat 914882359453, Int.negSucc 1747017286798, Int.ofNat 1199889088660, Int.ofNat 359969250838,
    Int.negSucc 778438575196, Int.ofNat 1705651101031, Int.negSucc 122290720644, Int.negSucc 1512351047907, Int.ofNat 859669853991, Int.ofNat 831000417030, Int.negSucc 1263757216599, Int.negSucc 1009064166161,
    Int.ofNat 631597078922, Int.ofNat 833085359289, Int.ofNat 55169101952, Int.negSucc 280701288950, Int.negSucc 128136533069, Int.ofNat 27373092255, Int.ofNat 34608324099, Int.ofNat 5864259976,
    Int.negSucc 2164729586, Int.negSucc 2067245950, Int.negSucc 719156848, Int.negSucc 119313039, Int.negSucc 17640253, Int.negSucc 770202, Int.negSucc 28365, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 805939175554, Int.negSucc 1239207298474, Int.ofNat 1871840070957, Int.negSucc 1739763213622, Int.ofNat 2603482589377, Int.negSucc 2641541414600, Int.ofNat 3620695702307, Int.negSucc 3670005494325,
    Int.ofNat 4508723519907, Int.negSucc 4294046025290, Int.ofNat 4603222191044, Int.negSucc 3805669109125, Int.ofNat 3246254555339, Int.negSucc 1766572799926, Int.ofNat 445160939114, Int.ofNat 1233523634161,
    Int.negSucc 2449168452246, Int.ofNat 3263302873749, Int.negSucc 3173663181772, Int.ofNat 2372453699795, Int.negSucc 852230251969, Int.negSucc 771450041832, Int.ofNat 1909311934218, Int.negSucc 2500569395395,
    Int.ofNat 1454630323653, Int.negSucc 725567307943, Int.negSucc 1227483241933, Int.ofNat 1480652153920, Int.negSucc 1383624482684, Int.ofNat 704405727113, Int.ofNat 1189238911658, Int.negSucc 1002253489701,
    Int.ofNat 965650386928, Int.ofNat 260856784265, Int.negSucc 1375658952607, Int.ofNat 665524577671, Int.ofNat 1082598874370, Int.negSucc 1189252362198, Int.negSucc 1352663335945, Int.ofNat 521668198284,
    Int.ofNat 1038480524256, Int.ofNat 173266767262, Int.negSucc 330375115313, Int.negSucc 183047846030, Int.ofNat 24802614006, Int.ofNat 44886632235, Int.ofNat 9570944614, Int.negSucc 2067534016,
    Int.negSucc 2680133724, Int.negSucc 990389776, Int.negSucc 170607760, Int.negSucc 26065915, Int.negSucc 1162624, Int.negSucc 43763, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1783409423404, Int.ofNat 3753996484658, Int.negSucc 3525660278209, Int.ofNat 3650030242386, Int.negSucc 3337707171666, Int.ofNat 3319428328420, Int.negSucc 2827400657438, Int.ofNat 2560199569538,
    Int.negSucc 1784992602619, Int.ofNat 1216747751941, Int.negSucc 148380282416, Int.negSucc 586972524974, Int.ofNat 1727699922134, Int.negSucc 2214530357934, Int.ofNat 2933105465481, Int.negSucc 2628011922372,
    Int.ofNat 2421704484867, Int.negSucc 1213813758037, Int.ofNat 148388766488, Int.ofNat 1055600352175, Int.negSucc 2071288774928, Int.ofNat 1814605091997, Int.negSucc 1880173494775, Int.ofNat 52713383328,
    Int.ofNat 419488762859, Int.negSucc 1632212288033, Int.ofNat 1516485167902, Int.negSucc 428682623408, Int.ofNat 19981692060, Int.ofNat 1398807217437, Int.negSucc 907084709946, Int.ofNat 171425131245,
    Int.ofNat 583166692593, Int.negSucc 839432158155, Int.ofNat 390975556395, Int.ofNat 963966306597, Int.negSucc 1060994698136, Int.negSucc 1490546096295, Int.ofNat 408405284217, Int.ofNat 1173352898302,
    Int.ofNat 285726305309, Int.negSucc 365204477838, Int.negSucc 236808593714, Int.ofNat 19547207036, Int.ofNat 54880956222, Int.ofNat 13816494580, Int.negSucc 1741703131, Int.negSucc 3330001245,
    Int.negSucc 1304091770, Int.negSucc 232851771, Int.negSucc 36741767, Int.negSucc 1674315, Int.negSucc 64429, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 167470709913, Int.ofNat 45780686094, Int.ofNat 197426725811, Int.ofNat 340653388195, Int.negSucc 207155961238, Int.ofNat 906219390848, Int.negSucc 831227515191, Int.ofNat 1645326827591,
    Int.negSucc 1526768407143, Int.ofNat 2314745725107, Int.negSucc 1992298545253, Int.ofNat 2502499648856, Int.negSucc 1828713739838, Int.ofNat 1786766759093, Int.negSucc 818372102223, Int.ofNat 153874581126,
    Int.ofNat 640036083955, Int.negSucc 1572478773312, Int.ofNat 1436711118226, Int.negSucc 1998197810574, Int.ofNat 660178787644, Int.negSucc 570496309648, Int.negSucc 925135170465, Int.ofNat 1160071852120,
    Int.negSucc 1158707840415, Int.ofNat 994717326674, Int.ofNat 379662918505, Int.negSucc 521104152950, Int.ofNat 1021132935204, Int.negSucc 551015483131, Int.negSucc 249573685192, Int.ofNat 760611756697,
    Int.negSucc 214821049875, Int.ofNat 101422162867, Int.ofNat 543207547701, Int.negSucc 928959797633, Int.negSucc 1390866134763, Int.ofNat 337781231356, Int.ofNat 1214921042492, Int.ofNat 365616105835,
    Int.negSucc 382129461608, Int.negSucc 281279335800, Int.ofNat 12782403209, Int.ofNat 63573970162, Int.ofNat 18147389849, Int.negSucc 1218314179, Int.negSucc 3969520768, Int.negSucc 1642602799,
    Int.negSucc 303443865, Int.negSucc 49422550, Int.negSucc 2301270, Int.negSucc 90549, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1010499171968, Int.negSucc 1412356097067, Int.ofNat 2027378397005, Int.negSucc 1434524012565, Int.ofNat 2011782679121, Int.negSucc 1421883695421, Int.ofNat 1873348345603, Int.negSucc 1269333439894,
    Int.ofNat 1468383270628, Int.negSucc 862891982789, Int.ofNat 685987759607, Int.negSucc 175259939773, Int.negSucc 406137173299, Int.ofNat 601201115930, Int.negSucc 1415370868929, Int.ofNat 1016136061254,
    Int.negSucc 1693540483025, Int.ofNat 635553799314, Int.negSucc 845548560486, Int.negSucc 373387736599, Int.ofNat 566528643943, Int.negSucc 1002876939269, Int.ofNat 1139003464314, Int.negSucc 404514509979,
    Int.ofNat 236737316034, Int.ofNat 627036284526, Int.negSucc 697967522493, Int.ofNat 504303517571, Int.negSucc 76808140348, Int.negSucc 205493940171, Int.ofNat 763984795252, Int.ofNat 182895474164,
    Int.negSucc 176963638658, Int.ofNat 6191384525, Int.negSucc 800318935926, Int.negSucc 1090115111790, Int.ofNat 330260689507, Int.ofNat 1158747317655, Int.ofNat 393082061311, Int.negSucc 380887647724,
    Int.negSucc 309088402947, Int.ofNat 6178365788, Int.ofNat 70041973192, Int.ofNat 21996513555, Int.negSucc 582109116, Int.negSucc 4544675688, Int.negSucc 1979957441, Int.negSucc 377676969,
    Int.negSucc 63460571, Int.negSucc 3019788, Int.negSucc 121526, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 195609331531, Int.ofNat 379291711810, Int.negSucc 343825270481, Int.ofNat 227411597755, Int.negSucc 198757116042, Int.negSucc 78072752705, Int.ofNat 42854378526, Int.negSucc 515656734580,
    Int.ofNat 348125406139, Int.negSucc 996774045814, Int.ofNat 618551102660, Int.negSucc 1330336528701, Int.ofNat 686483797837, Int.negSucc 1258711425036, Int.ofNat 400131891344, Int.negSucc 634652180850,
    Int.negSucc 188366735141, Int.ofNat 307368561666, Int.negSucc 686532988978, Int.ofNat 891389854285, Int.negSucc 595369259855, Int.ofNat 544241738988, Int.ofNat 54120559404, Int.negSucc 327606111934,
    Int.ofNat 488373370523, Int.negSucc 483270264327, Int.ofNat 248165400272, Int.ofNat 345197332130, Int.ofNat 64400713101, Int.ofNat 591753690661, Int.ofNat 214882957845, Int.negSucc 423506645888,
    Int.negSucc 437758798537, Int.negSucc 649872706491, Int.negSucc 676568324423, Int.ofNat 372620442646, Int.ofNat 1018542790105, Int.ofNat 362189991204, Int.negSucc 363321741431, Int.negSucc 315468661524,
    Int.ofNat 1372976648, Int.ofNat 73604992375, Int.ofNat 24796079906, Int.ofNat 44226742, Int.negSucc 5002319594, Int.negSucc 2284691151, Int.negSucc 449064940, Int.negSucc 77805370,
    Int.negSucc 3784304, Int.negSucc 155803, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 473530507283, Int.ofNat 439703989563, Int.negSucc 966102339285, Int.ofNat 463770128676, Int.negSucc 1007747745429, Int.ofNat 491521768865, Int.negSucc 1024739139261, Int.ofNat 481284305569,
    Int.negSucc 941639841480, Int.ofNat 377119359088, Int.negSucc 679466304681, Int.ofNat 137984697036, Int.negSucc 217822263725, Int.negSucc 206498284565, Int.ofNat 319979204214, Int.negSucc 508596444875,
    Int.ofNat 644907616663, Int.negSucc 550241968063, Int.ofNat 477978581866, Int.negSucc 242099261335, Int.negSucc 85606429990, Int.ofNat 186343381795, Int.negSucc 431524518954, Int.ofNat 366565698477,
    Int.negSucc 42981397275, Int.ofNat 290331449755, Int.ofNat 560581007680, Int.ofNat 233176267581, Int.ofNat 277656485524, Int.negSucc 33783679918, Int.negSucc 596034382911, Int.negSucc 649578139386,
    Int.negSucc 453893511590, Int.negSucc 257019559980, Int.ofNat 427179649569, Int.ofNat 821492689706, Int.ofNat 282771870469, Int.negSucc 332397487177, Int.negSucc 299468140195, Int.negSucc 571962431,
    Int.ofNat 73922366880, Int.ofNat 26106269976, Int.ofNat 530635167, Int.negSucc 5298150171, Int.negSucc 2524463876, Int.negSucc 510183061, Int.negSucc 91103087, Int.negSucc 4529993,
    Int.negSucc 190859, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 106009126027, Int.negSucc 424161702352, Int.ofNat 193382163112, Int.negSucc 368032221809, Int.ofNat 133693113487, Int.negSucc 249636267532, Int.ofNat 24983738134, Int.negSucc 66882968091,
    Int.negSucc 134164343045, Int.ofNat 158535802295, Int.negSucc 321254096929, Int.ofNat 359912001036, Int.negSucc 474739960430, Int.ofNat 427444690865, Int.negSucc 503061911067, Int.ofNat 269783451273,
    Int.negSucc 339958773315, Int.negSucc 62100574547, Int.negSucc 25681014955, Int.negSucc 298592571622, Int.ofNat 279556539822, Int.negSucc 130619381380, Int.ofNat 423160866069, Int.ofNat 347168929356,
    Int.ofNat 381727900930, Int.ofNat 492694977177, Int.ofNat 139990662811, Int.negSucc 89218111591, Int.negSucc 347086048925, Int.negSucc 642929291292, Int.negSucc 607048544761, Int.negSucc 219520513091,
    Int.ofNat 78520573505, Int.ofNat 452474639806, Int.ofNat 601072716644, Int.ofNat 176561405274, Int.negSucc 291473252949, Int.negSucc 264146208768, Int.ofNat 491212257, Int.ofNat 71023225035,
    Int.ofNat 25721163401, Int.ofNat 775827093, Int.negSucc 5403427446, Int.negSucc 2671615121, Int.negSucc 553900727, Int.negSucc 101893008, Int.negSucc 5180721, Int.negSucc 223445,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 87346660904, Int.negSucc 319847409589, Int.ofNat 184796841054, Int.negSucc 351601178309, Int.ofNat 210074935399, Int.negSucc 407746494998, Int.ofNat 234613725161, Int.negSucc 470260257990,
    Int.ofNat 231451066123, Int.negSucc 506848038470, Int.ofNat 169717901284, Int.negSucc 473548422912, Int.ofNat 37117027758, Int.negSucc 331560951221, Int.negSucc 124209830147, Int.negSucc 78993982245,
    Int.negSucc 199552472527, Int.ofNat 221390828009, Int.negSucc 63064925769, Int.ofNat 452189184632, Int.ofNat 257495415613, Int.ofNat 496359857879, Int.ofNat 460971084788, Int.ofNat 290056194848,
    Int.ofNat 197341160128, Int.negSucc 135721993385, Int.negSucc 381570028090, Int.negSucc 527270492063, Int.negSucc 542570274847, Int.negSucc 389653182737, Int.ofNat 11723755824, Int.ofNat 280794016151,
    Int.ofNat 423518827332, Int.ofNat 389501839218, Int.ofNat 69427458577, Int.negSucc 244042211681, Int.negSucc 215713044231, Int.ofNat 3800106776, Int.ofNat 65279607258, Int.ofNat 23718412090,
    Int.ofNat 736459748, Int.negSucc 5309117789, Int.negSucc 2708353220, Int.negSucc 574734187, Int.negSucc 108866033, Int.negSucc 5661385, Int.negSucc 250046, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 254799634690, Int.ofNat 15864896948, Int.negSucc 505445577946, Int.ofNat 2334124025, Int.negSucc 488169519580, Int.negSucc 25843531662, Int.negSucc 443989175378, Int.negSucc 67371022534,
    Int.negSucc 353216845060, Int.negSucc 111601151495, Int.negSucc 198277579598, Int.negSucc 131042046169, Int.ofNat 21678167865, Int.negSucc 82845082785, Int.ofNat 273186824132, Int.ofNat 64991147517,
    Int.ofNat 480106727909, Int.ofNat 277492520562, Int.ofNat 540860037754, Int.ofNat 408139759606, Int.ofNat 377975215359, Int.ofNat 266064467288, Int.ofNat 8481606273, Int.negSucc 154515839004,
    Int.negSucc 390581003207, Int.negSucc 496584341462, Int.negSucc 498111016085, Int.negSucc 330777131148, Int.negSucc 121394887033, Int.ofNat 186404867397, Int.ofNat 347174538413, Int.ofNat 341311105412,
    Int.ofNat 211575280951, Int.negSucc 16937133831, Int.negSucc 193774529286, Int.negSucc 161919889822, Int.ofNat 8013046096, Int.ofNat 57337811846, Int.ofNat 20436944270, Int.ofNat 438735293,
    Int.negSucc 5026795224, Int.negSucc 2630248442, Int.negSucc 569968875, Int.negSucc 111123391, Int.negSucc 5911981, Int.negSucc 267490, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 45629397215, Int.negSucc 148610085941, Int.negSucc 87646951800, Int.negSucc 108933327840, Int.negSucc 74586883259, Int.negSucc 27790299047, Int.negSucc 45465883803, Int.ofNat 94788251415,
    Int.ofNat 9623245210, Int.ofNat 249897140046, Int.ofNat 99115743267, Int.ofNat 410930346818, Int.ofNat 218393663066, Int.ofNat 528125860888, Int.ofNat 332430224700, Int.ofNat 535598634178,
    Int.ofNat 366552264856, Int.ofNat 379819845067, Int.ofNat 235541617915, Int.ofNat 68284081315, Int.negSucc 67834253818, Int.negSucc 285144671910, Int.negSucc 378480002254, Int.negSucc 470444874284,
    Int.negSucc 416840207253, Int.negSucc 312567494134, Int.negSucc 88995752286, Int.ofNat 91703914294, Int.ofNat 269349882056, Int.ofNat 310873811444, Int.ofNat 228486108115, Int.ofNat 81040669180,
    Int.negSucc 70643448774, Int.negSucc 144497870429, Int.negSucc 110227476591, Int.ofNat 11711648393, Int.ofNat 48022155343, Int.ofNat 16390864011, Int.negSucc 31641115, Int.negSucc 4586341058,
    Int.negSucc 2447094702, Int.negSucc 540236374, Int.negSucc 108365634, Int.negSucc 5899823, Int.negSucc 273570, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 187430551325, Int.ofNat 189381066090, Int.ofNat 388652033344, Int.ofNat 207544161091, Int.ofNat 426727331558, Int.ofNat 242064427516, Int.ofNat 478245635885, Int.ofNat 287196202107,
    Int.ofNat 522750142316, Int.ofNat 329325150594, Int.ofNat 529481482472, Int.ofNat 343104770620, Int.ofNat 462356788616, Int.ofNat 292895340074, Int.ofNat 295168588881, Int.ofNat 148209845066,
    Int.ofNat 37235411888, Int.negSucc 81765757435, Int.negSucc 241791720024, Int.negSucc 311078161428, Int.negSucc 415043126111, Int.negSucc 389475270482, Int.negSucc 361556510309, Int.negSucc 216808754113,
    Int.negSucc 86674057442, Int.ofNat 98543334274, Int.ofNat 198783740078, Int.ofNat 260718563569, Int.ofNat 220993570578, Int.ofNat 115834828143, Int.ofNat 33642471, Int.negSucc 90894505287,
    Int.negSucc 99870165114, Int.negSucc 66298245996, Int.ofNat 13862151712, Int.ofNat 38221930400, Int.ofNat 12147987915, Int.negSucc 556918783, Int.negSucc 4031063276, Int.negSucc 2180913180,
    Int.negSucc 489377904, Int.negSucc 100957414, Int.negSucc 5626496, Int.negSucc 267490, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 160104162647, Int.ofNat 484968563301, Int.ofNat 317976847614, Int.ofNat 473917312389, Int.ofNat 308702712825, Int.ofNat 444838597663, Int.ofNat 284740909288, Int.ofNat 385311523751,
    Int.ofNat 234262717667, Int.ofNat 281642271492, Int.ofNat 144667005115, Int.ofNat 127089699116, Int.ofNat 10778324268, Int.negSucc 66094306254, Int.negSucc 151795557236, Int.negSucc 255719366823,
    Int.negSucc 294521421532, Int.negSucc 371436210191, Int.negSucc 342098657235, Int.negSucc 343621915666, Int.negSucc 236592375721, Int.negSucc 160773600258, Int.negSucc 10163823630, Int.ofNat 80179617556,
    Int.ofNat 186259217017, Int.ofNat 205971730209, Int.ofNat 191424020308, Int.ofNat 122840439747, Int.ofNat 28173564072, Int.negSucc 38663827730, Int.negSucc 85337560305, Int.negSucc 62791767206,
    Int.negSucc 33187738837, Int.ofNat 14066928611, Int.ofNat 28773110612, Int.ofNat 8210345503, Int.negSucc 1021687155, Int.negSucc 3411228337, Int.negSucc 1861653562, Int.negSucc 423634771,
    Int.negSucc 89848846, Int.negSucc 5127520, Int.negSucc 250046, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 70454153075, Int.ofNat 69283369462, Int.ofNat 126467849547, Int.ofNat 47436837445, Int.ofNat 82846156051, Int.ofNat 3066955802, Int.ofNat 10310560924, Int.negSucc 63362842867,
    Int.negSucc 86929508446, Int.negSucc 146607080350, Int.negSucc 195913836670, Int.negSucc 231897118418, Int.negSucc 291049258612, Int.negSucc 291885669728, Int.negSucc 335809213659, Int.negSucc 290994450655,
    Int.negSucc 295647813866, Int.negSucc 203446658053, Int.negSucc 163261002787, Int.negSucc 42962257141, Int.ofNat 16157457398, Int.ofNat 118318810792, Int.ofNat 149024933417, Int.ofNat 180306594485,
    Int.ofNat 153095909320, Int.ofNat 103744567788, Int.ofNat 45578712719, Int.negSucc 23624611024, Int.negSucc 47543430477, Int.negSucc 65376868369, Int.negSucc 34841392416, Int.negSucc 11335614415,
    Int.ofNat 12550658305, Int.ofNat 20351349835, Int.ofNat 4928974764, Int.negSucc 1342128529, Int.negSucc 2777162853, Int.negSucc 1521737006, Int.negSucc 350399690, Int.negSucc 76376693,
    Int.negSucc 4464821, Int.negSucc 223445, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 101665399926, Int.negSucc 205164086907, Int.negSucc 209257774006, Int.negSucc 220666424500, Int.negSucc 225352381119, Int.negSucc 247461355395, Int.negSucc 246208271561, Int.negSucc 276523747529,
    Int.negSucc 262026786635, Int.negSucc 293718259828, Int.negSucc 258800695208, Int.negSucc 281591593126, Int.negSucc 221307566936, Int.negSucc 225285323105, Int.negSucc 140752258385, Int.negSucc 123013815617,
    Int.negSucc 26209005615, Int.ofNat 3091802218, Int.ofNat 87325802907, Int.ofNat 106409206297, Int.ofNat 147896782644, Int.ofNat 137442781376, Int.ofNat 121129706298, Int.ofNat 84583298916,
    Int.ofNat 31276661665, Int.negSucc 459970586, Int.negSucc 42491303217, Int.negSucc 39946237640, Int.negSucc 41684324653, Int.negSucc 16042195229, Int.ofNat 808682177, Int.ofNat 9942963625,
    Int.ofNat 13396476990, Int.ofNat 2469956452, Int.negSucc 1481455464, Int.negSucc 2173065297, Int.negSucc 1190792277, Int.negSucc 276871187, Int.negSucc 62002428, Int.negSucc 3714193,
    Int.negSucc 190859, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 124666854655, Int.negSucc 215634148404, Int.negSucc 247249471091, Int.negSucc 209629408967, Int.negSucc 239381495476, Int.negSucc 195026589744, Int.negSucc 221293615599, Int.negSucc 167414573613,
    Int.negSucc 187165601221, Int.negSucc 122464199604, Int.negSucc 132675981760, Int.negSucc 59280227782, Int.negSucc 59309068282, Int.ofNat 15309004073, Int.ofNat 21394821117, Int.ofNat 83949893389,
    Int.ofNat 87291466726, Int.ofNat 121961832290, Int.ofNat 113349928558, Int.ofNat 110228548030, Int.ofNat 88262746373, Int.ofNat 53741360375, Int.ofNat 30024663058, Int.negSucc 11110841839,
    Int.negSucc 19028982406, Int.negSucc 39491990792, Int.negSucc 26685377480, Int.negSucc 21445037417, Int.negSucc 5083897990, Int.ofNat 5851365697, Int.ofNat 6985594387, Int.ofNat 8085013608,
    Int.ofNat 830097513, Int.negSucc 1449124951, Int.negSucc 1632475943, Int.negSucc 891726547, Int.negSucc 208943647, Int.negSucc 48057369, Int.negSucc 2951234, Int.negSucc 155803,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29913904588, Int.negSucc 98445179260, Int.negSucc 54475699981, Int.negSucc 87358306430, Int.negSucc 38477955217, Int.negSucc 65087983346, Int.negSucc 12401095002, Int.negSucc 32294872544,
    Int.ofNat 21600866659, Int.ofNat 8119190656, Int.ofNat 58407706331, Int.ofNat 49553583911, Int.ofNat 89181558210, Int.ofNat 81562554616, Int.ofNat 102737829302, Int.ofNat 92628844270,
    Int.ofNat 90331622549, Int.ofNat 76427568495, Int.ofNat 52983643702, Int.ofNat 38900545122, Int.ofNat 6229745336, Int.negSucc 597002191, Int.negSucc 25538999301, Int.negSucc 20289789154,
    Int.negSucc 26994927135, Int.negSucc 14476950530, Int.negSucc 7725143651, Int.ofNat 111611901, Int.ofNat 6552949808, Int.ofNat 4288482400, Int.ofNat 4355150992, Int.negSucc 113670514,
    Int.negSucc 1287506305, Int.negSucc 1175993128, Int.negSucc 638761388, Int.negSucc 150553562, Int.negSucc 35554668, Int.negSucc 2239316, Int.negSucc 121526, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15099797515, Int.ofNat 58084294872, Int.ofNat 33343264646, Int.ofNat 62866983896, Int.ofNat 42142814211, Int.ofNat 71060607243, Int.ofNat 54604299853, Int.ofNat 79838652965,
    Int.ofNat 67219197098, Int.ofNat 85025796198, Int.ofNat 75175923550, Int.ofNat 81867236824, Int.ofNat 73480043040, Int.ofNat 66877793837, Int.ofNat 59251207606, Int.ofNat 40561425746,
    Int.ofNat 34508255175, Int.ofNat 9494873648, Int.ofNat 7340079758, Int.negSucc 14919350904, Int.negSucc 11157449091, Int.negSucc 22773180040, Int.negSucc 14296760008, Int.negSucc 14035009209,
    Int.negSucc 6107755695, Int.negSucc 400395544, Int.ofNat 1737153792, Int.ofNat 5198348406, Int.ofNat 2204578210, Int.ofNat 1973087657, Int.negSucc 542981221, Int.negSucc 1053111164,
    Int.negSucc 811343108, Int.negSucc 437459117, Int.negSucc 103541220, Int.negSucc 25100226, Int.negSucc 1622075, Int.negSucc 90549, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 34670209968, Int.ofNat 62056326847, Int.ofNat 68844644138, Int.ofNat 62233089054, Int.ofNat 66942283001, Int.ofNat 61685169623, Int.ofNat 62516316766, Int.ofNat 58835849037,
    Int.ofNat 54168787264, Int.ofNat 51967915473, Int.ofNat 40987402614, Int.ofNat 40116203568, Int.ofNat 23559784968, Int.ofNat 24123401508, Int.ofNat 4777655233, Int.ofNat 7238190816,
    Int.negSucc 10422106527, Int.negSucc 5653251654, Int.negSucc 17134566933, Int.negSucc 10586500537, Int.negSucc 13906574694, Int.negSucc 7645352754, Int.negSucc 4922862334, Int.negSucc 1660368007,
    Int.ofNat 2303698466, Int.ofNat 1602229305, Int.ofNat 3320077036, Int.ofNat 826676712, Int.ofNat 618213080, Int.negSucc 643949585, Int.negSucc 799479508, Int.negSucc 535418155,
    Int.negSucc 286271065, Int.negSucc 67939388, Int.negSucc 16902009, Int.negSucc 1121292, Int.negSucc 64429, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18855051933, Int.ofNat 31138045988, Int.ofNat 36754070206, Int.ofNat 28625430524, Int.ofNat 33794361356, Int.ofNat 23594172477, Int.ofNat 28656391444, Int.ofNat 16221240878,
    Int.ofNat 21360763048, Int.ofNat 7176880041, Int.ofNat 12488330171, Int.negSucc 2111860913, Int.ofNat 3429074323, Int.negSucc 9521946352, Int.negSucc 3784057614, Int.negSucc 12893101399,
    Int.negSucc 7271268902, Int.negSucc 11250765511, Int.negSucc 6515092484, Int.negSucc 5909273161, Int.negSucc 3107294342, Int.negSucc 247895635, Int.ofNat 34188871, Int.ofNat 2460504563,
    Int.ofNat 908016695, Int.ofNat 1719417686, Int.ofNat 63321620, Int.negSucc 37531526, Int.negSucc 571474999, Int.negSucc 566236592, Int.negSucc 337532145, Int.negSucc 178886114,
    Int.negSucc 42512478, Int.negSucc 10851483, Int.negSucc 739405, Int.negSucc 43763, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 300411359, Int.ofNat 14738974037, Int.negSucc 123601180, Int.ofNat 13459288166, Int.negSucc 2168007927, Int.ofNat 10987432799, Int.negSucc 5128166609, Int.ofNat 7570232502,
    Int.negSucc 8301105458, Int.ofNat 3705063743, Int.negSucc 10736863928, Int.ofNat 151980563, Int.negSucc 11462583065, Int.negSucc 2240559047, Int.negSucc 9909168992, Int.negSucc 2919194545,
    Int.negSucc 6386747502, Int.negSucc 2041032443, Int.negSucc 2228735874, Int.negSucc 544628536, Int.ofNat 784498321, Int.ofNat 409481003, Int.ofNat 1608074144, Int.ofNat 343702669,
    Int.ofNat 774866751, Int.negSucc 193442122, Int.negSucc 181281568, Int.negSucc 399689877, Int.negSucc 348980571, Int.negSucc 197355281, Int.negSucc 104682516, Int.negSucc 25208070,
    Int.negSucc 6628843, Int.negSucc 464902, Int.negSucc 28365, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r0_e0_M : List (List Int) := c2_LHB_4_r0_e0_p0 ++ c2_LHB_4_r0_e0_p1 ++ c2_LHB_4_r0_e0_p2 ++ c2_LHB_4_r0_e0_p3 ++ c2_LHB_4_r0_e0_p4 ++ c2_LHB_4_r0_e0_p5 ++ c2_LHB_4_r0_e0_p6
private def c2_LHB_4_r0_e0 : List (List Int) × Nat := (c2_LHB_4_r0_e0_M, 27355059032108097)
private def c2_LHB_4_r0 : List (List (List Int) × Nat) := [c2_LHB_4_r0_e0]

private def c2_LHB_4_r1_e0_p0 : List (List Int) := [
  [
    Int.negSucc 789111894500807050, Int.ofNat 910493955566061931, Int.ofNat 534764697159654086, Int.negSucc 1614918012608203952, Int.ofNat 1631189483842742334, Int.negSucc 818157300544690265, Int.negSucc 66805625073622376, Int.ofNat 477020051746011846,
    Int.negSucc 400414596200937956, Int.ofNat 141440874041460615, Int.ofNat 42214101317591767, Int.negSucc 89787332557029677, Int.ofNat 62933976203133964, Int.negSucc 27635327699719576, Int.ofNat 8233629659049104, Int.negSucc 1698140963825801,
    Int.ofNat 300090592915377, Int.negSucc 85087095045767, Int.ofNat 20902992922814, Int.ofNat 8578583394008, Int.negSucc 8762211114296, Int.negSucc 593782954718, Int.ofNat 3305691839892, Int.negSucc 565530215043,
    Int.negSucc 1291725749868, Int.ofNat 613426478850, Int.ofNat 562881647310, Int.negSucc 575035422794, Int.ofNat 110157351300, Int.ofNat 382214171436, Int.negSucc 200738203597, Int.ofNat 89547260408,
    Int.ofNat 97676062863, Int.negSucc 147497850840, Int.ofNat 63691941999, Int.negSucc 74722463140, Int.negSucc 205371218074, Int.ofNat 82902582696, Int.ofNat 17499422121, Int.negSucc 151297321764,
    Int.ofNat 109636073092, Int.ofNat 199189097748, Int.negSucc 52328054228, Int.negSucc 48064659341, Int.ofNat 147970461919, Int.ofNat 42143829417, Int.negSucc 220442951814, Int.negSucc 200993228514,
    Int.ofNat 43392988315, Int.ofNat 174492045404, Int.ofNat 102943745171, Int.negSucc 16028630591, Int.negSucc 58098556714, Int.negSucc 34380112744, Int.negSucc 3074214432, Int.ofNat 9066683180,
    Int.ofNat 6905168552, Int.ofNat 2072151512, Int.negSucc 472283731, Int.negSucc 903801320, Int.negSucc 567319100, Int.negSucc 241988073, Int.negSucc 73226935, Int.negSucc 15855040,
    Int.negSucc 1144954, Int.ofNat 667456, Int.ofNat 436749, Int.ofNat 149462, Int.ofNat 41402, Int.ofNat 9170, Int.ofNat 1801, Int.ofNat 299,
    Int.ofNat 45, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 446037508465000682, Int.ofNat 1669603836220165215, Int.negSucc 3203759958974234550, Int.ofNat 3920934411826630866, Int.negSucc 3025346819374728949, Int.ofNat 1139992124270017908, Int.ofNat 462995253223792630, Int.negSucc 1032370723188007808,
    Int.ofNat 740751200045034324, Int.negSucc 209027615295919008, Int.negSucc 119957084935978973, Int.ofNat 182928695908637030, Int.negSucc 118230125388597390, Int.ofNat 48921935764146761, Int.negSucc 13638217243571828, Int.ofNat 2577937902043634,
    Int.negSucc 441239618438041, Int.ofNat 143159238124842, Int.negSucc 33589142481837, Int.negSucc 19877157827079, Int.ofNat 16235263779612, Int.ofNat 2585838023309, Int.negSucc 7585465115171, Int.ofNat 1390699679281,
    Int.ofNat 2505991859134, Int.negSucc 1431172128274, Int.negSucc 278566806828, Int.ofNat 590364902078, Int.ofNat 342259438365, Int.negSucc 165786284877, Int.negSucc 167586694441, Int.ofNat 604146238384,
    Int.negSucc 100583215185, Int.negSucc 435508564469, Int.ofNat 370442737216, Int.negSucc 156394681206, Int.negSucc 551286732256, Int.ofNat 209573427914, Int.ofNat 95706832636, Int.negSucc 334055394993,
    Int.ofNat 201137855245, Int.ofNat 416053265262, Int.negSucc 105776705295, Int.negSucc 99177053962, Int.ofNat 298491079601, Int.ofNat 78343632279, Int.negSucc 440956068975, Int.negSucc 399744047514,
    Int.ofNat 89186602832, Int.ofNat 351267209359, Int.ofNat 203206987345, Int.negSucc 33603135624, Int.negSucc 116154312026, Int.negSucc 68447017402, Int.negSucc 5593850558, Int.ofNat 18122493297,
    Int.ofNat 13798286176, Int.ofNat 4067513646, Int.negSucc 978238898, Int.negSucc 1795404664, Int.negSucc 1139179702, Int.negSucc 474149298, Int.negSucc 147339478, Int.negSucc 30071828,
    Int.negSucc 2528815, Int.ofNat 1457439, Int.ofNat 839948, Int.ofNat 303055, Int.ofNat 80259, Int.ofNat 18350, Int.ofNat 3489, Int.ofNat 595,
    Int.ofNat 87, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3696732141278022515, Int.negSucc 7028358945278878879, Int.ofNat 5846271938100039708, Int.negSucc 3841843789938796336, Int.ofNat 1473527467875421346, Int.ofNat 438220271516573985, Int.negSucc 1289457983396820696, Int.ofNat 1128715794334468629,
    Int.negSucc 511098621002715905, Int.negSucc 6748692472532773, Int.ofNat 209065106195792802, Int.negSucc 183027922448270374, Int.ofNat 93174824905967868, Int.negSucc 30764154678037549, Int.ofNat 6141375804098651, Int.negSucc 578879702149266,
    Int.ofNat 94202119243402, Int.negSucc 89369710568149, Int.ofNat 13283533135441, Int.ofNat 25524494187865, Int.negSucc 14360886008680, Int.negSucc 4605530847433, Int.ofNat 6500166308538, Int.ofNat 146233010266,
    Int.negSucc 2916853874858, Int.ofNat 855719672649, Int.ofNat 1372686289391, Int.negSucc 1070548583276, Int.ofNat 97928932516, Int.ofNat 750707613362, Int.negSucc 330636444908, Int.ofNat 164164792609,
    Int.ofNat 145189020002, Int.negSucc 264389030573, Int.ofNat 139521442560, Int.negSucc 186740143960, Int.negSucc 399167821520, Int.ofNat 188730728889, Int.ofNat 18713111693, Int.negSucc 301912880881,
    Int.ofNat 239253258222, Int.ofNat 391307442658, Int.negSucc 117416897130, Int.negSucc 86642375948, Int.ofNat 299909660087, Int.ofNat 67797270619, Int.negSucc 451101148056, Int.negSucc 390654255680,
    Int.ofNat 102432892588, Int.ofNat 351207340917, Int.ofNat 198113503582, Int.negSucc 38265849318, Int.negSucc 116831436491, Int.negSucc 66664522877, Int.negSucc 4551291280, Int.ofNat 18475648316,
    Int.ofNat 13558178248, Int.ofNat 3884686436, Int.negSucc 1044117995, Int.negSucc 1809836724, Int.negSucc 1112656795, Int.negSucc 467656538, Int.negSucc 139423404, Int.negSucc 29401234,
    Int.negSucc 1820947, Int.ofNat 1389900, Int.ofNat 854215, Int.ofNat 288050, Int.ofNat 78556, Int.ofNat 17264, Int.ofNat 3350, Int.ofNat 553,
    Int.ofNat 82, Int.ofNat 9, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3470627751738581736, Int.ofNat 5877373659263151989, Int.negSucc 3200729769744842272, Int.ofNat 160197706324400935, Int.ofNat 1973552726526862114, Int.negSucc 2592334019099281833, Int.ofNat 1964089747882315896, Int.negSucc 873463830147264975,
    Int.ofNat 25221446093248791, Int.ofNat 320657400992371231, Int.negSucc 297477757489309520, Int.ofNat 154775512891077614, Int.negSucc 47471055945739123, Int.ofNat 4330792942313800, Int.ofNat 3155939479546647, Int.negSucc 1448899060429750,
    Int.ofNat 156522571570770, Int.ofNat 48075008111817, Int.ofNat 14082344354354, Int.negSucc 32609393512841, Int.ofNat 8552223804406, Int.ofNat 8983953292338, Int.negSucc 6826279945148, Int.negSucc 1114900741515,
    Int.ofNat 2928080067053, Int.negSucc 545294023513, Int.negSucc 747751523434, Int.ofNat 369202933447, Int.ofNat 659779800947, Int.negSucc 196399904755, Int.negSucc 297080938802, Int.ofNat 665123592227,
    Int.negSucc 90597030383, Int.negSucc 466630469888, Int.ofNat 365156551002, Int.negSucc 165272829019, Int.negSucc 531572107479, Int.ofNat 220530102245, Int.ofNat 73257543361, Int.negSucc 317772530985,
    Int.ofNat 233148267473, Int.ofNat 397026201857, Int.negSucc 127155189380, Int.negSucc 79548190376, Int.ofNat 305052319254, Int.ofNat 44766633284, Int.negSucc 460639837130, Int.negSucc 375744288821,
    Int.ofNat 119906036663, Int.ofNat 354901955842, Int.ofNat 187612582691, Int.negSucc 45920720433, Int.negSucc 117158373977, Int.negSucc 64187240095, Int.negSucc 2460978632, Int.ofNat 18768000590,
    Int.ofNat 13268786360, Int.ofNat 3558588328, Int.negSucc 1173232665, Int.negSucc 1796655606, Int.negSucc 1094052096, Int.negSucc 442604969, Int.negSucc 133164042, Int.negSucc 25828177,
    Int.negSucc 1554442, Int.ofNat 1525922, Int.ofNat 809149, Int.ofNat 279201, Int.ofNat 72560, Int.ofNat 16157, Int.ofNat 3028, Int.ofNat 503,
    Int.ofNat 72, Int.ofNat 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 674739083809411690, Int.ofNat 2178781822151413831, Int.negSucc 3997852579336813406, Int.ofNat 5360354753850833321, Int.negSucc 5207887788086009906, Int.ofNat 3610378941715788344, Int.negSucc 1529556431617683616, Int.negSucc 26921647958011864,
    Int.ofNat 659558687668012557, Int.negSucc 599837385108792407, Int.ofNat 302605100511032141, Int.negSucc 74498691713942172, Int.negSucc 15043837205625602, Int.ofNat 22709644497585708, Int.negSucc 10148030421525960, Int.ofNat 2244967839206868,
    Int.negSucc 98722179156198, Int.negSucc 32560744965338, Int.negSucc 45934809353118, Int.ofNat 35637524539737, Int.ofNat 134322075796, Int.negSucc 12939501482224, Int.ofNat 4120815125891, Int.ofNat 3938808207820,
    Int.negSucc 3214445685510, Int.negSucc 446709880019, Int.ofNat 1908475604917, Int.negSucc 688076690917, Int.negSucc 235346971357, Int.ofNat 634562325087, Int.negSucc 105823828307, Int.ofNat 145179732269,
    Int.negSucc 19658729539, Int.negSucc 178196011574, Int.ofNat 182545259660, Int.negSucc 295736393233, Int.negSucc 365585707467, Int.ofNat 254455123114, Int.negSucc 28412708050, Int.negSucc 296141820710,
    Int.ofNat 296053227366, Int.ofNat 366483677215, Int.negSucc 152806207987, Int.negSucc 56360621120, Int.ofNat 308159760006, Int.ofNat 16623615531, Int.negSucc 477949884568, Int.negSucc 353468534888,
    Int.ofNat 148056095741, Int.ofNat 355052324946, Int.ofNat 173852630330, Int.negSucc 56027259936, Int.negSucc 117778619776, Int.negSucc 60149399683, Int.ofNat 37339273, Int.ofNat 19303387014,
    Int.ofNat 12740738583, Int.ofNat 3123956099, Int.negSucc 1316632829, Int.negSucc 1804379283, Int.negSucc 1045144688, Int.negSucc 420237169, Int.negSucc 119641381, Int.negSucc 23104553,
    Int.negSucc 604577, Int.ofNat 1508025, Int.ofNat 792761, Int.ofNat 256353, Int.ofNat 66800, Int.ofNat 14336, Int.ofNat 2679, Int.ofNat 432,
    Int.ofNat 61, Int.ofNat 7, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4509328478486093933, Int.negSucc 9090587699292448442, Int.ofNat 8880151124001808514, Int.negSucc 7609204521199419966, Int.ofNat 5091232354607645761, Int.negSucc 2089946524287988389, Int.negSucc 253938898974315739, Int.ofNat 1291864896838122182,
    Int.negSucc 1204977890511808458, Int.ofNat 643727611078628788, Int.negSucc 161524782727382465, Int.negSucc 52683834706536762, Int.ofNat 76176959595863662, Int.negSucc 39471235097073323, Int.ofNat 11310862326786880, Int.negSucc 1322899442059414,
    Int.negSucc 175159054015746, Int.negSucc 9965934280254, Int.ofNat 83279717080471, Int.negSucc 31181086178152, Int.negSucc 13927906105043, Int.ofNat 16802469534336, Int.negSucc 1529026926932, Int.negSucc 5653892636138,
    Int.ofNat 2359489502572, Int.ofNat 1487653260002, Int.negSucc 1259611613599, Int.negSucc 306011560118, Int.ofNat 1188841040665, Int.negSucc 123913435937, Int.negSucc 546022421073, Int.ofNat 711327791622,
    Int.negSucc 47011369700, Int.negSucc 494565091652, Int.ofNat 322574303710, Int.negSucc 185822641249, Int.negSucc 467305236970, Int.ofNat 233063121500, Int.ofNat 19604679274, Int.negSucc 273745869994,
    Int.ofNat 294916422212, Int.ofNat 349535233386, Int.negSucc 164798504145, Int.negSucc 36126576431, Int.ofNat 310746556392, Int.negSucc 25435990197, Int.negSucc 492301591843, Int.negSucc 321629548993,
    Int.ofNat 178530683270, Int.ofNat 356452803752, Int.ofNat 154732590404, Int.negSucc 68702411068, Int.negSucc 117310108733, Int.negSucc 55259446575, Int.ofNat 3379546644, Int.ofNat 19667107828,
    Int.ofNat 12098440684, Int.ofNat 2579478399, Int.negSucc 1510237913, Int.negSucc 1776421490, Int.negSucc 1001084006, Int.negSucc 382658885, Int.negSucc 107474828, Int.negSucc 18499409,
    Int.ofNat 6861, Int.ofNat 1588010, Int.ofNat 738000, Int.ofNat 234734, Int.ofNat 58785, Int.ofNat 12424, Int.ofNat 2258, Int.ofNat 356,
    Int.ofNat 49, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4422666723338345617, Int.ofNat 8370584947730768062, Int.negSucc 6862224541255249528, Int.ofNat 4341884233837132216, Int.negSucc 1359162279900929921, Int.negSucc 1099215243512863125, Int.ofNat 2251633341528158486, Int.negSucc 2069234459424522993,
    Int.ofNat 1188811658521907057, Int.negSucc 346256719057759440, Int.negSucc 93593133703539172, Int.ofNat 175984623228172527, Int.negSucc 107783468889614697, Int.ofNat 37703275362960389, Int.negSucc 6338954414841412, Int.negSucc 465578683010566,
    Int.ofNat 298272902315215, Int.ofNat 126009299543589, Int.negSucc 110837521127689, Int.ofNat 10786146424713, Int.ofNat 29722964795698, Int.negSucc 16645981809035, Int.negSucc 4999312617447, Int.ofNat 8535422543436,
    Int.negSucc 1408658407974, Int.negSucc 2733490876565, Int.ofNat 1978563027642, Int.ofNat 293035884011, Int.negSucc 583675861321, Int.ofNat 216537534156, Int.ofNat 261227640194, Int.ofNat 203896874956,
    Int.negSucc 319665781821, Int.negSucc 64681813808, Int.ofNat 269240258641, Int.negSucc 457577156589, Int.negSucc 314188991156, Int.ofNat 348218819960, Int.negSucc 98250496079, Int.negSucc 272853910832,
    Int.ofNat 377474150480, Int.ofNat 313855917292, Int.negSucc 200460601648, Int.negSucc 1266693968, Int.ofNat 308899528035, Int.negSucc 72654157056, Int.negSucc 509058516900, Int.negSucc 281987283405,
    Int.ofNat 218474296968, Int.ofNat 352166804518, Int.ofNat 131049221746, Int.negSucc 82405372147, Int.negSucc 116313589487, Int.negSucc 48745385479, Int.ofNat 6936030413, Int.ofNat 20048344543,
    Int.ofNat 11213511593, Int.ofNat 1930711890, Int.negSucc 1685151813, Int.negSucc 1759030554, Int.negSucc 929529413, Int.negSucc 346770711, Int.negSucc 90873260, Int.negSucc 14528550,
    Int.ofNat 871029, Int.ofNat 1577920, Int.ofNat 683991, Int.ofNat 207488, Int.ofNat 50283, Int.ofNat 10367, Int.ofNat 1818, Int.ofNat 282,
    Int.ofNat 36, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1220735850510345754, Int.negSucc 1954651818803228149, Int.ofNat 606836943478576128, Int.ofNat 1197852916115476551, Int.negSucc 2760159242028494495, Int.ofNat 3398624528075817652, Int.negSucc 2912276809933020640, Int.ofNat 1727905172991243186,
    Int.negSucc 550693981424531546, Int.negSucc 143522067688006360, Int.ofNat 321677812773275005, Int.negSucc 225760365740428204, Int.ofNat 92656671561633490, Int.negSucc 19799695789593706, Int.negSucc 683116230022027, Int.ofNat 1422080793283745,
    Int.ofNat 14898983825072, Int.negSucc 276184089360680, Int.ofNat 98658946664836, Int.ofNat 24990971343274, Int.negSucc 43521082564260, Int.ofNat 11296548662119, Int.ofNat 11520390897560, Int.negSucc 8481435442001,
    Int.negSucc 1542806539773, Int.ofNat 4143800079933, Int.negSucc 790813342341, Int.negSucc 1588674564886, Int.ofNat 1544059360905, Int.ofNat 258762067533, Int.negSucc 804657879713, Int.ofNat 585829689301,
    Int.ofNat 43507484005, Int.negSucc 438361562845, Int.ofNat 191311728321, Int.negSucc 230939675360, Int.negSucc 315476539758, Int.ofNat 232791563317, Int.negSucc 78313982209, Int.negSucc 183410203008,
    Int.ofNat 378497829359, Int.ofNat 258640969643, Int.negSucc 206394241868, Int.ofNat 35935337112, Int.ofNat 299621563440, Int.negSucc 134778193332, Int.negSucc 518803962111, Int.negSucc 227662740955,
    Int.ofNat 257100149261, Int.ofNat 344906326261, Int.ofNat 102683477069, Int.negSucc 97612739546, Int.negSucc 113209912777, Int.negSucc 41276555857, Int.ofNat 10948676389, Int.ofNat 20100658381,
    Int.ofNat 10140418634, Int.ofNat 1233681236, Int.negSucc 1887439562, Int.negSucc 1697601195, Int.negSucc 859018126, Int.negSucc 301288789, Int.negSucc 75237577, Int.negSucc 10057368,
    Int.ofNat 1548363, Int.ofNat 1542967, Int.ofNat 619404, Int.ofNat 176840, Int.ofNat 41933, Int.ofNat 8200, Int.ofNat 1420, Int.ofNat 207,
    Int.ofNat 26, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 1672258099686881657, Int.negSucc 3526884465988166765, Int.ofNat 3949356794208712047, Int.negSucc 4272059262572753284, Int.ofNat 4092398193968398359, Int.negSucc 3220378783094822591, Int.ofNat 1873996099114380877, Int.negSucc 565481276572407482,
    Int.negSucc 260038403515392180, Int.ofNat 503987447759455849, Int.negSucc 381465696503168134, Int.ofNat 176050171932653991, Int.negSucc 44573295831999917, Int.negSucc 391012402932898, Int.ofNat 4150020030050698, Int.negSucc 625875031916397,
    Int.negSucc 556046332299642, Int.ofNat 311317312594814, Int.negSucc 24367599598872, Int.negSucc 68261585002808, Int.ofNat 46980340124016, Int.ofNat 1560910521698, Int.negSucc 19517678217877, Int.ofNat 7599821503589,
    Int.ofNat 4354359179183, Int.negSucc 4471555586194, Int.ofNat 327950781165, Int.ofNat 1793024339933, Int.negSucc 424715563343, Int.negSucc 668386949223, Int.ofNat 604974354772, Int.ofNat 454583874040,
    Int.negSucc 708197868683, Int.ofNat 4174177288, Int.ofNat 391529257147, Int.negSucc 611644476581, Int.negSucc 251050194142, Int.ofNat 428949646677, Int.negSucc 169673355242, Int.negSucc 208494251527,
    Int.ofNat 455641706379, Int.ofNat 220145051023, Int.negSucc 238799580986, Int.ofNat 80041789950, Int.ofNat 280873485556, Int.negSucc 199694052346, Int.negSucc 521463581691, Int.negSucc 166488198670,
    Int.ofNat 301390726337, Int.ofNat 329581470709, Int.ofNat 68838066884, Int.negSucc 111611929451, Int.negSucc 108510143080, Int.negSucc 32360034444, Int.ofNat 14829611113, Int.ofNat 19886091152,
    Int.ofNat 8858605421, Int.ofNat 456926903, Int.negSucc 2030346229, Int.negSucc 1634368077, Int.negSucc 767731985, Int.negSucc 256607609, Int.negSucc 58738540, Int.negSucc 5938703,
    Int.ofNat 2037886, Int.ofNat 1494242, Int.ofNat 533174, Int.ofNat 149139, Int.ofNat 32800, Int.ofNat 6381, Int.ofNat 1022, Int.ofNat 149,
    Int.ofNat 17, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2226946574988988964, Int.ofNat 4378574403177552971, Int.negSucc 4100516771859910680, Int.ofNat 3506928240790279740, Int.negSucc 2544281219131967065, Int.ofNat 1344123215435114275, Int.negSucc 223012662820194832, Int.negSucc 495392803091875604,
    Int.ofNat 697737964976676779, Int.negSucc 533612331361126569, Int.ofNat 265063848497329189, Int.negSucc 75107300011212863, Int.ofNat 95945227745792, Int.ofNat 8946216284647461, Int.negSucc 2228026686598908, Int.negSucc 962056589681787,
    Int.ofNat 759539581235828, Int.negSucc 150452786450404, Int.negSucc 77208736761474, Int.ofNat 92936138672451, Int.negSucc 33466661710895, Int.negSucc 19683359111762, Int.ofNat 23115224416730, Int.negSucc 1612393013043,
    Int.negSucc 8676281655116, Int.ofNat 4612836133660, Int.ofNat 1705428575913, Int.negSucc 2820691201591, Int.ofNat 989810426931, Int.ofNat 977303992960, Int.negSucc 746099822959, Int.ofNat 118060179611,
    Int.ofNat 113325983878, Int.negSucc 180418475203, Int.negSucc 57384227829, Int.negSucc 328985060226, Int.negSucc 41178266178, Int.ofNat 210313895935, Int.negSucc 223580746252, Int.negSucc 33187646313,
    Int.ofNat 463081792432, Int.ofNat 114319542895, Int.negSucc 229892480264, Int.ofNat 134002491117, Int.ofNat 247149793115, Int.negSucc 277329114899, Int.negSucc 512017475639, Int.negSucc 86542390785,
    Int.ofNat 338767916303, Int.ofNat 305869742351, Int.ofNat 32377532004, Int.negSucc 125102147512, Int.negSucc 100796356163, Int.negSucc 22661730991, Int.ofNat 18582473759, Int.ofNat 19197664539,
    Int.ofNat 7351318714, Int.negSucc 277932268, Int.negSucc 2169992550, Int.negSucc 1525076267, Int.negSucc 674520243, Int.negSucc 209753133, Int.negSucc 42801189, Int.negSucc 2651921,
    Int.ofNat 2514295, Int.ofNat 1332549, Int.ofNat 462604, Int.ofNat 116261, Int.ofNat 25641, Int.ofNat 4517, Int.ofNat 731, Int.ofNat 95,
    Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1114272243531624380, Int.negSucc 2092462742943634286, Int.ofNat 1690367909564779885, Int.negSucc 1059919478715143029, Int.ofNat 309948446770335979, Int.ofNat 370896709373800775, Int.negSucc 783747654600610436, Int.ofNat 839140236590754840,
    Int.negSucc 620459626462783798, Int.ofNat 318885243020586328, Int.negSucc 95902793956069912, Int.negSucc 1096732705439209, Int.ofNat 15108003219345698, Int.negSucc 4688963562488888, Int.negSucc 1499838595242205, Int.ofNat 1553808893842134,
    Int.negSucc 383412901967128, Int.negSucc 87692346260615, Int.ofNat 139102137607726, Int.negSucc 86898524512722, Int.ofNat 5054043812122, Int.ofNat 37318567480485, Int.negSucc 20976964561574, Int.negSucc 5826212183587,
    Int.ofNat 10560861454465, Int.negSucc 1915301898954, Int.negSucc 3340722439766, Int.ofNat 2564861498808, Int.ofNat 870607403536, Int.negSucc 1736972773687, Int.ofNat 522028218996, Int.ofNat 903064754833,
    Int.negSucc 969818069350, Int.negSucc 72223826603, Int.ofNat 469742965435, Int.negSucc 637484707215, Int.negSucc 173205455932, Int.ofNat 417524964642, Int.negSucc 205909820408, Int.negSucc 70413453908,
    Int.ofNat 482946418555, Int.ofNat 76885215855, Int.negSucc 233965469860, Int.ofNat 177512640587, Int.ofNat 195357370511, Int.negSucc 350654956519, Int.negSucc 481721628666, Int.negSucc 4037611061,
    Int.ofNat 373818980485, Int.ofNat 272867596270, Int.negSucc 8817442045, Int.negSucc 134576959749, Int.negSucc 90555095267, Int.negSucc 12160395564, Int.ofNat 21720199567, Int.ofNat 17987110623,
    Int.ofNat 5741274665, Int.negSucc 1039104753, Int.negSucc 2215215737, Int.negSucc 1403621433, Int.negSucc 572270624, Int.negSucc 163222861, Int.negSucc 29470180, Int.ofNat 601720,
    Int.ofNat 2507507, Int.ofNat 1226969, Int.ofNat 363026, Int.ofNat 92222, Int.ofNat 17964, Int.ofNat 3230, Int.ofNat 457, Int.ofNat 61,
    Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 37176029906132764, Int.negSucc 148778647405599151, Int.ofNat 350875416491630468, Int.negSucc 616788099372441864, Int.ofNat 847302994600359847, Int.negSucc 939254009950755634, Int.ofNat 840489532756559092, Int.negSucc 591132411699171366,
    Int.ofNat 304589043495835727, Int.negSucc 91984323762360157, Int.negSucc 5675202268466158, Int.ofNat 20346472151689840, Int.negSucc 6842554578655147, Int.negSucc 2238758346198436, Int.ofNat 2664997226194514, Int.negSucc 729659664193403,
    Int.negSucc 135824050051635, Int.ofNat 192890924837083, Int.negSucc 132020505067535, Int.ofNat 52384002848311, Int.ofNat 31731236083577, Int.negSucc 47521301931960, Int.ofNat 9573381327925, Int.ofNat 15839033613335,
    Int.negSucc 11015207001040, Int.negSucc 737967193112, Int.ofNat 4982316361975, Int.negSucc 2088836394374, Int.negSucc 910377377129, Int.ofNat 1434798333663, Int.ofNat 75728389714, Int.negSucc 637998208184,
    Int.negSucc 34928929027, Int.ofNat 334448913202, Int.negSucc 353433299850, Int.negSucc 501510113645, Int.ofNat 323185274493, Int.ofNat 172577284731, Int.negSucc 379853095351, Int.ofNat 163878195505,
    Int.ofNat 505785652282, Int.negSucc 69977328134, Int.negSucc 204622656680, Int.ofNat 235110464460, Int.ofNat 125836444153, Int.negSucc 426839480526, Int.negSucc 435692372296, Int.ofNat 96054464928,
    Int.ofNat 395199127692, Int.ofNat 226662724501, Int.negSucc 48560263766, Int.negSucc 140656828798, Int.negSucc 77095528241, Int.negSucc 1539504163, Int.ofNat 24034435904, Int.ofNat 16267237535,
    Int.ofNat 3949129048, Int.negSucc 1653688059, Int.negSucc 2226275377, Int.negSucc 1246735206, Int.negSucc 467198781, Int.negSucc 122407433, Int.negSucc 16281162, Int.ofNat 2145407,
    Int.ofNat 2650198, Int.ofNat 984394, Int.ofNat 296199, Int.ofNat 64352, Int.ofNat 12935, Int.ofNat 1989, Int.ofNat 292, Int.ofNat 32,
    Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 450568049078079274, Int.ofNat 909581390305677225, Int.negSucc 922636301559606892, Int.ofNat 908248785499164371, Int.negSucc 829697075496808682, Int.ofNat 669268643866845324, Int.negSucc 448641362848764728, Int.ofNat 226135042642587653,
    Int.negSucc 63875440843165508, Int.negSucc 11871593090535379, Int.ofNat 21649433753162449, Int.negSucc 6996964245026220, Int.negSucc 3232900614928899, Int.ofNat 3774476093503533, Int.negSucc 1086138487247084, Int.negSucc 249389636678122,
    Int.ofNat 280519223535404, Int.negSucc 151725593078522, Int.ofNat 100639535461886, Int.negSucc 6420701864745, Int.negSucc 64189345453569, Int.ofNat 41338732565870, Int.ofNat 9474924416635, Int.negSucc 21678622540542,
    Int.ofNat 6077877753903, Int.ofNat 6109742440143, Int.negSucc 5690262527185, Int.ofNat 617808310868, Int.ofNat 2898191932026, Int.negSucc 1894603095726, Int.negSucc 336907351859, Int.ofNat 1183171387145,
    Int.negSucc 731195399454, Int.negSucc 310303431276, Int.ofNat 321119794877, Int.negSucc 398305736659, Int.negSucc 49120779180, Int.ofNat 219294015888, Int.negSucc 167948914406, Int.ofNat 163991758688,
    Int.ofNat 403228102309, Int.negSucc 104113198559, Int.negSucc 150504333115, Int.ofNat 258484080578, Int.ofNat 28104635070, Int.negSucc 486301408447, Int.negSucc 353823178649, Int.ofNat 189334969016,
    Int.ofNat 401959560363, Int.ofNat 173118685543, Int.negSucc 89376359149, Int.negSucc 140160750084, Int.negSucc 60964442934, Int.ofNat 8680344084, Int.ofNat 25249875497, Int.ofNat 13920555693,
    Int.ofNat 2245481376, Int.negSucc 2219722063, Int.negSucc 2131298702, Int.negSucc 1073565458, Int.negSucc 368666745, Int.negSucc 81778144, Int.negSucc 8102218, Int.ofNat 3978606,
    Int.ofNat 2241840, Int.ofNat 843611, Int.ofNat 207412, Int.ofNat 47046, Int.ofNat 7886, Int.ofNat 1275, Int.ofNat 152, Int.ofNat 17,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 340494404284416827, Int.negSucc 665091858106089739, Int.ofNat 615170436539470126, Int.negSucc 527461123618859091, Int.ofNat 404098280116683180, Int.negSucc 260508015246487414, Int.ofNat 125463102104795545, Int.negSucc 29134061541639007,
    Int.negSucc 14820815269093480, Int.ofNat 17570391472010950, Int.negSucc 4559616564486615, Int.negSucc 4220920843912005, Int.ofNat 4346384207453118, Int.negSucc 1241934486163150, Int.negSucc 407222001251405, Int.ofNat 390761364840910,
    Int.negSucc 143810021985437, Int.ofNat 121606495471770, Int.negSucc 66674882594396, Int.negSucc 54686348241235, Int.ofNat 82065605339033, Int.negSucc 16491135552766, Int.negSucc 29315883147121, Int.ofNat 20819813974413,
    Int.ofNat 1612724061373, Int.negSucc 8483435133169, Int.ofNat 4066324307348, Int.ofNat 1810919407592, Int.negSucc 2845997655810, Int.ofNat 482248206664, Int.ofNat 1577434055866, Int.negSucc 1119147350372,
    Int.negSucc 576386018474, Int.ofNat 890560451757, Int.negSucc 484328371600, Int.negSucc 684887419039, Int.ofNat 609369230154, Int.ofNat 139047437366, Int.negSucc 439022428613, Int.ofNat 346952180180,
    Int.ofNat 439905976513, Int.negSucc 237822932016, Int.negSucc 103211351644, Int.ofNat 284988038300, Int.negSucc 77404247840, Int.negSucc 526311911771, Int.negSucc 258977510105, Int.ofNat 288513599894,
    Int.ofNat 389876691783, Int.ofNat 105494066487, Int.negSucc 122917910586, Int.negSucc 133425935206, Int.negSucc 42722575371, Int.ofNat 17847789793, Int.ofNat 25063837157, Int.ofNat 11244516245,
    Int.ofNat 497906860, Int.negSucc 2554688035, Int.negSucc 1983130958, Int.negSucc 890266072, Int.negSucc 268527446, Int.negSucc 53089608, Int.ofNat 421297, Int.ofNat 3907987,
    Int.ofNat 2097662, Int.ofNat 598713, Int.ofNat 155513, Int.ofNat 28536, Int.ofNat 5092, Int.ofNat 654, Int.ofNat 83, Int.ofNat 6,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 140400682251296893, Int.ofNat 267935155157146617, Int.negSucc 230845506632652710, Int.ofNat 174695575336169291, Int.negSucc 109351871198708529, Int.ofNat 48666718554988422, Int.negSucc 6153975796827293, Int.negSucc 11798979111066838,
    Int.ofNat 10008086562606954, Int.negSucc 934041388894970, Int.negSucc 4611897463049157, Int.ofNat 4023004455862119, Int.negSucc 1072535006677893, Int.negSucc 525124960175090, Int.ofNat 457167803203023, Int.negSucc 121743830490374,
    Int.ofNat 120138714745934, Int.negSucc 133310847085805, Int.negSucc 13025309712948, Int.ofNat 114820656645748, Int.negSucc 61519376890260, Int.negSucc 25359713348270, Int.ofNat 40598842855772, Int.negSucc 9457968656887,
    Int.negSucc 10907281338452, Int.ofNat 10051244794267, Int.negSucc 1554667082226, Int.negSucc 3367114470094, Int.ofNat 3182457843366, Int.negSucc 33709801806, Int.negSucc 1457413634242, Int.ofNat 551718930484,
    Int.ofNat 176126884592, Int.negSucc 476588479107, Int.negSucc 225170296618, Int.ofNat 106189286161, Int.ofNat 173825411483, Int.negSucc 179192155942, Int.negSucc 48191645086, Int.ofNat 457531744670,
    Int.ofNat 190707625566, Int.negSucc 270284652822, Int.ofNat 17320639346, Int.ofNat 262699485884, Int.negSucc 212991938397, Int.negSucc 536678568815, Int.negSucc 120982447026, Int.ofNat 367036875659,
    Int.ofNat 350185067398, Int.ofNat 37474699723, Int.negSucc 150837788642, Int.negSucc 119249177570, Int.negSucc 23124238382, Int.ofNat 25092432734, Int.ofNat 23575964948, Int.ofNat 8089252266,
    Int.negSucc 923509208, Int.negSucc 2772741566, Int.negSucc 1755311567, Int.negSucc 694553223, Int.negSucc 190169231, Int.negSucc 24350194, Int.ofNat 3280653, Int.ofNat 4394656,
    Int.ofNat 1531645, Int.ofNat 466697, Int.ofNat 94390, Int.ofNat 18672, Int.ofNat 2585, Int.ofNat 361, Int.ofNat 33, Int.ofNat 2,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 34532828792559125, Int.negSucc 63928219260805370, Int.ofNat 49867199878569888, Int.negSucc 30728361977290884, Int.ofNat 12004188006269797, Int.ofNat 963169042482867, Int.negSucc 5440621702583227, Int.ofNat 2946235484136258,
    Int.ofNat 1724095074681246, Int.negSucc 4052201999580490, Int.ofNat 2987708639753078, Int.negSucc 698848989450731, Int.negSucc 520156813095544, Int.ofNat 434764078573894, Int.negSucc 118880637607266, Int.ofNat 136816053608848,
    Int.negSucc 196139743281038, Int.ofNat 40142414526655, Int.ofNat 136237653214729, Int.negSucc 120271135828492, Int.negSucc 2822513106709, Int.ofNat 59502331045023, Int.negSucc 29246275918215, Int.negSucc 8855125840174,
    Int.ofNat 16139517006909, Int.negSucc 5635640815489, Int.negSucc 3059391694391, Int.ofNat 5355435163591, Int.negSucc 1913941580965, Int.negSucc 1948193074291, Int.ofNat 2350096481580, Int.negSucc 531008864987,
    Int.negSucc 1212086974967, Int.ofNat 907913197900, Int.negSucc 236970867472, Int.negSucc 643402246357, Int.ofNat 542159057416, Int.ofNat 107507778014, Int.negSucc 241787186802, Int.ofNat 415736038335,
    Int.ofNat 204062770536, Int.negSucc 294046910221, Int.ofNat 68689716949, Int.ofNat 207633018564, Int.negSucc 330086543040, Int.negSucc 493684457550, Int.ofNat 15434754079, Int.ofNat 426849206848,
    Int.ofNat 292908121416, Int.negSucc 37818642979, Int.negSucc 165814444688, Int.negSucc 97905208182, Int.negSucc 4016455796, Int.ofNat 30000606810, Int.ofNat 20547247898, Int.ofNat 5034305565,
    Int.negSucc 2199537534, Int.negSucc 2742887641, Int.negSucc 1477292425, Int.negSucc 522627846, Int.negSucc 112038910, Int.negSucc 10039964, Int.ofNat 7024618, Int.ofNat 3394813,
    Int.ofNat 1266751, Int.ofNat 285403, Int.ofNat 63043, Int.ofNat 9414, Int.ofNat 1433, Int.ofNat 143, Int.ofNat 14, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 5102696094681610, Int.ofNat 9022345316322408, Int.negSucc 6000680539989202, Int.ofNat 2499170589425386, Int.negSucc 85439548037961, Int.negSucc 313328757420329, Int.negSucc 971086421492541, Int.ofNat 2512478021568868,
    Int.negSucc 2878174950071984, Int.ofNat 1817221494654234, Int.negSucc 349698252897020, Int.negSucc 418534245212931, Int.ofNat 378349903863293, Int.negSucc 178242345199491, Int.ofNat 202882602877496, Int.negSucc 242300108639812,
    Int.ofNat 66396595975555, Int.ofNat 159147705975004, Int.negSucc 179321582031640, Int.ofNat 30121995051528, Int.ofNat 76070274558183, Int.negSucc 58269529864426, Int.ofNat 211207027995, Int.ofNat 22677539517574,
    Int.negSucc 12720260314823, Int.negSucc 220491679007, Int.ofNat 5625608351381, Int.negSucc 3952007046555, Int.negSucc 375447914277, Int.ofNat 2669361816797, Int.negSucc 1220558697667, Int.negSucc 1189932734252,
    Int.ofNat 1113538987383, Int.negSucc 179244426336, Int.negSucc 979731805440, Int.ofNat 569076199295, Int.ofNat 471718963182, Int.negSucc 564662270722, Int.ofNat 102180030815, Int.ofNat 651293779745,
    Int.negSucc 93902677064, Int.negSucc 321865544817, Int.ofNat 201507015128, Int.ofNat 122043257469, Int.negSucc 451514059764, Int.negSucc 419873486553, Int.ofNat 180188754193, Int.ofNat 453483216895,
    Int.ofNat 203007931840, Int.negSucc 101923982364, Int.negSucc 167917163501, Int.negSucc 71455316837, Int.ofNat 13610680000, Int.ofNat 31809840292, Int.ofNat 16601773355, Int.ofNat 1891431473,
    Int.negSucc 2969654297, Int.negSucc 2571515801, Int.negSucc 1182863803, Int.negSucc 347091338, Int.negSucc 64757009, Int.ofNat 5056964, Int.ofNat 6171519, Int.ofNat 3084608,
    Int.ofNat 787336, Int.ofNat 196257, Int.ofNat 31707, Int.ofNat 5268, Int.ofNat 562, Int.ofNat 63, Int.ofNat 3, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1232269334023305, Int.negSucc 2313719272299953, Int.ofNat 1974389591883101, Int.negSucc 1706313680223704, Int.ofNat 1704992700713067, Int.negSucc 1913450199642424, Int.ofNat 2010096493075996, Int.negSucc 1667288806234862,
    Int.ofNat 885670871162277, Int.negSucc 61832242798577, Int.negSucc 380581113991578, Int.ofNat 403299013901101, Int.negSucc 308079619255627, Int.ofNat 290567797450398, Int.negSucc 240327889281461, Int.ofNat 30579691973899,
    Int.ofNat 199551244320664, Int.negSucc 224311754721305, Int.ofNat 55910214940578, Int.ofNat 90470643319773, Int.negSucc 89703533922254, Int.ofNat 13386584352880, Int.ofNat 30191168232344, Int.negSucc 22922540270120,
    Int.ofNat 3611090150101, Int.ofNat 6359897478076, Int.negSucc 6761232418045, Int.ofNat 2755822001969, Int.ofNat 2012266867630, Int.negSucc 3088173328826, Int.ofNat 587660597085, Int.ofNat 881903840208,
    Int.negSucc 983042511665, Int.negSucc 54096854054, Int.ofNat 252974006530, Int.negSucc 89646816204, Int.ofNat 909571020, Int.ofNat 26561426057, Int.ofNat 265379255781, Int.ofNat 296550756306,
    Int.negSucc 173343671765, Int.negSucc 166204017810, Int.ofNat 231407356451, Int.negSucc 39716006812, Int.negSucc 524087815173, Int.negSucc 264350739880, Int.ofNat 317188232430, Int.ofNat 431308252054,
    Int.ofNat 107850417704, Int.negSucc 158171849590, Int.negSucc 155199961806, Int.negSucc 40774653542, Int.ofNat 27444569687, Int.ofNat 30731132059, Int.ofNat 11629936393, Int.negSucc 607314846,
    Int.negSucc 3452514027, Int.negSucc 2233817443, Int.negSucc 861828930, Int.negSucc 223964905, Int.negSucc 18071941, Int.ofNat 7645900, Int.ofNat 6626605, Int.ofNat 1972461,
    Int.ofNat 563659, Int.ofNat 98956, Int.ofNat 17988, Int.ofNat 2042, Int.ofNat 247, Int.ofNat 16, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 845269611645089, Int.ofNat 1655836697484049, Int.negSucc 1565030376343831, Int.ofNat 1436945905094210, Int.negSucc 1265231130536906, Int.ofNat 1004723516847764, Int.negSucc 618803489456086, Int.ofNat 148003865777332,
    Int.ofNat 268920533213688, Int.negSucc 491524403810449, Int.ofNat 502194153106308, Int.negSucc 409250497960053, Int.ofNat 297540760364121, Int.negSucc 142698246787685, Int.negSucc 78573884747007, Int.ofNat 255305206415746,
    Int.negSucc 239689942956863, Int.ofNat 54701216461230, Int.ofNat 108266828514026, Int.negSucc 116944501501138, Int.ofNat 27281998616558, Int.ofNat 36428056152952, Int.negSucc 33742519053656, Int.ofNat 7509588050883,
    Int.ofNat 7458725355269, Int.negSucc 8676581021915, Int.ofNat 4679522571838, Int.ofNat 1162685491261, Int.negSucc 4511348613017, Int.ofNat 2487977429240, Int.ofNat 994276212721, Int.negSucc 2385464493696,
    Int.ofNat 831754277893, Int.ofNat 505469729714, Int.negSucc 1158355795156, Int.ofNat 507737960289, Int.ofNat 598681541536, Int.negSucc 504868071733, Int.ofNat 202885922482, Int.ofNat 492575130644,
    Int.negSucc 289670629825, Int.negSucc 163936147209, Int.ofNat 251537381156, Int.negSucc 174659559308, Int.negSucc 534153159348, Int.negSucc 102129180529, Int.ofNat 435439893375, Int.ofNat 376134958916,
    Int.negSucc 6554152332, Int.negSucc 191750025984, Int.negSucc 127128056147, Int.negSucc 10732553449, Int.ofNat 36689683319, Int.ofNat 26554843364, Int.ofNat 6762266776, Int.negSucc 2740684885,
    Int.negSucc 3434914516, Int.negSucc 1792266891, Int.negSucc 599297770, Int.negSucc 104072453, Int.negSucc 1203661, Int.ofNat 12100636, Int.ofNat 4445222, Int.ofNat 1492742,
    Int.ofNat 286548, Int.ofNat 57220, Int.ofNat 6923, Int.ofNat 901, Int.ofNat 63, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 217112864346855, Int.negSucc 404927780097176, Int.ofNat 318521637144258, Int.negSucc 182143858688848, Int.ofNat 3181861366516, Int.ofNat 201254697757969, Int.negSucc 398701618263331, Int.ofNat 536606275286131,
    Int.negSucc 569391125521804, Int.ofNat 488265546277004, Int.negSucc 331943088159669, Int.ofNat 145979762436739, Int.ofNat 44462299998855, Int.negSucc 211295576155624, Int.ofNat 284146878574560, Int.negSucc 201901554305207,
    Int.ofNat 12529098486889, Int.ofNat 133836039961027, Int.negSucc 133053210751074, Int.ofNat 33930205669428, Int.ofNat 43121424617243, Int.negSucc 45175316010237, Int.ofNat 12763217590935, Int.ofNat 7790732694557,
    Int.negSucc 9860320870491, Int.ofNat 6065506261962, Int.negSucc 842806018014, Int.negSucc 3627409941085, Int.ofNat 3708046906686, Int.negSucc 85645101258, Int.negSucc 2596313041013, Int.ofNat 1167139906048,
    Int.ofNat 547234045844, Int.negSucc 1285351225160, Int.ofNat 416136142908, Int.ofNat 810282235058, Int.negSucc 608835861006, Int.negSucc 122113902820, Int.ofNat 777074683302, Int.ofNat 35317063494,
    Int.negSucc 474520485632, Int.ofNat 84621917756, Int.ofNat 224711831996, Int.negSucc 371293260164, Int.negSucc 491814136778, Int.ofNat 126409059949, Int.ofNat 501449321951, Int.ofNat 258714129095,
    Int.negSucc 103868671861, Int.negSucc 200992953821, Int.negSucc 89635326861, Int.ofNat 16832966477, Int.ofNat 39991587696, Int.ofNat 20483203571, Int.ofNat 1876291357, Int.negSucc 3885483055,
    Int.negSucc 3130184159, Int.negSucc 1340650919, Int.negSucc 337923671, Int.negSucc 45561759, Int.ofNat 16925736, Int.ofNat 8840022, Int.ofNat 3637982, Int.ofNat 770328,
    Int.ofNat 169901, Int.ofNat 21938, Int.ofNat 3065, Int.ofNat 228, Int.ofNat 18, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 211923302915298, Int.negSucc 433386227619900, Int.ofNat 458105057164658, Int.negSucc 490626695386346, Int.ofNat 516627340996343, Int.negSucc 519661319397234, Int.ofNat 480460868944222, Int.negSucc 387674324284133,
    Int.ofNat 244133134500918, Int.negSucc 73331938950781, Int.negSucc 91149800460457, Int.ofNat 216159670463704, Int.negSucc 272844367383446, Int.ofNat 236068404097174, Int.negSucc 106338713926837, Int.negSucc 56968786726541,
    Int.ofNat 153862456383032, Int.negSucc 126763111736054, Int.ofNat 24113926917220, Int.ofNat 52582809786542, Int.negSucc 54281807596628, Int.ofNat 16676578377031, Int.ofNat 9490295967783, Int.negSucc 12423233360612,
    Int.ofNat 8027244588801, Int.negSucc 3058035816553, Int.negSucc 2261626648844, Int.ofNat 5130074780668, Int.negSucc 2872655089852, Int.negSucc 1634950002342, Int.ofNat 2251822766026, Int.negSucc 731730596792,
    Int.negSucc 695520430433, Int.ofNat 632062606864, Int.negSucc 87658251411, Int.negSucc 124471243959, Int.ofNat 212254048509, Int.ofNat 211096050719, Int.ofNat 220273488821, Int.negSucc 102738991105,
    Int.negSucc 242858681916, Int.ofNat 150730174279, Int.ofNat 36790011228, Int.negSucc 486972040004, Int.negSucc 312175409528, Int.ofNat 314852154549, Int.ofNat 485452537625, Int.ofNat 131276770102,
    Int.negSucc 187505612801, Int.negSucc 184951155730, Int.negSucc 44016382311, Int.ofNat 37099823827, Int.ofNat 37736713151, Int.ofNat 12820281133, Int.negSucc 1732193979, Int.negSucc 4434909263,
    Int.negSucc 2560463159, Int.negSucc 859982636, Int.negSucc 181804949, Int.ofNat 10144536, Int.ofNat 14848296, Int.ofNat 8124152, Int.ofNat 1922101, Int.ofNat 471714,
    Int.ofNat 65124, Int.ofNat 9771, Int.ofNat 762, Int.ofNat 65, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 163846530157854, Int.ofNat 321048975131868, Int.negSucc 300583415236967, Int.ofNat 263046073947056, Int.negSucc 205814882213210, Int.ofNat 126959824716604, Int.negSucc 29956761183301, Int.negSucc 75614613789818,
    Int.ofNat 171778394420478, Int.negSucc 237357692101602, Int.ofNat 253218834265038, Int.negSucc 210365762216953, Int.ofNat 113774703716451, Int.ofNat 10779398878859, Int.negSucc 115566050387791, Int.ofNat 148712741165694,
    Int.negSucc 94923558878475, Int.ofNat 876798448582, Int.ofNat 60430764997161, Int.negSucc 55342736574100, Int.ofNat 15788718338742, Int.ofNat 12326945021831, Int.negSucc 14910832421606, Int.ofNat 8682346659777,
    Int.negSucc 3528212077418, Int.negSucc 1703080089237, Int.ofNat 6001336698314, Int.negSucc 5036141623697, Int.negSucc 727566378133, Int.ofNat 3835060120491, Int.negSucc 2469935006049, Int.negSucc 657895912218,
    Int.ofNat 1589971782766, Int.negSucc 1096630662716, Int.negSucc 12379300346, Int.ofNat 1095310360103, Int.negSucc 492858848355, Int.negSucc 159299699755, Int.ofNat 660824525262, Int.negSucc 196406984661,
    Int.negSucc 366073937296, Int.ofNat 220170334641, Int.negSucc 74784124325, Int.negSucc 529346855604, Int.negSucc 127497571878, Int.ofNat 478959483700, Int.ofNat 419402072728, Int.negSucc 28935023529,
    Int.negSucc 233657085038, Int.negSucc 141067863865, Int.negSucc 1068257975, Int.ofNat 48414304235, Int.ofNat 30402901541, Int.ofNat 5634324596, Int.negSucc 4462495250, Int.negSucc 4145989806,
    Int.negSucc 1846056273, Int.negSucc 514820943, Int.negSucc 38446225, Int.ofNat 18475616, Int.ofNat 16487179, Int.ofNat 4445528, Int.ofNat 1226334, Int.ofNat 181483,
    Int.ofNat 29264, Int.ofNat 2392, Int.ofNat 217, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 41253856860246, Int.ofNat 87959784230515, Int.negSucc 104606247268289, Int.ofNat 129793745085973, Int.negSucc 160764750243131, Int.ofNat 190976692377668, Int.negSucc 213098111467873, Int.ofNat 217110346057586,
    Int.negSucc 195266685632059, Int.ofNat 143548400796066, Int.negSucc 66895419251416, Int.negSucc 20219136119483, Int.ofNat 94798185827610, Int.negSucc 130767276677137, Int.ofNat 112433279654068, Int.negSucc 47719278924612,
    Int.negSucc 24840068436426, Int.ofNat 62229839506603, Int.negSucc 48773230029331, Int.ofNat 11769226648580, Int.ofNat 13376628598361, Int.negSucc 15288546893317, Int.ofNat 8388092026669, Int.negSucc 3635731179247,
    Int.negSucc 410724001823, Int.ofNat 5277011316681, Int.negSucc 5942432919438, Int.ofNat 626013572133, Int.ofNat 3942635605502, Int.negSucc 3520035587972, Int.negSucc 597350736076, Int.ofNat 2168093241512,
    Int.negSucc 1230136093651, Int.negSucc 274910756400, Int.ofNat 1336403054677, Int.negSucc 548705550653, Int.negSucc 493324150753, Int.ofNat 938373836452, Int.ofNat 158122961004, Int.negSucc 675919492189,
    Int.negSucc 1789851077, Int.ofNat 301076905079, Int.negSucc 344802609991, Int.negSucc 510082138531, Int.ofNat 173903461054, Int.ofNat 566451134738, Int.ofNat 248769102858, Int.negSucc 158808254485,
    Int.negSucc 234284972087, Int.negSucc 84809927836, Int.ofNat 35168074999, Int.ofNat 49551315935, Int.ofNat 20354805783, Int.negSucc 952499605, Int.negSucc 5449250601, Int.negSucc 3413956274,
    Int.negSucc 1205138886, Int.negSucc 195252488, Int.ofNat 6044166, Int.ofNat 29919815, Int.ofNat 9502700, Int.ofNat 2988542, Int.ofNat 475599, Int.ofNat 82495,
    Int.ofNat 7058, Int.ofNat 672, Int.ofNat 21, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 83626656201488, Int.negSucc 166370406743039, Int.ofNat 163189427185628, Int.negSucc 156132669174003, Int.ofNat 142947909801252, Int.negSucc 120979164572478, Int.ofNat 88533096647067, Int.negSucc 45424154660205,
    Int.negSucc 4670073852872, Int.ofNat 54800626334435, Int.negSucc 93717022080471, Int.ofNat 110564890352223, Int.negSucc 97176517070420, Int.ofNat 55983700878070, Int.negSucc 854415822642, Int.negSucc 43499245029239,
    Int.ofNat 57035895289466, Int.negSucc 37726519801371, Int.ofNat 6374322155481, Int.ofNat 13713257893786, Int.negSucc 15316475833496, Int.ofNat 9590767608566, Int.negSucc 4939410563105, Int.ofNat 993959183995,
    Int.ofNat 4796612447624, Int.negSucc 7503660406092, Int.ofNat 3003905322224, Int.ofNat 2904160864271, Int.negSucc 4611967637723, Int.ofNat 917833346995, Int.ofNat 1744833243517, Int.negSucc 1407910958521,
    Int.ofNat 94469103423, Int.ofNat 628020844467, Int.negSucc 332277659713, Int.ofNat 42592761508, Int.ofNat 465792259413, Int.ofNat 141988758910, Int.negSucc 273627374732, Int.negSucc 244148635605,
    Int.ofNat 162918819945, Int.ofNat 19494403948, Int.negSucc 494310593771, Int.negSucc 253307206309, Int.ofNat 407477922794, Int.ofNat 508691673593, Int.ofNat 72632114088, Int.negSucc 253135677220,
    Int.negSucc 198142211039, Int.negSucc 19796915755, Int.ofNat 57346324088, Int.ofNat 41623949350, Int.ofNat 8992744481, Int.negSucc 4947634902, Int.negSucc 5416175506, Int.negSucc 2440700086,
    Int.negSucc 582566897, Int.negSucc 56578964, Int.ofNat 46892489, Int.ofNat 18670072, Int.ofNat 6832425, Int.ofNat 1173921, Int.ofNat 219287, Int.ofNat 19626,
    Int.ofNat 1959, Int.ofNat 63, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 8156135810634, Int.ofNat 13776716385338, Int.negSucc 6269649880133, Int.negSucc 6069171691870, Int.ofNat 22603958632952, Int.negSucc 42075538617253, Int.ofNat 62099858230563, Int.negSucc 79139562992951,
    Int.ofNat 88756019313724, Int.negSucc 86535491358735, Int.ofNat 69962843214129, Int.negSucc 40009986243133, Int.ofNat 3127781690279, Int.ofNat 30341298269982, Int.negSucc 48248551266253, Int.ofNat 44934517723001,
    Int.negSucc 23832216821595, Int.negSucc 253556870890, Int.ofNat 14998868071533, Int.negSucc 15993721532671, Int.ofNat 11124172209344, Int.negSucc 5681402885581, Int.ofNat 161475977522, Int.ofNat 6178283064323,
    Int.negSucc 9434518433018, Int.ofNat 4709957302354, Int.ofNat 2905642989468, Int.negSucc 6395567138612, Int.ofNat 3014933551635, Int.ofNat 1370415598512, Int.negSucc 2691024249418, Int.ofNat 1211745969384,
    Int.ofNat 189094064302, Int.negSucc 676671360564, Int.ofNat 1073949511976, Int.negSucc 46576330774, Int.negSucc 518248284443, Int.ofNat 527202083932, Int.negSucc 43410859259, Int.negSucc 445640927948,
    Int.ofNat 140326323978, Int.negSucc 58656282919, Int.negSucc 486742296784, Int.negSucc 29476395044, Int.ofNat 568363690387, Int.ofNat 393071813044, Int.negSucc 133032755745, Int.negSucc 288708013069,
    Int.negSucc 120756197444, Int.ofNat 34536243071, Int.ofNat 62667230569, Int.ofNat 27487463681, Int.negSucc 125386165, Int.negSucc 7119582819, Int.negSucc 4338610242, Int.negSucc 1389555946,
    Int.negSucc 239848147, Int.ofNat 57766399, Int.ofNat 33370887, Int.ofNat 14660742, Int.ofNat 2733048, Int.ofNat 550569, Int.ofNat 51515, Int.ofNat 5380,
    Int.ofNat 180, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 34487360496855, Int.ofNat 69472729848854, Int.negSucc 70605657908241, Int.ofNat 71905857727461, Int.negSucc 72116317050090, Int.ofNat 70127386532088, Int.negSucc 64063271605107, Int.ofNat 53102079544664,
    Int.negSucc 36186907206468, Int.ofNat 15010933656233, Int.ofNat 8419859082119, Int.negSucc 28461116603681, Int.ofNat 40993549099953, Int.negSucc 40918881489220, Int.ofNat 29556391980870, Int.negSucc 10553361304664,
    Int.negSucc 6640825690002, Int.ofNat 16299377363214, Int.negSucc 16388276348217, Int.ofNat 11262261216498, Int.negSucc 4708360449360, Int.negSucc 2195994010928, Int.ofNat 8167312913637, Int.negSucc 9937766104246,
    Int.ofNat 4501416252518, Int.ofNat 3825972760366, Int.negSucc 7715941474227, Int.ofNat 3821410424474, Int.ofNat 1688961667860, Int.negSucc 4069146309799, Int.ofNat 2000736241873, Int.ofNat 699886209120,
    Int.negSucc 1400383978999, Int.ofNat 1415628642657, Int.ofNat 14674645332, Int.negSucc 1095176649505, Int.ofNat 949915623950, Int.ofNat 434341691927, Int.negSucc 935675080162, Int.negSucc 110390126412,
    Int.ofNat 407671719786, Int.negSucc 355791008560, Int.negSucc 477898007663, Int.ofNat 340900934943, Int.ofNat 634101342553, Int.ofNat 128703907622, Int.negSucc 280450752758, Int.negSucc 243451263217,
    Int.negSucc 36367669936, Int.ofNat 69149433197, Int.ofNat 53347959469, Int.ofNat 12048700237, Int.negSucc 6868429263, Int.negSucc 6748982664, Int.negSucc 2852681832, Int.negSucc 668583290,
    Int.ofNat 34887423, Int.ofNat 53184294, Int.ofNat 29528482, Int.ofNat 6009358, Int.ofNat 1307583, Int.ofNat 127840, Int.ofNat 13949, Int.ofNat 477,
    Int.ofNat 14, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17327317144467, Int.negSucc 33490479938256, Int.ofNat 30928384747725, Int.negSucc 25835745889038, Int.ofNat 19071512893416, Int.negSucc 9625115258894, Int.negSucc 1158863902941, Int.ofNat 13459514127507,
    Int.negSucc 24786665521708, Int.ofNat 34091187231980, Int.negSucc 38192706858357, Int.ofNat 36262341205055, Int.negSucc 27194146415288, Int.ofNat 13472977322162, Int.ofNat 1708324660083, Int.negSucc 13314830482610,
    Int.ofNat 18522347264456, Int.negSucc 16651146069102, Int.ofNat 10373199517703, Int.negSucc 2250103353280, Int.negSucc 5120508526294, Int.ofNat 10039906072295, Int.negSucc 9695851934603, Int.ofNat 3369956846849,
    Int.ofNat 4364249343531, Int.negSucc 7972779391235, Int.ofNat 3796809675324, Int.ofNat 1836856065041, Int.negSucc 4233741187421, Int.ofNat 2111502479450, Int.ofNat 1064587552958, Int.negSucc 1611741666874,
    Int.ofNat 908187918072, Int.ofNat 267332948188, Int.negSucc 766789613981, Int.ofNat 739642112423, Int.ofNat 468861140339, Int.negSucc 794991322806, Int.negSucc 342900431464, Int.ofNat 424522922171,
    Int.negSucc 41420978367, Int.negSucc 596721875076, Int.negSucc 55889931648, Int.ofNat 613046180229, Int.ofNat 437228590531, Int.negSucc 113839815190, Int.negSucc 331188376777, Int.negSucc 157360065493,
    Int.ofNat 41682511411, Int.ofNat 79290816749, Int.ofNat 33730775529, Int.negSucc 1954077243, Int.negSucc 8970016746, Int.negSucc 5176626013, Int.negSucc 1533937217, Int.negSucc 82612217,
    Int.ofNat 72239873, Int.ofNat 55804988, Int.ofNat 12493887, Int.ofNat 2941564, Int.ofNat 300332, Int.ofNat 34196, Int.ofNat 1196, Int.ofNat 37,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11267132770991, Int.negSucc 23011297388961, Int.ofNat 24732751671633, Int.negSucc 27124687898951, Int.ofNat 30167058270677, Int.negSucc 32912453390678, Int.ofNat 34975054817508, Int.negSucc 35056697309994,
    Int.ofNat 32714236691271, Int.negSucc 26882492174860, Int.ofNat 18104604258110, Int.negSucc 6667108379974, Int.negSucc 4876121302064, Int.ofNat 14862897010681, Int.negSucc 20007507252576, Int.ofNat 20045679315421,
    Int.negSucc 14346314326441, Int.ofNat 5993095681453, Int.ofNat 3122801417058, Int.negSucc 9745153574226, Int.ofNat 11977926737893, Int.negSucc 9084832078920, Int.ofNat 1393224492732, Int.ofNat 5550612923785,
    Int.negSucc 8294190927261, Int.ofNat 4167211194616, Int.ofNat 1575609580608, Int.negSucc 4081649737848, Int.ofNat 2439139677148, Int.ofNat 380713904661, Int.negSucc 1290569277059, Int.ofNat 754029476253,
    Int.ofNat 2798198842, Int.ofNat 130321716283, Int.ofNat 458149666068, Int.negSucc 286870696888, Int.negSucc 168489982966, Int.negSucc 58917315858, Int.negSucc 113729692847, Int.ofNat 54837521734,
    Int.negSucc 247161745297, Int.negSucc 345636030975, Int.ofNat 267067344755, Int.ofNat 628661720230, Int.ofNat 203448930319, Int.negSucc 313195762028, Int.negSucc 302007541689, Int.negSucc 35958615712,
    Int.ofNat 90610090675, Int.ofNat 63955639865, Int.ofNat 11003819932, Int.negSucc 9453184739, Int.negSucc 8372898805, Int.negSucc 3085296345, Int.negSucc 407948239, Int.ofNat 72990136,
    Int.ofNat 98865233, Int.ofNat 24588578, Int.ofNat 6275984, Int.ofNat 668748, Int.ofNat 79375, Int.ofNat 2837, Int.ofNat 90, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13683713474111, Int.ofNat 27394920399465, Int.negSucc 26313316356776, Int.ofNat 25107729209204, Int.negSucc 22409779431045, Int.ofNat 19187621344340, Int.negSucc 14017706172361, Int.ofNat 8190012695907,
    Int.negSucc 604112994995, Int.negSucc 6706580441893, Int.ofNat 14153507524015, Int.negSucc 19031331073943, Int.ofNat 21434361808900, Int.negSucc 19317803464661, Int.ofNat 13802417423059, Int.negSucc 5322939966624,
    Int.negSucc 3577178562442, Int.ofNat 10443756033195, Int.negSucc 13618151095545, Int.ofNat 11420511852362, Int.negSucc 5519833838151, Int.negSucc 2631029577438, Int.ofNat 8125678733555, Int.negSucc 8629078694507,
    Int.ofNat 3730537591277, Int.ofNat 2172719075123, Int.negSucc 4945788291130, Int.ofNat 3199733676787, Int.negSucc 276335541333, Int.negSucc 1371931259435, Int.ofNat 1601617483440, Int.negSucc 623810790360,
    Int.ofNat 427288493273, Int.ofNat 670076322470, Int.negSucc 1206548707156, Int.ofNat 312632122237, Int.ofNat 698846158036, Int.negSucc 808779643986, Int.negSucc 278714461489, Int.ofNat 356753962711,
    Int.negSucc 305196998459, Int.negSucc 264518543162, Int.ofNat 568776582988, Int.ofNat 570556265879, Int.negSucc 144486256067, Int.negSucc 413344709960, Int.negSucc 164530852209, Int.ofNat 67382731915,
    Int.ofNat 96243734387, Int.ofNat 34938304410, Int.negSucc 5656473708, Int.negSucc 12022151708, Int.negSucc 5585986515, Int.negSucc 1124829235, Int.ofNat 17298937, Int.ofNat 163908982,
    Int.ofNat 45854679, Int.ofNat 12713885, Int.ofNat 1412922, Int.ofNat 174650, Int.ofNat 6378, Int.ofNat 208, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1579650652765, Int.ofNat 3833148796106, Int.negSucc 4663896112513, Int.ofNat 6763351143253, Int.negSucc 8892907121359, Int.ofNat 11950416949973, Int.negSucc 14612935030872, Int.ofNat 17386079958956,
    Int.negSucc 18902299270782, Int.ofNat 19262003475588, Int.negSucc 17423389090502, Int.ofNat 13503464780574, Int.negSucc 7548592790735, Int.ofNat 365799189609, Int.ofNat 6512927224901, Int.negSucc 11734029033900,
    Int.ofNat 13494899594932, Int.negSucc 11513053134314, Int.ofNat 5954787480760, Int.ofNat 1062360630979, Int.negSucc 7139065079564, Int.ofNat 9325037199638, Int.negSucc 7038390462911, Int.ofNat 1056957419665,
    Int.ofNat 3893007923363, Int.negSucc 5778232767150, Int.ofNat 3214862901070, Int.ofNat 402358289447, Int.negSucc 2109581270553, Int.ofNat 2398223674894, Int.negSucc 780875925388, Int.negSucc 247707411272,
    Int.ofNat 1149520264667, Int.negSucc 1349456223594, Int.ofNat 274000390147, Int.ofNat 1253391299460, Int.negSucc 1137201481600, Int.negSucc 772844952060, Int.ofNat 789402768011, Int.ofNat 13959636685,
    Int.negSucc 694116101225, Int.ofNat 266433568900, Int.ofNat 822136806155, Int.ofNat 151646957649, Int.negSucc 419868560309, Int.negSucc 318650013042, Int.negSucc 8898509330, Int.ofNat 117394788002,
    Int.ofNat 70567247852, Int.ofNat 5759803752, Int.negSucc 15018584173, Int.negSucc 9223356521, Int.negSucc 2495631921, Int.negSucc 163810239, Int.ofNat 253572214, Int.ofNat 81110151,
    Int.ofNat 24480815, Int.ofNat 2835269, Int.ofNat 364648, Int.ofNat 13601, Int.ofNat 455, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8098334525364, Int.negSucc 16126384026078, Int.ofNat 16159285566052, Int.negSucc 15938587589870, Int.ofNat 15592451423556, Int.negSucc 14678220856500, Int.ofNat 13259359802982, Int.negSucc 10897609059961,
    Int.ofNat 7771134314349, Int.negSucc 3648513934375, Int.negSucc 870941918945, Int.ofNat 5600546191406, Int.negSucc 9381893558959, Int.ofNat 11777994514211, Int.negSucc 11656126501438, Int.ofNat 9137440348858,
    Int.negSucc 4397763172396, Int.negSucc 1303602316855, Int.ofNat 5974019511661, Int.negSucc 8553371345481, Int.ofNat 7021591902062, Int.negSucc 3352847525725, Int.negSucc 2078602654438, Int.ofNat 4963409015990,
    Int.negSucc 4848626502033, Int.ofNat 1933957057138, Int.ofNat 1612924770824, Int.negSucc 2530870680293, Int.ofNat 2002421416560, Int.negSucc 266479235742, Int.negSucc 880698532230, Int.ofNat 1223248773527,
    Int.negSucc 660605832651, Int.ofNat 17151212431, Int.ofNat 990377988920, Int.negSucc 967355439603, Int.negSucc 862031377598, Int.ofNat 753904499273, Int.ofNat 267456894579, Int.negSucc 761870577247,
    Int.negSucc 88246134834, Int.ofNat 808408781853, Int.ofNat 468550490793, Int.negSucc 266807056388, Int.negSucc 445583207904, Int.negSucc 145937182644, Int.ofNat 108903266779, Int.ofNat 114558829342,
    Int.ofNat 28264721582, Int.negSucc 15414442729, Int.negSucc 13982612072, Int.negSucc 4848220676, Int.negSucc 578366952, Int.ofNat 364341852, Int.ofNat 136214476, Int.ofNat 44848295,
    Int.ofNat 5408489, Int.ofNat 723116, Int.ofNat 27544, Int.ofNat 942, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1995439110520, Int.ofNat 4066910601124, Int.negSucc 3202820414063, Int.ofNat 2481612387317, Int.negSucc 817835145301, Int.negSucc 681065190023, Int.ofNat 3009587317818, Int.negSucc 4988753837327,
    Int.ofNat 7378429339732, Int.negSucc 8962160607966, Int.ofNat 10149238396342, Int.negSucc 9977976525405, Int.ofNat 8571517698786, Int.negSucc 5866818849189, Int.ofNat 1924873336240, Int.ofNat 1839223288028,
    Int.negSucc 5527328135659, Int.ofNat 6728547804501, Int.negSucc 6561341707507, Int.ofNat 3449237113735, Int.negSucc 51931703035, Int.negSucc 3252532565655, Int.ofNat 4361241786626, Int.negSucc 2961251354300,
    Int.ofNat 584741351871, Int.ofNat 1713330404211, Int.negSucc 2011277479179, Int.ofNat 1058516691429, Int.ofNat 114531970610, Int.negSucc 506296236657, Int.ofNat 771290019438, Int.negSucc 131090620046,
    Int.ofNat 104977367500, Int.ofNat 111527734388, Int.negSucc 677043234387, Int.negSucc 236288075013, Int.ofNat 329910583551, Int.ofNat 68769699993, Int.negSucc 413571190353, Int.negSucc 215244599008,
    Int.ofNat 482631291003, Int.ofNat 649988604889, Int.ofNat 52226800718, Int.negSucc 478764020562, Int.negSucc 332893178777, Int.ofNat 51636729477, Int.ofNat 158637606481, Int.ofNat 64372867172,
    Int.negSucc 10515218367, Int.negSucc 19521543801, Int.negSucc 8531957891, Int.negSucc 1374262813, Int.ofNat 482454944, Int.ofNat 217391127, Int.ofNat 78239466, Int.ofNat 9815479,
    Int.ofNat 1363125, Int.ofNat 53022, Int.ofNat 1853, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 3818090700621, Int.ofNat 7773582936537, Int.negSucc 7943513228287, Int.ofNat 8303597322077, Int.negSucc 8646382354295, Int.ofNat 8916833648130, Int.negSucc 9064544981395, Int.ofNat 8712139812165,
    Int.negSucc 8125251548467, Int.ofNat 6580725598731, Int.negSucc 4871905976830, Int.ofNat 2054291144458, Int.ofNat 389916534876, Int.negSucc 3423647057250, Int.ofNat 5076018644060, Int.negSucc 6301006010308,
    Int.ofNat 5478723759534, Int.negSucc 3798540694580, Int.ofNat 980079592450, Int.ofNat 1621895301485, Int.negSucc 3247613422846, Int.ofNat 3382622693411, Int.negSucc 2092214973379, Int.ofNat 234717551155,
    Int.ofNat 1031827963861, Int.negSucc 1385110741453, Int.ofNat 1053140412823, Int.negSucc 249202966735, Int.ofNat 335213110869, Int.ofNat 479619263655, Int.negSucc 592574743711, Int.ofNat 624718544423,
    Int.negSucc 466470495791, Int.negSucc 751291182971, Int.ofNat 774339295516, Int.negSucc 91886049558, Int.negSucc 671410469760, Int.ofNat 154553175007, Int.ofNat 74485200649, Int.negSucc 61817840260,
    Int.ofNat 565645571402, Int.ofNat 482760049623, Int.negSucc 363952440042, Int.negSucc 539505766690, Int.negSucc 67148354440, Int.ofNat 190644805815, Int.ofNat 114452819530, Int.ofNat 2657171324,
    Int.negSucc 25107938056, Int.negSucc 13841428659, Int.negSucc 2726569731, Int.ofNat 580809521, Int.ofNat 330031555, Int.ofNat 130083243, Int.ofNat 16959560, Int.ofNat 2444486,
    Int.ofNat 97093, Int.ofNat 3467, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3099822373934, Int.negSucc 6333272444686, Int.ofNat 5865742534598, Int.negSucc 5642280223093, Int.ofNat 4760116492430, Int.negSucc 4071458254795, Int.ofNat 2669232767865, Int.negSucc 1446796431734,
    Int.negSucc 417543817760, Int.ofNat 1973563810296, Int.negSucc 3834478997190, Int.ofNat 5050871426962, Int.negSucc 5986728259208, Int.ofNat 5891902624324, Int.negSucc 5076670476001, Int.ofNat 3259217957438,
    Int.negSucc 1074996885514, Int.negSucc 1333905857139, Int.ofNat 2904546386548, Int.negSucc 3790848973791, Int.ofNat 3069819299464, Int.negSucc 1867843093254, Int.ofNat 50198044030, Int.ofNat 1323892453416,
    Int.negSucc 1679749818219, Int.ofNat 1945308038171, Int.negSucc 765318306476, Int.ofNat 261392775248, Int.ofNat 964124053455, Int.negSucc 1628748451101, Int.ofNat 1017981056374, Int.negSucc 43139080515,
    Int.negSucc 1280713293451, Int.ofNat 1409852101201, Int.negSucc 127889978614, Int.negSucc 1611789685514, Int.ofNat 619407110737, Int.ofNat 730556264971, Int.negSucc 632722456263, Int.ofNat 189686424916,
    Int.ofNat 926941246844, Int.negSucc 87505811326, Int.negSucc 724730999442, Int.negSucc 246973788400, Int.ofNat 197921772166, Int.ofNat 175916125434, Int.ofNat 26533536180, Int.negSucc 29684831103,
    Int.negSucc 20919353075, Int.negSucc 4807150340, Int.ofNat 619045560, Int.ofNat 477103606, Int.ofNat 206280494, Int.ofNat 27916902, Int.ofNat 4173116, Int.ofNat 169259,
    Int.ofNat 6176, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1305679738646, Int.negSucc 2706195907276, Int.ofNat 2950014566016, Int.negSucc 3365919514169, Int.ofNat 3880234265419, Int.negSucc 4503390902156, Int.ofNat 5091308413414, Int.negSucc 5663004377786,
    Int.ofNat 5948022560596, Int.negSucc 6057452528405, Int.ofNat 5542710505125, Int.negSucc 4798191084792, Int.ofNat 3179743864314, Int.negSucc 1627666222016, Int.negSucc 687395130765, Int.ofNat 2181716697364,
    Int.negSucc 3885469047366, Int.ofNat 4019589559445, Int.negSucc 3791505728723, Int.ofNat 2259917997692, Int.negSucc 371126970948, Int.negSucc 1185389195715, Int.ofNat 2715826459073, Int.negSucc 2397073920130,
    Int.ofNat 2084379667737, Int.negSucc 347034082730, Int.negSucc 1040510218460, Int.ofNat 1901450352301, Int.negSucc 2002640134610, Int.ofNat 673440947315, Int.ofNat 1107694096142, Int.negSucc 1858277388931,
    Int.ofNat 1130013872321, Int.ofNat 303751002792, Int.negSucc 2195233419448, Int.ofNat 729040084211, Int.ofNat 1463520177445, Int.negSucc 1032899322277, Int.negSucc 366812902787, Int.ofNat 1283367479378,
    Int.ofNat 307770079416, Int.negSucc 852291747052, Int.negSucc 470617295268, Int.ofNat 172218440411, Int.ofNat 243239531391, Int.ofNat 61975106959, Int.negSucc 32096353462, Int.negSucc 29663464865,
    Int.negSucc 7737458630, Int.ofNat 548830363, Int.ofNat 657507173, Int.ofNat 312200506, Int.ofNat 43804801, Int.ofNat 6786094, Int.ofNat 281071, Int.ofNat 10481,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2802843941047, Int.ofNat 5314563679738, Int.negSucc 5517072834836, Int.ofNat 5086455323053, Int.negSucc 5152799025786, Int.ofNat 4444629494244, Int.negSucc 4252836178459, Int.ofNat 3100939816982,
    Int.negSucc 2535087617661, Int.ofNat 886425528182, Int.ofNat 5703946836, Int.negSucc 1876265326782, Int.ofNat 2713558454080, Int.negSucc 4075464038999, Int.ofNat 4192635644393, Int.negSucc 4148773562598,
    Int.ofNat 3123295178032, Int.negSucc 1467677237134, Int.negSucc 113350758623, Int.ofNat 2150180421339, Int.negSucc 2759145332038, Int.ofNat 3243763551915, Int.negSucc 2042999200286, Int.ofNat 587902651275,
    Int.ofNat 1085894020453, Int.negSucc 2297142126198, Int.ofNat 2282627202214, Int.negSucc 1086756527025, Int.negSucc 393195858839, Int.ofNat 1990709940059, Int.negSucc 1944642513809, Int.ofNat 92210819673,
    Int.ofNat 940512073599, Int.negSucc 2054078240234, Int.ofNat 435582167961, Int.ofNat 1909280830731, Int.negSucc 1146434892344, Int.negSucc 896310263477, Int.ofNat 1486509941283, Int.ofNat 729620153394,
    Int.negSucc 905638873290, Int.negSucc 706041087701, Int.ofNat 114192934232, Int.ofNat 308973577161, Int.ofNat 107396626605, Int.negSucc 31440387296, Int.negSucc 39669043503, Int.negSucc 11532942510,
    Int.ofNat 325086610, Int.ofNat 864887768, Int.ofNat 451250282, Int.ofNat 65554482, Int.ofNat 10517268, Int.ofNat 444867, Int.ofNat 16955, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 207144956992, Int.ofNat 11727597392, Int.negSucc 658559998606, Int.ofNat 509047341708, Int.negSucc 1367421626542, Int.ofNat 1453343226323, Int.negSucc 2426634819793, Int.ofNat 2662190094320,
    Int.negSucc 3526846560407, Int.ofNat 3706707808304, Int.negSucc 4087596752849, Int.ofNat 3902115042956, Int.negSucc 3399195612991, Int.ofNat 2619022903894, Int.negSucc 1165951716160, Int.negSucc 12471518386,
    Int.ofNat 1739318399424, Int.negSucc 2518313425523, Int.ofNat 3236042203516, Int.negSucc 2753538009879, Int.ofNat 1741530426467, Int.negSucc 218389939277, Int.negSucc 1354457584276, Int.ofNat 2330325092122,
    Int.negSucc 2190026560721, Int.ofNat 1493857213593, Int.ofNat 441308423857, Int.negSucc 1494100991013, Int.ofNat 1864125579488, Int.negSucc 1332605373640, Int.negSucc 992771448007, Int.ofNat 1380634574126,
    Int.negSucc 1276194908161, Int.negSucc 108398571875, Int.ofNat 1850572852845, Int.negSucc 969566016991, Int.negSucc 1191340036297, Int.ofNat 1523292134899, Int.ofNat 1065804685508, Int.negSucc 893902631456,
    Int.negSucc 913663779240, Int.ofNat 35198692889, Int.ofNat 365443631089, Int.ofNat 158424754039, Int.negSucc 27438339512, Int.negSucc 50233898622, Int.negSucc 16054748951, Int.negSucc 78497849,
    Int.ofNat 1087427362, Int.ofNat 623236410, Int.ofNat 93606779, Int.ofNat 15542439, Int.ofNat 671456, Int.ofNat 26160, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1703187359329, Int.negSucc 3428441349220, Int.ofNat 3414074935987, Int.negSucc 3402701774803, Int.ofNat 3374074253991, Int.negSucc 3230534902467, Int.ofNat 3105421236249, Int.negSucc 2696309417347,
    Int.ofNat 2358990203113, Int.negSucc 1584495244908, Int.ofNat 965869066144, Int.ofNat 108691765564, Int.negSucc 894765848668, Int.ofNat 1902358269962, Int.negSucc 2461509014981, Int.ofNat 2787909214513,
    Int.negSucc 2598921987400, Int.ofNat 1854509212840, Int.negSucc 790684759365, Int.negSucc 481308373558, Int.ofNat 1677312523138, Int.negSucc 2018597033949, Int.ofNat 2209247822155, Int.negSucc 858352127206,
    Int.negSucc 16401165241, Int.ofNat 1383899481850, Int.negSucc 1868473870818, Int.ofNat 889026323048, Int.negSucc 309633082808, Int.negSucc 1467187748858, Int.ofNat 1350519962816, Int.negSucc 320617661247,
    Int.negSucc 655405847134, Int.ofNat 1343610436420, Int.negSucc 584017841288, Int.negSucc 1144666123742, Int.ofNat 1420804610755, Int.ofNat 1224105821241, Int.negSucc 844912178106, Int.negSucc 1056530066315,
    Int.negSucc 45098344544, Int.ofNat 406499097673, Int.ofNat 208366838061, Int.negSucc 20667791620, Int.negSucc 60435614766, Int.negSucc 20987824669, Int.negSucc 654062117, Int.ofNat 1308919144,
    Int.ofNat 822917225, Int.ofNat 127587910, Int.ofNat 21910502, Int.ofNat 966874, Int.ofNat 38514, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 265641908911, Int.ofNat 497887922996, Int.negSucc 397560329978, Int.ofNat 221476808355, Int.ofNat 3879371249, Int.negSucc 327747664552, Int.ofNat 650142567910, Int.negSucc 1093673554300,
    Int.ofNat 1429957936579, Int.negSucc 1885133634193, Int.ofNat 2070274088924, Int.negSucc 2320122673738, Int.ofNat 2146720548087, Int.negSucc 1925930476671, Int.ofNat 1313095165577, Int.negSucc 518303555927,
    Int.negSucc 236818610977, Int.ofNat 1282932348534, Int.negSucc 1475175392165, Int.ofNat 2060897339672, Int.negSucc 1179266759898, Int.ofNat 846540217381, Int.ofNat 452128691244, Int.negSucc 1172097333598,
    Int.ofNat 1242651349791, Int.negSucc 1318465928521, Int.negSucc 153118087560, Int.ofNat 568432840078, Int.negSucc 1215286772415, Int.ofNat 852686100497, Int.ofNat 329834792069, Int.negSucc 985407973452,
    Int.ofNat 667363875113, Int.negSucc 107614040729, Int.negSucc 797338016294, Int.ofNat 1219132424843, Int.ofNat 1165402939090, Int.negSucc 788939428564, Int.negSucc 1109772683249, Int.negSucc 104892683308,
    Int.ofNat 428637056605, Int.ofNat 249498417285, Int.negSucc 12526216856, Int.negSucc 69267881330, Int.negSucc 25860964028, Int.negSucc 1350357465, Int.ofNat 1511036878, Int.ofNat 1039244453,
    Int.ofNat 166057419, Int.ofNat 29475536, Int.ofNat 1328791, Int.ofNat 54127, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 876640661573, Int.ofNat 1577822174832, Int.negSucc 1773629128621, Int.ofNat 1623576690564, Int.negSucc 1802663503642, Int.ofNat 1657107194616, Int.negSucc 1744521524091, Int.ofNat 1565451686302,
    Int.negSucc 1453018407379, Int.ofNat 1209564976541, Int.negSucc 792985792150, Int.ofNat 512616298088, Int.ofNat 221442143916, Int.negSucc 392237880641, Int.ofNat 1257821525627, Int.negSucc 1065825700792,
    Int.ofNat 1667577536362, Int.negSucc 958464458691, Int.ofNat 934488477649, Int.negSucc 12146942661, Int.negSucc 537006267667, Int.ofNat 858096302689, Int.negSucc 1277249719068, Int.ofNat 500897260994,
    Int.negSucc 323550628918, Int.negSucc 648162394335, Int.ofNat 871091804388, Int.negSucc 629296779931, Int.ofNat 136285360797, Int.ofNat 486322523809, Int.negSucc 985724468259, Int.ofNat 140596017959,
    Int.ofNat 343103334972, Int.negSucc 310307596374, Int.ofNat 951103498189, Int.ofNat 915792735382, Int.negSucc 742577594173, Int.negSucc 1066301903681, Int.negSucc 127889253744, Int.ofNat 431159417910,
    Int.ofNat 274858390278, Int.negSucc 4888946020, Int.negSucc 75803639244, Int.negSucc 30113375819, Int.negSucc 2075212046, Int.ofNat 1676277077, Int.ofNat 1255744490, Int.ofNat 206433382,
    Int.ofNat 37851498, Int.ofNat 1743509, Int.ofNat 72645, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 320841346007, Int.negSucc 374518769846, Int.ofNat 591628428437, Int.negSucc 240837008806, Int.ofNat 435595794995, Int.ofNat 32093730054, Int.ofNat 165838952711, Int.ofNat 432178671941,
    Int.negSucc 197969871241, Int.ofNat 886695282796, Int.negSucc 568125212905, Int.ofNat 1221919742073, Int.negSucc 770242099303, Int.ofNat 1184899221281, Int.negSucc 610615142069, Int.ofNat 604993405839,
    Int.negSucc 69557000422, Int.negSucc 324256524197, Int.ofNat 501729443781, Int.negSucc 929904639582, Int.ofNat 528977845369, Int.negSucc 565777231815, Int.negSucc 105807906351, Int.ofNat 398970755253,
    Int.negSucc 590950195920, Int.ofNat 559285073675, Int.negSucc 178457646830, Int.negSucc 457410689655, Int.ofNat 308157026304, Int.negSucc 677061940322, Int.negSucc 61872142523, Int.ofNat 670852160306,
    Int.ofNat 120174409797, Int.ofNat 641032372266, Int.ofNat 553823952948, Int.negSucc 702064387003, Int.negSucc 937393859830, Int.negSucc 109179390382, Int.ofNat 415524982865, Int.ofNat 280009271839,
    Int.ofNat 443725902, Int.negSucc 79345790215, Int.negSucc 33196935760, Int.negSucc 2711798466, Int.ofNat 1790780954, Int.ofNat 1452258453, Int.ofNat 245176426, Int.ofNat 46411924,
    Int.ofNat 2184711, Int.ofNat 93135, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 415449380729, Int.negSucc 375212547096, Int.ofNat 846994013210, Int.negSucc 414324232915, Int.ofNat 881699934429, Int.negSucc 472861262131, Int.ofNat 893210974674, Int.negSucc 508835303800,
    Int.ofNat 813845159705, Int.negSucc 461722788170, Int.ofNat 571428814595, Int.negSucc 278383460613, Int.ofNat 146546445963, Int.ofNat 29787940760, Int.negSucc 345073566649, Int.ofNat 327818151807,
    Int.negSucc 625904069923, Int.ofNat 387863236466, Int.negSucc 424166753944, Int.ofNat 94464728334, Int.ofNat 154672479153, Int.negSucc 308418008769, Int.ofNat 461646146046, Int.negSucc 359312934234,
    Int.negSucc 35423243507, Int.negSucc 33569117397, Int.negSucc 679246826695, Int.ofNat 101308110619, Int.negSucc 194735857036, Int.ofNat 22706101658, Int.ofNat 810211496450, Int.ofNat 353992825105,
    Int.ofNat 316638154838, Int.ofNat 179944095824, Int.negSucc 649327721737, Int.negSucc 748719362306, Int.negSucc 56761668111, Int.ofNat 384419936159, Int.ofNat 264188484656, Int.ofNat 2310768847,
    Int.negSucc 79533163358, Int.negSucc 34689232420, Int.negSucc 3145650595, Int.ofNat 1846276637, Int.ofNat 1607887148, Int.ofNat 278251442, Int.ofNat 54349113, Int.ofNat 2614975,
    Int.ofNat 114090, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 127965958056, Int.ofNat 302400246062, Int.negSucc 243545775302, Int.ofNat 254522576991, Int.negSucc 202331745959, Int.ofNat 154651555046, Int.negSucc 123159715470, Int.ofNat 3335895921,
    Int.negSucc 1724253353, Int.negSucc 177299710214, Int.ofNat 144860747267, Int.negSucc 325954867596, Int.ofNat 262936810890, Int.negSucc 346556538396, Int.ofNat 270918668897, Int.negSucc 168224687642,
    Int.ofNat 116496248629, Int.ofNat 138423933292, Int.negSucc 136449426934, Int.ofNat 298953976371, Int.negSucc 298706204222, Int.ofNat 35796588806, Int.negSucc 231631743003, Int.negSucc 471143556234,
    Int.negSucc 48515134430, Int.negSucc 493443446438, Int.ofNat 64715938362, Int.ofNat 268556011568, Int.ofNat 215332417266, Int.ofNat 744370042591, Int.ofNat 358281636410, Int.ofNat 17769391639,
    Int.negSucc 118142233924, Int.negSucc 566135520943, Int.negSucc 533528322801, Int.ofNat 11884269367, Int.ofNat 341078141991, Int.ofNat 230470155760, Int.ofNat 546528664, Int.negSucc 76385110847,
    Int.negSucc 34385907297, Int.negSucc 3294534759, Int.ofNat 1840719844, Int.ofNat 1704584822, Int.ofNat 301799070, Int.ofNat 60791332, Int.ofNat 2990363, Int.ofNat 133569,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 62384736407, Int.ofNat 124282561823, Int.negSucc 129435384449, Int.ofNat 143796218135, Int.negSucc 139356302698, Int.ofNat 177548697039, Int.negSucc 142046191996, Int.ofNat 212449225403,
    Int.negSucc 117754263015, Int.ofNat 225216785097, Int.negSucc 47417012094, Int.ofNat 186034420917, Int.ofNat 66782886652, Int.ofNat 74968268888, Int.ofNat 172641052687, Int.negSucc 90522701544,
    Int.ofNat 162273561439, Int.negSucc 239944951031, Int.negSucc 54496131724, Int.negSucc 282997682329, Int.negSucc 389197328727, Int.negSucc 187937138525, Int.negSucc 495903801634, Int.negSucc 11318684205,
    Int.negSucc 74905913550, Int.ofNat 183799114819, Int.ofNat 545312888687, Int.ofNat 333006127145, Int.ofNat 516514572556, Int.ofNat 199367586420, Int.negSucc 209687584252, Int.negSucc 290639247803,
    Int.negSucc 447228339323, Int.negSucc 325016401413, Int.ofNat 76504338073, Int.ofNat 289066842211, Int.ofNat 184898692664, Int.negSucc 4009427883, Int.negSucc 70284196842, Int.negSucc 32345121976,
    Int.negSucc 3131162134, Int.ofNat 1777694505, Int.ofNat 1730562952, Int.ofNat 312868149, Int.ofNat 64957035, Int.ofNat 3267546, Int.ofNat 149470, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 92291647777, Int.ofNat 105436798359, Int.ofNat 180691845245, Int.ofNat 114153725993, Int.ofNat 166323784184, Int.ofNat 129781220062, Int.ofNat 134044321847, Int.ofNat 146008341289,
    Int.ofNat 74339266234, Int.ofNat 147407834959, Int.negSucc 18181973704, Int.ofNat 106528537541, Int.negSucc 134931229136, Int.negSucc 8274136996, Int.negSucc 244652866021, Int.negSucc 202383090687,
    Int.negSucc 296805477671, Int.negSucc 404864302581, Int.negSucc 245708294206, Int.negSucc 448814167541, Int.negSucc 85175844482, Int.negSucc 177304848005, Int.ofNat 134403024832, Int.ofNat 312674716656,
    Int.ofNat 310587854727, Int.ofNat 566472372664, Int.ofNat 294274927617, Int.ofNat 218641318202, Int.negSucc 9193745181, Int.negSucc 332014784057, Int.negSucc 333516862717, Int.negSucc 304862145349,
    Int.negSucc 149672495222, Int.ofNat 121049466038, Int.ofNat 232359444510, Int.ofNat 134904255092, Int.negSucc 9841511620, Int.negSucc 61907055459, Int.negSucc 28871223284, Int.negSucc 2690664824,
    Int.ofNat 1665030098, Int.ofNat 1682626524, Int.ofNat 310019231, Int.ofNat 66309308, Int.ofNat 3411919, Int.ofNat 159898, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30826355994, Int.negSucc 49837543050, Int.ofNat 52244649295, Int.negSucc 70248702270, Int.ofNat 22198503939, Int.negSucc 110691199105, Int.negSucc 33243121573, Int.negSucc 168289860724,
    Int.negSucc 118915942313, Int.negSucc 233856455474, Int.negSucc 232897059059, Int.negSucc 288023597597, Int.negSucc 354590634939, Int.negSucc 301116492997, Int.negSucc 432181960555, Int.negSucc 241851108947,
    Int.negSucc 386136525612, Int.negSucc 96948118504, Int.negSucc 155568299882, Int.ofNat 105113091238, Int.ofNat 207795422477, Int.ofNat 282277501003, Int.ofNat 477473043767, Int.ofNat 318351244851,
    Int.ofNat 383317850599, Int.ofNat 136487614679, Int.negSucc 45234674918, Int.negSucc 167657681468, Int.negSucc 344400097570, Int.negSucc 279248651588, Int.negSucc 163169694977, Int.negSucc 22966264869,
    Int.ofNat 138120111376, Int.ofNat 175320118837, Int.ofNat 87527210163, Int.negSucc 15281147316, Int.negSucc 52118107023, Int.negSucc 24443524345, Int.negSucc 2060170508, Int.ofNat 1513223282,
    Int.ofNat 1566810543, Int.ofNat 293629919, Int.ofNat 64668763, Int.ofNat 3404650, Int.ofNat 163533, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 139594479351, Int.negSucc 320546344023, Int.negSucc 283030906437, Int.negSucc 338451124276, Int.negSucc 292324174808, Int.negSucc 369645214599, Int.negSucc 300054118870, Int.negSucc 403005021921,
    Int.negSucc 293984695797, Int.negSucc 418135000882, Int.negSucc 257651759402, Int.negSucc 384697305225, Int.negSucc 175123390337, Int.negSucc 269668710828, Int.negSucc 41292520093, Int.negSucc 59352836193,
    Int.ofNat 124032449938, Int.ofNat 205275175046, Int.ofNat 266751177003, Int.ofNat 406108036084, Int.ofNat 309054583774, Int.ofNat 392816796269, Int.ofNat 194140429315, Int.ofNat 124083431069,
    Int.negSucc 41487066903, Int.negSucc 202811008778, Int.negSucc 228539776649, Int.negSucc 273686072160, Int.negSucc 177257540149, Int.negSucc 46822530004, Int.ofNat 51850356457, Int.ofNat 129549997347,
    Int.ofNat 122334458460, Int.ofNat 47988701930, Int.negSucc 19013495630, Int.negSucc 41842775500, Int.negSucc 19612370183, Int.negSucc 1354378507, Int.ofNat 1334097438, Int.ofNat 1397144375,
    Int.ofNat 265813253, Int.ofNat 60252351, Int.ofNat 3246689, Int.ofNat 159898, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 180327858845, Int.negSucc 218380702837, Int.negSucc 353840437807, Int.negSucc 203915188376, Int.negSucc 330551563548, Int.negSucc 171812543128, Int.negSucc 282853356754, Int.negSucc 117039530104,
    Int.negSucc 200096877796, Int.negSucc 35815966997, Int.negSucc 74605529116, Int.ofNat 69049154926, Int.ofNat 88122904516, Int.ofNat 181511355788, Int.ofNat 256780765374, Int.ofNat 268203485153,
    Int.ofNat 368853553512, Int.ofNat 284252527646, Int.ofNat 350296545438, Int.ofNat 196310040353, Int.ofNat 172092282136, Int.ofNat 20005860403, Int.negSucc 84229062311, Int.negSucc 154680113980,
    Int.negSucc 238192161118, Int.negSucc 200140543112, Int.negSucc 165247701786, Int.negSucc 73590049668, Int.ofNat 29113118683, Int.ofNat 81842158311, Int.ofNat 103660879220, Int.ofNat 77121730295,
    Int.ofNat 18963782647, Int.negSucc 20390071468, Int.negSucc 31939118813, Int.negSucc 14892432728, Int.negSucc 685857643, Int.ofNat 1139830726, Int.ofNat 1192889587, Int.ofNat 229973303,
    Int.ofNat 53626561, Int.ofNat 2958561, Int.ofNat 149470, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r1_e0_p6 : List (List Int) := [
  [
    Int.ofNat 29021095777, Int.ofNat 2242601964, Int.ofNat 67368972024, Int.ofNat 28438324401, Int.ofNat 94724119522, Int.ofNat 79809418096, Int.ofNat 137541665583, Int.ofNat 152235365784,
    Int.ofNat 189431486677, Int.ofNat 234776385575, Int.ofNat 237878926344, Int.ofNat 305933707914, Int.ofNat 263369102640, Int.ofNat 333700862091, Int.ofNat 242990223126, Int.ofNat 285200401836,
    Int.ofNat 161455779903, Int.ofNat 149463136567, Int.ofNat 28455184833, Int.negSucc 35096877966, Int.negSucc 108277597349, Int.negSucc 177033538565, Int.negSucc 174972382990, Int.negSucc 185209821950,
    Int.negSucc 123824988163, Int.negSucc 62824366610, Int.ofNat 2436551491, Int.ofNat 63247037707, Int.ofNat 80286578597, Int.ofNat 70988310200, Int.ofNat 42025888461, Int.ofNat 633742654,
    Int.negSucc 19472487135, Int.negSucc 23088901831, Int.negSucc 10680396797, Int.negSucc 139856336, Int.ofNat 942227951, Int.ofNat 974993719, Int.ofNat 190126115, Int.ofNat 45588878,
    Int.ofNat 2576018, Int.ofNat 133569, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 132987677851, Int.ofNat 229345468592, Int.ofNat 270261716009, Int.ofNat 233092177394, Int.ofNat 280876460241, Int.ofNat 237168278087, Int.ofNat 290955864761, Int.ofNat 234777120140,
    Int.ofNat 289086173813, Int.ofNat 216442266874, Int.ofNat 260914225448, Int.ofNat 172466013207, Int.ofNat 194118061063, Int.ofNat 98118436965, Int.ofNat 87591979177, Int.ofNat 994282883,
    Int.negSucc 38124154174, Int.negSucc 93503170925, Int.negSucc 138562747258, Int.negSucc 146553595006, Int.negSucc 163819969094, Int.negSucc 127230773379, Int.negSucc 98579554892, Int.negSucc 44346869596,
    Int.ofNat 6883575624, Int.ofNat 41563237614, Int.ofNat 65269105074, Int.ofNat 61893472677, Int.ofNat 40469139909, Int.ofNat 17632117003, Int.negSucc 8665102734, Int.negSucc 16848687483,
    Int.negSucc 15727786160, Int.negSucc 7213105301, Int.ofNat 239388566, Int.ofNat 752037436, Int.ofNat 762648990, Int.ofNat 150171544, Int.ofNat 37011469, Int.ofNat 2142800,
    Int.ofNat 114090, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 78578888698, Int.ofNat 207193127757, Int.ofNat 152534015513, Int.ofNat 196907339980, Int.ofNat 137857705317, Int.ofNat 174107575056, Int.ofNat 111142718062, Int.ofNat 135466864682,
    Int.ofNat 70584093425, Int.ofNat 79010623492, Int.ofNat 16917318438, Int.ofNat 7810492059, Int.negSucc 43652934388, Int.negSucc 66299406123, Int.negSucc 97515943256, Int.negSucc 122118762495,
    Int.negSucc 125599272291, Int.negSucc 135896319127, Int.negSucc 111954516198, Int.negSucc 96933340204, Int.negSucc 57609444459, Int.negSucc 23731867403, Int.ofNat 10283103684, Int.ofNat 38243198131,
    Int.ofNat 49750181824, Int.ofNat 49614606111, Int.ofNat 38914658327, Int.ofNat 17354367797, Int.ofNat 2886701067, Int.negSucc 11524564649, Int.negSucc 13338292886, Int.negSucc 10026737128,
    Int.negSucc 4567955256, Int.ofNat 448889040, Int.ofNat 578221562, Int.ofNat 570713051, Int.ofNat 113295151, Int.ofNat 28689054, Int.ofNat 1702529, Int.ofNat 93135,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9229772966, Int.negSucc 5671618658, Int.ofNat 12730095453, Int.negSucc 15038203794, Int.negSucc 4040920017, Int.negSucc 32860465488, Int.negSucc 30220489470, Int.negSucc 56773667606,
    Int.negSucc 61984090119, Int.negSucc 82154087254, Int.negSucc 92330854555, Int.negSucc 101710660448, Int.negSucc 111217274152, Int.negSucc 106517093499, Int.negSucc 108240895219, Int.negSucc 89461498228,
    Int.negSucc 78477425172, Int.negSucc 50800768602, Int.negSucc 29225736825, Int.negSucc 2651237474, Int.ofNat 18550405563, Int.ofNat 33470404840, Int.ofNat 40672036790, Int.ofNat 39811034231,
    Int.ofNat 29292862016, Int.ofNat 19120013501, Int.ofNat 3044041660, Int.negSucc 4355492528, Int.negSucc 10608504957, Int.negSucc 9714261199, Int.negSucc 5923901780, Int.negSucc 2695355616,
    Int.ofNat 516584439, Int.ofNat 427267605, Int.ofNat 408413618, Int.ofNat 81618145, Int.ofNat 21226606, Int.ofNat 1291757, Int.ofNat 72645, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42160157230, Int.negSucc 82285542304, Int.negSucc 85467378011, Int.negSucc 85372946852, Int.negSucc 88211436767, Int.negSucc 89938078784, Int.negSucc 90494480772, Int.negSucc 92850896272,
    Int.negSucc 89112847642, Int.negSucc 89915658499, Int.negSucc 80412426189, Int.negSucc 77107034971, Int.negSucc 61760893310, Int.negSucc 52780470275, Int.negSucc 33701462295, Int.negSucc 20221826736,
    Int.negSucc 1792397196, Int.ofNat 11382504584, Int.ofNat 23873005919, Int.ofNat 30073140129, Int.ofNat 33280059263, Int.ofNat 28760272607, Int.ofNat 24053827436, Int.ofNat 12440500415,
    Int.ofNat 5726975142, Int.negSucc 3777342169, Int.negSucc 6609431757, Int.negSucc 8074531065, Int.negSucc 6525784808, Int.negSucc 3192853292, Int.negSucc 1466939209, Int.ofNat 486118982,
    Int.ofNat 302739448, Int.ofNat 279357996, Int.ofNat 56126058, Int.ofNat 14986091, Int.ofNat 935646, Int.ofNat 54127, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33236577915, Int.negSucc 63459840804, Int.negSucc 65249359950, Int.negSucc 60753212821, Int.negSucc 61238047206, Int.negSucc 54810772634, Int.negSucc 53589862762, Int.negSucc 44877831873,
    Int.negSucc 41468821594, Int.negSucc 30585125793, Int.negSucc 24898271204, Int.negSucc 12774018626, Int.negSucc 5693792204, Int.ofNat 5807723768, Int.ofNat 12115186041, Int.ofNat 20598496183,
    Int.ofNat 23219827315, Int.ofNat 26793983127, Int.ofNat 23728976630, Int.ofNat 22309700436, Int.ofNat 14485908692, Int.ofNat 10363563616, Int.ofNat 1996019556, Int.negSucc 1355046761,
    Int.negSucc 5604626865, Int.negSucc 6138861556, Int.negSucc 5336726446, Int.negSucc 4044891540, Int.negSucc 1524930210, Int.negSucc 723594088, Int.ofNat 402438201, Int.ofNat 205248914,
    Int.ofNat 182540634, Int.ofNat 36827416, Int.ofNat 10091948, Int.ofNat 646749, Int.ofNat 38514, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7274637347, Int.negSucc 16912583733, Int.negSucc 13137783061, Int.negSucc 14103307265, Int.negSucc 8996799177, Int.negSucc 8674428500, Int.negSucc 2487589278, Int.negSucc 1175373051,
    Int.ofNat 5559790683, Int.ofNat 7241070617, Int.ofNat 13658949148, Int.ofNat 14708145278, Int.ofNat 19721365475, Int.ofNat 18949774543, Int.ofNat 21599065792, Int.ofNat 18185708770,
    Int.ofNat 18158924839, Int.ofNat 12401260027, Int.ofNat 10422245105, Int.ofNat 4092941793, Int.ofNat 1742174536, Int.negSucc 2656306955, Int.negSucc 3866216337, Int.negSucc 4876217453,
    Int.negSucc 4602034758, Int.negSucc 3106072282, Int.negSucc 2308750297, Int.negSucc 603539788, Int.negSucc 312372812, Int.ofNat 301963036, Int.ofNat 132891081, Int.ofNat 113873901,
    Int.ofNat 23046653, Int.ofNat 6479640, Int.ofNat 426458, Int.ofNat 26160, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2784475382, Int.ofNat 9490201164, Int.ofNat 6101782942, Int.ofNat 10706238304, Int.ofNat 7560762996, Int.ofNat 12816349005, Int.ofNat 9520301294, Int.ofNat 15175767906,
    Int.ofNat 11278156044, Int.ofNat 16869713421, Int.ofNat 11960219951, Int.ofNat 16904267490, Int.ofNat 10800156044, Int.ofNat 14586407306, Int.ofNat 7579898991, Int.ofNat 10008264192,
    Int.ofNat 3019431652, Int.ofNat 4337508805, Int.negSucc 1279142561, Int.negSucc 498326675, Int.negSucc 3618878840, Int.negSucc 2865928148, Int.negSucc 3403739726, Int.negSucc 2603755549,
    Int.negSucc 1686324854, Int.negSucc 1141316878, Int.negSucc 220889803, Int.negSucc 116065168, Int.ofNat 191052174, Int.ofNat 79077721, Int.ofNat 66584900, Int.ofNat 13663545,
    Int.ofNat 3958432, Int.ofNat 268122, Int.ofNat 16955, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r1_e0_M : List (List Int) := c2_LHB_4_r1_e0_p0 ++ c2_LHB_4_r1_e0_p1 ++ c2_LHB_4_r1_e0_p2 ++ c2_LHB_4_r1_e0_p3 ++ c2_LHB_4_r1_e0_p4 ++ c2_LHB_4_r1_e0_p5 ++ c2_LHB_4_r1_e0_p6
private def c2_LHB_4_r1_e0 : List (List Int) × Nat := (c2_LHB_4_r1_e0_M, 30637652231369925)
private def c2_LHB_4_r1 : List (List (List Int) × Nat) := [c2_LHB_4_r1_e0]

private def c2_LHB_4_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 1569328396326691701, Int.negSucc 2481910440702829871, Int.ofNat 958721785275799028, Int.ofNat 465754712799452288, Int.negSucc 1071967763606663869, Int.ofNat 837124080214450971, Int.negSucc 254806189929502214, Int.negSucc 175031073443555700,
    Int.ofNat 280156409364183444, Int.negSucc 177991351510258414, Int.ofNat 49433362126221799, Int.ofNat 16236289333371976, Int.negSucc 25327031725747076, Int.ofNat 14188578131381377, Int.negSucc 4855654573112255, Int.ofNat 1136731071109970,
    Int.negSucc 254361216913708, Int.ofNat 84819795581398, Int.negSucc 18050266962208, Int.negSucc 8660784968813, Int.ofNat 7284138885867, Int.ofNat 633295582374, Int.negSucc 2904175690729, Int.ofNat 480324367510,
    Int.ofNat 1102641888491, Int.negSucc 589485421464, Int.negSucc 449345236525, Int.ofNat 461251141159, Int.negSucc 100873436806, Int.negSucc 246268806011, Int.ofNat 183448273576, Int.negSucc 35576198602,
    Int.negSucc 13842476398, Int.ofNat 121079672766, Int.negSucc 42643634916, Int.ofNat 69567097891, Int.ofNat 95094946135, Int.negSucc 117034785450, Int.negSucc 2418729780, Int.ofNat 104045018321,
    Int.negSucc 113534022618, Int.negSucc 132766592022, Int.ofNat 80098511775, Int.ofNat 47360218583, Int.negSucc 101438794311, Int.negSucc 3196776679, Int.ofNat 164016587213, Int.ofNat 103435149906,
    Int.negSucc 78461105331, Int.negSucc 133198562263, Int.negSucc 44805917938, Int.ofNat 41339723105, Int.ofNat 51361947883, Int.ofNat 18520537933, Int.negSucc 7297736663, Int.negSucc 11950102698,
    Int.negSucc 6266292984, Int.negSucc 878002361, Int.ofNat 1172717308, Int.ofNat 1138766102, Int.ofNat 609940332, Int.ofNat 226636772, Int.ofNat 60330877, Int.ofNat 8699730,
    Int.negSucc 1234221, Int.negSucc 1442177, Int.negSucc 618106, Int.negSucc 193135, Int.negSucc 49207, Int.negSucc 10652, Int.negSucc 2010, Int.negSucc 332,
    Int.negSucc 49, Int.negSucc 6, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 1154185397507762544, Int.ofNat 1441928491539047778, Int.ofNat 488170531992823988, Int.negSucc 2070899694240045525, Int.ofNat 2344897284785990767, Int.negSucc 1449634449262101200, Int.ofNat 257679925832292262, Int.ofNat 468507462340023878,
    Int.negSucc 563473896028769117, Int.ofNat 318172041124998753, Int.negSucc 69457331917761134, Int.negSucc 43006889614430981, Int.ofNat 50548725339504520, Int.negSucc 26035649726245105, Int.ofNat 8297680587526000, Int.negSucc 1801336316218894,
    Int.ofNat 405707065523509, Int.negSucc 147268032844158, Int.ofNat 27822145541387, Int.ofNat 19570211854881, Int.negSucc 13689147342658, Int.negSucc 2479089984988, Int.ofNat 6333602552727, Int.negSucc 1301618384801,
    Int.negSucc 2195498280062, Int.ofNat 1118972053601, Int.ofNat 287165871692, Int.negSucc 509075625681, Int.negSucc 267969340455, Int.ofNat 248480619507, Int.ofNat 132658113222, Int.negSucc 392769627394,
    Int.ofNat 236557708193, Int.ofNat 330607171283, Int.negSucc 279308654182, Int.ofNat 154428623511, Int.ofNat 297097669182, Int.negSucc 275927065380, Int.negSucc 47143703700, Int.ofNat 239180598067,
    Int.negSucc 220454273222, Int.negSucc 276856487726, Int.ofNat 161160646266, Int.ofNat 97154968162, Int.negSucc 202467146619, Int.negSucc 6851824438, Int.ofNat 330596333894, Int.ofNat 205040588470,
    Int.negSucc 160618120103, Int.negSucc 265265325908, Int.negSucc 88168926037, Int.ofNat 83655439081, Int.ofNat 102604312210, Int.ofNat 36324976638, Int.negSucc 14731629856, Int.negSucc 23972850668,
    Int.negSucc 12409729296, Int.negSucc 1682832981, Int.ofNat 2346916031, Int.ofNat 2284715095, Int.ofNat 1205802258, Int.ofNat 451541730, Int.ofNat 117946274, Int.ofNat 17194591,
    Int.negSucc 2613442, Int.negSucc 2867066, Int.negSucc 1228202, Int.negSucc 382098, Int.negSucc 96986, Int.negSucc 20996, Int.negSucc 3938, Int.negSucc 652,
    Int.negSucc 95, Int.negSucc 13, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 2543921972358993342, Int.ofNat 4989131787366207160, Int.negSucc 4543049768729777406, Int.ofNat 3523120293382657695, Int.negSucc 2018987588431854916, Int.ofNat 512496587376557878, Int.ofNat 467153308561039487, Int.negSucc 737523981502753412,
    Int.ofNat 523469032941286285, Int.negSucc 194929456054079132, Int.negSucc 12214590064168425, Int.ofNat 67884660686604777, Int.negSucc 47484238269798072, Int.ofNat 18727552892822242, Int.negSucc 4384714793324850, Int.ofNat 607693225126470,
    Int.negSucc 170474988964502, Int.ofNat 97381253523546, Int.negSucc 7176220007832, Int.negSucc 24357959277850, Int.ofNat 11433939532630, Int.ofNat 4143835400175, Int.negSucc 5687402034635, Int.negSucc 129431126892,
    Int.ofNat 2496150462596, Int.negSucc 856198740787, Int.negSucc 1104750799351, Int.ofNat 855568429587, Int.negSucc 97098574157, Int.negSucc 484516526278, Int.ofNat 310100356867, Int.negSucc 51720762047,
    Int.ofNat 7735105161, Int.ofNat 212640242269, Int.negSucc 92620562356, Int.ofNat 164200923915, Int.ofNat 176648014185, Int.negSucc 247406203168, Int.ofNat 10637690948, Int.ofNat 204900535274,
    Int.negSucc 241029319010, Int.negSucc 256363311600, Int.ofNat 169429625707, Int.ofNat 86251112200, Int.negSucc 205307124865, Int.ofNat 5500139929, Int.ofNat 332609717310, Int.ofNat 196285756771,
    Int.negSucc 166658552422, Int.negSucc 264813695682, Int.negSucc 82636536691, Int.ofNat 86389460817, Int.ofNat 101781154333, Int.ofNat 34826877470, Int.negSucc 15700183943, Int.negSucc 23853279691,
    Int.negSucc 12131946062, Int.negSucc 1499245598, Int.ofNat 2412702879, Int.ofNat 2257927568, Int.ofNat 1189179196, Int.ofNat 435626117, Int.ofNat 113680785, Int.ofNat 15526616,
    Int.negSucc 2778435, Int.negSucc 2860689, Int.negSucc 1198760, Int.negSucc 369484, Int.negSucc 93161, Int.negSucc 19974, Int.negSucc 3733, Int.negSucc 611,
    Int.negSucc 89, Int.negSucc 11, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 3847452548268115512, Int.negSucc 6876641649268191287, Int.ofNat 4749646630298875255, Int.negSucc 2138448381725876154, Int.negSucc 38018433500056916, Int.ofNat 1203801661985979506, Int.negSucc 1344096047027407300, Int.ofNat 880104607404343089,
    Int.negSucc 323157163198435659, Int.negSucc 21442413509923844, Int.ofNat 120468217421056063, Int.negSucc 88037966599463527, Int.ofNat 35089623209362807, Int.negSucc 6440002477118462, Int.negSucc 911740837022752, Int.ofNat 707280561746647,
    Int.negSucc 28223874014951, Int.negSucc 46192265389025, Int.negSucc 21392037175427, Int.ofNat 29545047438336, Int.negSucc 6279539901848, Int.negSucc 7802240158596, Int.ofNat 5629935043122, Int.ofNat 855881368056,
    Int.negSucc 2577210917414, Int.ofNat 364091800026, Int.ofNat 690737794574, Int.negSucc 330180414595, Int.negSucc 516198170896, Int.ofNat 282583561110, Int.ofNat 232733879933, Int.negSucc 441462415943,
    Int.ofNat 225921494391, Int.ofNat 351003032045, Int.negSucc 276249419160, Int.ofNat 152442059083, Int.ofNat 276338953344, Int.negSucc 276050729590, Int.negSucc 26910427490, Int.ofNat 223011098670,
    Int.negSucc 241087787965, Int.negSucc 255992778848, Int.ofNat 176400502952, Int.ofNat 79479868672, Int.negSucc 205543358485, Int.ofNat 17115605085, Int.ofNat 338462331239, Int.ofNat 183756944080,
    Int.negSucc 179700494122, Int.negSucc 261704549707, Int.negSucc 74072035833, Int.ofNat 90793523948, Int.ofNat 100572289220, Int.ofNat 31889287963, Int.negSucc 16886927970, Int.negSucc 23825145216,
    Int.negSucc 11612831660, Int.negSucc 1174084266, Int.ofNat 2473984311, Int.ofNat 2242106663, Int.ofNat 1145388654, Int.ofNat 416295793, Int.ofNat 104599850, Int.ofNat 13521758,
    Int.negSucc 3165354, Int.negSucc 2817823, Int.negSucc 1152418, Int.negSucc 349379, Int.negSucc 86820, Int.negSucc 18437, Int.negSucc 3395, Int.negSucc 551,
    Int.negSucc 79, Int.negSucc 10, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 1456259486705828453, Int.ofNat 2071462239212232427, Int.negSucc 61145078942973139, Int.negSucc 1951530377430780407, Int.ofNat 2953522247064523474, Int.negSucc 2688573435294824253, Int.ofNat 1644794483553096223, Int.negSucc 557682375181910714,
    Int.negSucc 99796894665096354, Int.ofNat 282331431855567041, Int.negSucc 202496948964733105, Int.ofNat 78662644485055262, Int.negSucc 8922240415023216, Int.negSucc 8630089180078939, Int.ofNat 5572511808921379, Int.negSucc 1384369809079633,
    Int.ofNat 43193245564859, Int.ofNat 7518787028106, Int.ofNat 52105187070542, Int.negSucc 30171734406842, Int.negSucc 2020035693664, Int.ofNat 10920155012479, Int.negSucc 3603769998687, Int.negSucc 3358453981702,
    Int.ofNat 2765616188031, Int.ofNat 277517256228, Int.negSucc 1549296633314, Int.ofNat 535188343068, Int.ofNat 190807790101, Int.negSucc 401277152903, Int.ofNat 127911652023, Int.negSucc 13660708784,
    Int.ofNat 125690781347, Int.ofNat 128334099029, Int.negSucc 120464597678, Int.ofNat 237033833103, Int.ofNat 138362888862, Int.negSucc 284553021298, Int.ofNat 54840047671, Int.ofNat 192650125649,
    Int.negSucc 279827788191, Int.negSucc 226485261737, Int.ofNat 194297031256, Int.ofNat 59681742010, Int.negSucc 209735640876, Int.ofNat 41842479319, Int.ofNat 343381784591, Int.ofNat 162847708156,
    Int.negSucc 194304208144, Int.negSucc 258037005579, Int.negSucc 61509517874, Int.ofNat 96565003229, Int.ofNat 98290494106, Int.ofNat 28181090541, Int.negSucc 18758550457, Int.negSucc 23552537450,
    Int.negSucc 10911731592, Int.negSucc 764276544, Int.ofNat 2586012820, Int.ofNat 2189724029, Int.ofNat 1097500385, Int.ofNat 384992486, Int.ofNat 94265989, Int.ofNat 10508653,
    Int.negSucc 3535047, Int.negSucc 2761756, Int.negSucc 1087195, Int.negSucc 322083, Int.negSucc 78720, Int.negSucc 16401, Int.negSucc 2978, Int.negSucc 473,
    Int.negSucc 67, Int.negSucc 8, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 2029953115930877440, Int.ofNat 4407380438754490739, Int.negSucc 5051546333553145968, Int.ofNat 5168871123234101524, Int.negSucc 4260707069470562284, Int.ofNat 2573712875734994235, Int.negSucc 853893690119248226, Int.negSucc 254176873692645266,
    Int.ofNat 599730638577803844, Int.negSucc 457175469226147831, Int.ofNat 195597072018456917, Int.negSucc 26350827277444654, Int.negSucc 26244686318827122, Int.ofNat 20953872905548247, Int.negSucc 7260170086931357, Int.ofNat 974039669901618,
    Int.ofNat 98888974347397, Int.ofNat 47095105883324, Int.negSucc 82727776560470, Int.ofNat 22706132079229, Int.ofNat 13712678919582, Int.negSucc 13821403658289, Int.ofNat 1088266556375, Int.ofNat 4755888527758,
    Int.negSucc 2130165098948, Int.negSucc 1371170864299, Int.ofNat 1131430205652, Int.ofNat 223038567705, Int.negSucc 927561661171, Int.ofNat 240150512262, Int.ofNat 431255593659, Int.negSucc 480320182898,
    Int.ofNat 179681597426, Int.ofNat 367578304913, Int.negSucc 244100186061, Int.ofNat 148160983544, Int.ofNat 218376305073, Int.negSucc 266582640315, Int.ofNat 17943515555, Int.ofNat 181371921107,
    Int.negSucc 278631436084, Int.negSucc 207685446296, Int.ofNat 201575485827, Int.ofNat 41303864827, Int.negSucc 205976770671, Int.ofNat 66408788069, Int.ofNat 348088281832, Int.ofNat 137944873239,
    Int.negSucc 214457891656, Int.negSucc 250619395566, Int.negSucc 45638930823, Int.ofNat 103133446438, Int.ofNat 95222025689, Int.ofNat 23060288907, Int.negSucc 20682209721, Int.negSucc 23220754967,
    Int.negSucc 9989413515, Int.negSucc 230766407, Int.ofNat 2673129279, Int.ofNat 2139127941, Int.ofNat 1025812807, Int.ofNat 350572873, Int.ofNat 80821626, Int.ofNat 7356616,
    Int.negSucc 3956104, Int.negSucc 2666523, Int.negSucc 1004356, Int.negSucc 289711, Int.negSucc 69051, Int.negSucc 14104, Int.negSucc 2501, Int.negSucc 389,
    Int.negSucc 53, Int.negSucc 6, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 3380379701232317830, Int.negSucc 6608278775552744821, Int.ofNat 5990031013383361183, Int.negSucc 4662504028218094106, Int.ofNat 2730691218388335023, Int.negSucc 755545251929118462, Int.negSucc 607852092726245582, Int.ofNat 1074880796990468312,
    Int.negSucc 859928465452408623, Int.ofNat 414408758432347493, Int.negSucc 80231654604065587, Int.negSucc 51235987961924935, Int.ofNat 54241235788379613, Int.negSucc 23916937327114235, Int.ofNat 4910809537338423, Int.ofNat 186630994605593,
    Int.negSucc 170544702534148, Int.negSucc 148295918416605, Int.ofNat 99029514948394, Int.negSucc 1424026174699, Int.negSucc 26806731823454, Int.ofNat 13106095793395, Int.ofNat 4057349675957, Int.negSucc 7267262505396,
    Int.ofNat 1241301926292, Int.ofNat 2277773255096, Int.negSucc 1592363280832, Int.negSucc 282239451480, Int.ofNat 505502536786, Int.negSucc 84215996651, Int.negSucc 175942556322, Int.negSucc 23709606004,
    Int.ofNat 344223658009, Int.ofNat 12329831070, Int.negSucc 181743381542, Int.ofNat 342781805968, Int.ofNat 83736028622, Int.negSucc 333295847348, Int.ofNat 118389704872, Int.ofNat 162918707892,
    Int.negSucc 332077899236, Int.negSucc 169826350635, Int.ofNat 225132450238, Int.ofNat 12801663172, Int.negSucc 207095143432, Int.ofNat 103299131700, Int.ofNat 350978273077, Int.ofNat 102524991356,
    Int.negSucc 234422638820, Int.negSucc 240320163070, Int.negSucc 26216161315, Int.ofNat 110196958680, Int.ofNat 90456321421, Int.ofNat 17263437782, Int.negSucc 22979697358, Int.negSucc 22562432539,
    Int.negSucc 8851136986, Int.ofNat 335712439, Int.ofNat 2784822471, Int.ofNat 2049491969, Int.ofNat 947984148, Int.ofNat 308426058, Int.ofNat 66709552, Int.ofNat 3942535,
    Int.negSucc 4306017, Int.negSucc 2527608, Int.negSucc 908289, Int.negSucc 252837, Int.negSucc 58685, Int.negSucc 11655, Int.negSucc 2013, Int.negSucc 305,
    Int.negSucc 41, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 2025087125318706233, Int.ofNat 3725462323184982294, Int.negSucc 2769529441248981220, Int.ofNat 1329170937809799092, Int.ofNat 204143570212226252, Int.negSucc 1307825239710073158, Int.ofNat 1648990110281185149, Int.negSucc 1308173945050014722,
    Int.ofNat 680449877860009115, Int.negSucc 162436861391704555, Int.negSucc 80289688038720030, Int.ofNat 108451732387533747, Int.negSucc 57703816257592744, Int.ofNat 15519573450298521, Int.negSucc 255207436101809, Int.negSucc 1005844029383140,
    Int.negSucc 65639743005380, Int.ofNat 271177606548409, Int.negSucc 77955029411825, Int.negSucc 32099044862530, Int.ofNat 36279410590701, Int.negSucc 8123967246679, Int.negSucc 9677595815877, Int.ofNat 7247911796279,
    Int.ofNat 1156941360923, Int.negSucc 3642997872426, Int.ofNat 730525652476, Int.ofNat 1279321668034, Int.negSucc 1190305980640, Int.negSucc 53974320971, Int.ofNat 653165200468, Int.negSucc 385275559374,
    Int.ofNat 75019658600, Int.ofNat 320646318000, Int.negSucc 140600974585, Int.ofNat 148363348842, Int.ofNat 95460996739, Int.negSucc 232952123030, Int.ofNat 92954914469, Int.ofNat 99832235394,
    Int.negSucc 323517447021, Int.negSucc 122361427300, Int.ofNat 224891336872, Int.negSucc 20090525676, Int.negSucc 191937677826, Int.ofNat 141013782923, Int.ofNat 346594518527, Int.ofNat 63203950098,
    Int.negSucc 256718068401, Int.negSucc 224811315914, Int.negSucc 3559662977, Int.ofNat 116563279324, Int.ofNat 84386443059, Int.ofNat 10248336513, Int.negSucc 25051901112, Int.negSucc 21635021561,
    Int.negSucc 7545597959, Int.ofNat 986821580, Int.ofNat 2844596079, Int.ofNat 1949747557, Int.ofNat 852967683, Int.ofNat 264042795, Int.ofNat 51857907, Int.ofNat 649404,
    Int.negSucc 4519252, Int.negSucc 2353114, Int.negSucc 797951, Int.negSucc 214354, Int.negSucc 48046, Int.negSucc 9243, Int.negSucc 1547, Int.negSucc 226,
    Int.negSucc 29, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def c2_LHB_4_r2_e0_p1 : List (List Int) := [
  [
    Int.negSucc 128932737971644216, Int.ofNat 465155869717841205, Int.negSucc 1012714552084909582, Int.ofNat 1674757862777717985, Int.negSucc 2124453305972978463, Int.ofNat 2099204016511702559, Int.negSucc 1585845792813612064, Int.ofNat 841920193633520128,
    Int.negSucc 207705645175129239, Int.negSucc 123377901951886669, Int.ofNat 179543607279365788, Int.negSucc 108488417971335674, Int.ofNat 35128530866826209, Int.negSucc 2102888693655163, Int.negSucc 2928831558409278, Int.ofNat 573832716917589,
    Int.ofNat 527830172464967, Int.negSucc 298887313425151, Int.ofNat 264892795416, Int.ofNat 68365060565007, Int.negSucc 36150901956209, Int.negSucc 2750180797050, Int.ofNat 15782677541378, Int.negSucc 6602935397131,
    Int.negSucc 3687558639713, Int.ofNat 3846414195096, Int.negSucc 169209004933, Int.negSucc 1519164180581, Int.ofNat 422666476329, Int.ofNat 600962077387, Int.negSucc 476114761598, Int.negSucc 184055302536,
    Int.ofNat 630997228222, Int.negSucc 72701826356, Int.negSucc 277183883570, Int.ofNat 434462092711, Int.ofNat 28014891357, Int.negSucc 362785291036, Int.ofNat 178729559736, Int.ofNat 101275908670,
    Int.negSucc 373223753155, Int.negSucc 80191296007, Int.ofNat 243038201146, Int.negSucc 53612552974, Int.negSucc 181558740562, Int.ofNat 186441351366, Int.ofNat 338855745853, Int.ofNat 12297717584,
    Int.negSucc 275878043330, Int.negSucc 203550699234, Int.ofNat 21376218251, Int.ofNat 122001072107, Int.ofNat 75999843532, Int.ofNat 2854883624, Int.negSucc 27021047008, Int.negSucc 20317379997,
    Int.negSucc 6018783434, Int.ofNat 1597095496, Int.ofNat 2893912661, Int.ofNat 1813156780, Int.ofNat 750979811, Int.ofNat 217656936, Int.ofNat 37131903, Int.negSucc 2145413,
    Int.negSucc 4623663, Int.negSucc 2121647, Int.negSucc 683120, Int.negSucc 175250, Int.negSucc 37825, Int.negSucc 7018, Int.negSucc 1126, Int.negSucc 159,
    Int.negSucc 20, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 1215676109749747514, Int.negSucc 2457745151029606612, Int.ofNat 2487550936863185451, Int.negSucc 2395961191927804694, Int.ofNat 2058797674195196652, Int.negSucc 1459265136381283987, Int.ofNat 740709370711336420, Int.negSucc 133496208233168077,
    Int.negSucc 198430487207120291, Int.ofNat 255439340847871871, Int.negSucc 164131258072112528, Int.ofNat 59865939030936077, Int.negSucc 5268043846396569, Int.negSucc 6127137406096997, Int.ofNat 2222861360864807, Int.ofNat 756778364067981,
    Int.negSucc 776036521597957, Int.ofNat 138123164176683, Int.ofNat 103343562599251, Int.negSucc 83063684904840, Int.ofNat 20814245395286, Int.ofNat 16858984440852, Int.negSucc 18786719915069, Int.ofNat 1791197619796,
    Int.ofNat 7281580606837, Int.negSucc 4047372713932, Int.negSucc 1414024321049, Int.ofNat 2286686750196, Int.negSucc 711707049195, Int.negSucc 636676672757, Int.ofNat 651571944085, Int.negSucc 15409390030,
    Int.negSucc 48075394428, Int.ofNat 118788466177, Int.ofNat 58685923226, Int.ofNat 175630513593, Int.negSucc 111682290577, Int.negSucc 167208746320, Int.ofNat 195069189813, Int.negSucc 29971477817,
    Int.negSucc 356530763559, Int.ofNat 3535476415, Int.ofNat 227291159703, Int.negSucc 100707624961, Int.negSucc 146403376364, Int.ofNat 233758753387, Int.ofNat 314496356599, Int.negSucc 41302385154,
    Int.negSucc 291736150296, Int.negSucc 175984069816, Int.ofNat 48412227725, Int.ofNat 124745229892, Int.ofNat 65954356462, Int.negSucc 5226469326, Int.negSucc 28415190741, Int.negSucc 18533561537,
    Int.negSucc 4432213327, Int.ofNat 2226410963, Int.ofNat 2868645672, Int.ofNat 1656656203, Int.ofNat 642076567, Int.ofNat 170692411, Int.ofNat 24039080, Int.negSucc 4596982,
    Int.negSucc 4479750, Int.negSucc 1869958, Int.negSucc 563269, Int.negSucc 138104, Int.negSucc 28542, Int.negSucc 5050, Int.negSucc 780, Int.negSucc 104,
    Int.negSucc 12, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 994647661251214558, Int.ofNat 1926406984577986278, Int.negSucc 1727268158978497937, Int.ofNat 1376655357883198391, Int.negSucc 894586502055174089, Int.ofNat 368517824638305880, Int.ofNat 65218700311883677, Int.negSucc 296245763999781851,
    Int.ofNat 312708322606069156, Int.negSucc 201949986576847227, Int.ofNat 78234414282208190, Int.negSucc 7382023944794137, Int.negSucc 10243246496583895, Int.ofNat 4813631016276151, Int.ofNat 848543042885466, Int.negSucc 1574946123767393,
    Int.ofNat 469752437850533, Int.ofNat 134216769198646, Int.negSucc 161094914375890, Int.ofNat 62476872433578, Int.ofNat 4385263435333, Int.negSucc 29279541847462, Int.ofNat 16816931167337, Int.ofNat 4262098429414,
    Int.negSucc 9197208560282, Int.ofNat 1757684963185, Int.ofNat 2966938892114, Int.negSucc 2112962555803, Int.negSucc 569959255963, Int.ofNat 1436813438391, Int.negSucc 450603132956, Int.negSucc 529621131765,
    Int.ofNat 820387684230, Int.negSucc 31136538351, Int.negSucc 355336431158, Int.ofNat 419558050430, Int.negSucc 15095273696, Int.negSucc 317109276324, Int.ofNat 198215312892, Int.negSucc 9424806935,
    Int.negSucc 363590458876, Int.ofNat 41522846927, Int.ofNat 220248382778, Int.negSucc 129021592122, Int.negSucc 112887562164, Int.ofNat 277071908335, Int.ofNat 284657889914, Int.negSucc 103737683188,
    Int.negSucc 300396539859, Int.negSucc 140495014489, Int.ofNat 75127435478, Int.ofNat 124756114958, Int.ofNat 53398462598, Int.negSucc 13082418192, Int.negSucc 29125845666, Int.negSucc 16385283309,
    Int.negSucc 2685720683, Int.ofNat 2732900196, Int.ofNat 2797705851, Int.ofNat 1474617270, Int.ofNat 528068646, Int.ofNat 127772726, Int.ofNat 11861853, Int.negSucc 6065332,
    Int.negSucc 4234469, Int.negSucc 1577902, Int.negSucc 448963, Int.negSucc 104271, Int.negSucc 20444, Int.negSucc 3464, Int.negSucc 501, Int.negSucc 64,
    Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 321843318642102014, Int.negSucc 587107728216985351, Int.ofNat 425606433342648096, Int.negSucc 188034645429067785, Int.negSucc 70055235053020708, Int.ofNat 274051215125463405, Int.negSucc 361396464053165616, Int.ofNat 320279318241331983,
    Int.negSucc 200252211950743629, Int.ofNat 77920407863675926, Int.negSucc 5256027633245165, Int.negSucc 14181232701149574, Int.ofNat 7287699606639250, Int.ofNat 951491083375841, Int.negSucc 2640443410369877, Int.ofNat 1028365223747207,
    Int.ofNat 147763101984980, Int.negSucc 289350342030231, Int.ofNat 122557055489006, Int.negSucc 16120369494899, Int.negSucc 30218880112550, Int.ofNat 34814089423131, Int.negSucc 8529348610247, Int.negSucc 12448146329728,
    Int.ofNat 9697184244141, Int.ofNat 610987820107, Int.negSucc 4238812487168, Int.ofNat 1647620627121, Int.ofNat 840226845687, Int.negSucc 1051178057922, Int.ofNat 70705581779, Int.ofNat 600599028905,
    Int.negSucc 32562307398, Int.negSucc 288803328737, Int.ofNat 296026025400, Int.ofNat 258526185064, Int.negSucc 369851422013, Int.negSucc 83143455745, Int.ofNat 293542050112, Int.negSucc 190877508787,
    Int.negSucc 345452062178, Int.ofNat 152377495535, Int.ofNat 185558748533, Int.negSucc 180043973788, Int.negSucc 52739110856, Int.ofNat 322243703897, Int.ofNat 229794329601, Int.negSucc 165383128693,
    Int.negSucc 298088156300, Int.negSucc 99204024909, Int.ofNat 101132946931, Int.ofNat 120055252301, Int.ofNat 39401940118, Int.negSucc 20661314086, Int.negSucc 28954619008, Int.negSucc 13689200150,
    Int.negSucc 1044208246, Int.ofNat 3173493349, Int.ofNat 2647625753, Int.ofNat 1270135339, Int.ofNat 419937727, Int.ofNat 86436054, Int.ofNat 2945681, Int.negSucc 7108970,
    Int.negSucc 3756789, Int.negSucc 1291051, Int.negSucc 341899, Int.negSucc 74881, Int.negSucc 13962, Int.negSucc 2205, Int.negSucc 305, Int.negSucc 35,
    Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 91359608915592384, Int.negSucc 202948413817925566, Int.ofNat 255232521142999317, Int.negSucc 315872891428242195, Int.ofNat 352214539055628698, Int.negSucc 336368112208085311, Int.ofNat 262635358350991271, Int.negSucc 155573058206177175,
    Int.ofNat 57074431384009860, Int.ofNat 1089950506819036, Int.negSucc 16051618465601992, Int.ofNat 7958400502699171, Int.ofNat 1480475055708417, Int.negSucc 3750505961572478, Int.ofNat 1670797487267614, Int.ofNat 156757863416307,
    Int.negSucc 480929732772085, Int.ofNat 209919761994414, Int.negSucc 34025040624624, Int.negSucc 22571160182555, Int.ofNat 44688677867521, Int.negSucc 29512771228993, Int.negSucc 5498261343957, Int.ofNat 17831491800857,
    Int.negSucc 6022400172502, Int.negSucc 5210860919022, Int.ofNat 4930333443358, Int.negSucc 395511667484, Int.negSucc 2137521732018, Int.ofNat 1569933787010, Int.ofNat 201043693033, Int.negSucc 816606883458,
    Int.ofNat 611547504982, Int.ofNat 175289891566, Int.negSucc 280199902018, Int.ofNat 195852123194, Int.negSucc 54982854220, Int.negSucc 134133568392, Int.ofNat 138593810172, Int.negSucc 174779834773,
    Int.negSucc 260229436841, Int.ofNat 176258371794, Int.ofNat 130457994344, Int.negSucc 185913099509, Int.ofNat 13500300426, Int.ofNat 343438299030, Int.ofNat 167646692677, Int.negSucc 226467146006,
    Int.negSucc 284391757527, Int.negSucc 50532834562, Int.ofNat 122774146104, Int.ofNat 111086625144, Int.ofNat 23621155961, Int.negSucc 27138091997, Int.negSucc 27587536266, Int.negSucc 10813534623,
    Int.ofNat 612273763, Int.ofNat 3428850210, Int.ofNat 2429676763, Int.ofNat 1061833200, Int.ofNat 311440948, Int.ofNat 53836203, Int.negSucc 4578341, Int.negSucc 7129481,
    Int.negSucc 3235525, Int.negSucc 1002221, Int.negSucc 248262, Int.negSucc 51197, Int.negSucc 8857, Int.negSucc 1333, Int.negSucc 167, Int.negSucc 19,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 152962051926526441, Int.ofNat 304118573816956307, Int.negSucc 295537937306319421, Int.ofNat 272543453518204097, Int.negSucc 228251092311985642, Int.ofNat 163348824139507472, Int.negSucc 90043666561691288, Int.ofNat 28056679655364668,
    Int.ofNat 7010430457864440, Int.negSucc 14083618649986944, Int.ofNat 5857349544383691, Int.ofNat 2601478140073433, Int.negSucc 4510067461509503, Int.ofNat 2068917402776647, Int.ofNat 220385797288537, Int.negSucc 709364679234329,
    Int.ofNat 318067086591413, Int.negSucc 38129774063808, Int.negSucc 20628499537110, Int.ofNat 42376030720304, Int.negSucc 49567112265907, Int.ofNat 14307561912938, Int.ofNat 20279164894660, Int.negSucc 18389212580615,
    Int.negSucc 517592637806, Int.ofNat 7700556490039, Int.negSucc 3395827486870, Int.negSucc 1591745963097, Int.ofNat 2356460895241, Int.negSucc 401328134589, Int.negSucc 1064516505803, Int.ofNat 1026419318131,
    Int.ofNat 301297699939, Int.negSucc 746951969656, Int.ofNat 389730794765, Int.ofNat 375633459364, Int.negSucc 544033574787, Int.negSucc 18810208047, Int.ofNat 310907184587, Int.negSucc 322308207465,
    Int.negSucc 248911915998, Int.ofNat 271033305122, Int.ofNat 84100474582, Int.negSucc 213929876049, Int.ofNat 91428593775, Int.ofNat 363193702176, Int.ofNat 79739459199, Int.negSucc 280001000167,
    Int.negSucc 252656749328, Int.ofNat 331096786, Int.ofNat 139359151271, Int.ofNat 96346331526, Int.ofNat 7562189319, Int.negSucc 32063726889, Int.negSucc 25271810164, Int.negSucc 7520919055,
    Int.ofNat 1975260481, Int.ofNat 3539728931, Int.ofNat 2156951372, Int.ofNat 838615243, Int.ofNat 220882862, Int.ofNat 24664852, Int.negSucc 8485157, Int.negSucc 6831618,
    Int.negSucc 2602084, Int.negSucc 743912, Int.negSucc 171009, Int.negSucc 32557, Int.negSucc 5329, Int.negSucc 720, Int.negSucc 86, Int.negSucc 8,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 78368023911952787, Int.negSucc 151122047767638736, Int.ofNat 134266422843959899, Int.negSucc 106844981388982050, Int.ofNat 71867336344586879, Int.negSucc 35759126671507523, Int.ofNat 7058489400015317, Int.ofNat 7733460613645092,
    Int.negSucc 8522096078593739, Int.ofNat 1924012449986255, Int.ofNat 3749434858321827, Int.negSucc 4487111188350220, Int.ofNat 1923757004761906, Int.ofNat 387444055205465, Int.negSucc 898320797053443, Int.ofNat 407723675051414,
    Int.negSucc 27354370081862, Int.negSucc 31052958453022, Int.ofNat 29698354569875, Int.negSucc 56819648544579, Int.ofNat 40571095780181, Int.ofNat 11269544325088, Int.negSucc 31441681648020, Int.ofNat 10862987070503,
    Int.ofNat 8850330337382, Int.negSucc 9093038313449, Int.ofNat 1121064113174, Int.ofNat 2947026419787, Int.negSucc 2286407581622, Int.ofNat 155619589917, Int.ofNat 1127483012716, Int.negSucc 479945211013,
    Int.negSucc 157197924348, Int.ofNat 373706467350, Int.ofNat 94988874328, Int.negSucc 223978398191, Int.negSucc 135024422313, Int.ofNat 182574101195, Int.negSucc 2352401197, Int.negSucc 356798447001,
    Int.negSucc 52564546809, Int.ofNat 276132689310, Int.negSucc 24592558387, Int.negSucc 179560708048, Int.ofNat 185300674864, Int.ofNat 336531910321, Int.negSucc 14335083186, Int.negSucc 316657144142,
    Int.negSucc 207741356515, Int.ofNat 53341177380, Int.ofNat 146988488627, Int.ofNat 77230048684, Int.negSucc 8350876054, Int.negSucc 35037030275, Int.negSucc 21582022132, Int.negSucc 4406235731,
    Int.ofNat 3155578338, Int.ofNat 3457967355, Int.ofNat 1819441164, Int.ofNat 639021887, Int.ofNat 135774607, Int.ofNat 5978479, Int.negSucc 11076100, Int.negSucc 5865023,
    Int.negSucc 2005422, Int.negSucc 520208, Int.negSucc 109755, Int.negSucc 19596, Int.negSucc 2869, Int.negSucc 368, Int.negSucc 37, Int.negSucc 3,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21359192638045941, Int.ofNat 39881831628285860, Int.negSucc 31944562959868118, Int.ofNat 20667490959413965, Int.negSucc 8915822546504221, Int.ofNat 11119569921450, Int.ofNat 3680381633880597, Int.negSucc 2258356013667185,
    Int.negSucc 1496204844419698, Int.ofNat 3997429750397450, Int.negSucc 3538273088972388, Int.ofNat 1247519660748539, Int.ofNat 607283906584826, Int.negSucc 958703992590048, Int.ofNat 429847604006562, Int.negSucc 11219032455554,
    Int.negSucc 43435191131328, Int.ofNat 14104348515029, Int.negSucc 52153599951831, Int.ofNat 66931243577539, Int.negSucc 11223716810736, Int.negSucc 38000293426676, Int.ofNat 28110782801385, Int.ofNat 4006209079801,
    Int.negSucc 14817954477335, Int.ofNat 5563621422391, Int.ofNat 3070878057195, Int.negSucc 4270751266541, Int.ofNat 1520129298205, Int.ofNat 1363214686728, Int.negSucc 1737639244862, Int.ofNat 596840110620,
    Int.ofNat 805178120582, Int.negSucc 798580693377, Int.ofNat 147064140923, Int.ofNat 376739069771, Int.negSucc 426076354420, Int.negSucc 4453839006, Int.ofNat 143101706063, Int.negSucc 331853989883,
    Int.negSucc 41225176137, Int.ofNat 278859683052, Int.negSucc 62157523505, Int.negSucc 145018641251, Int.ofNat 252966224208, Int.ofNat 300437735647, Int.negSucc 119065118090, Int.negSucc 336403525483,
    Int.negSucc 143599650625, Int.ofNat 101051747788, Int.ofNat 145355126477, Int.ofNat 53503809679, Int.negSucc 22483603383, Int.negSucc 35343565686, Int.negSucc 17314812960, Int.negSucc 1236784222,
    Int.ofNat 3908577730, Int.ofNat 3197247454, Int.ofNat 1479298241, Int.ofNat 439599089, Int.ofNat 75498273, Int.negSucc 8709831, Int.negSucc 10948852, Int.negSucc 4815804,
    Int.negSucc 1438051, Int.negSucc 339649, Int.negSucc 66404, Int.negSucc 10555, Int.negSucc 1457, Int.negSucc 157, Int.negSucc 15, Int.negSucc 1,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 3661050845772915, Int.negSucc 6609273258681877, Int.ofNat 4759254607801891, Int.negSucc 2545111456200891, Int.ofNat 935608852927610, Int.negSucc 616570780576137, Int.ofNat 1516445432704402, Int.negSucc 2719074413711977,
    Int.ofNat 3055757485874060, Int.negSucc 2061834809613770, Int.ofNat 410740618402231, Int.ofNat 739129093941626, Int.negSucc 854457720598548, Int.ofNat 374604507122022, Int.negSucc 6111573760807, Int.negSucc 40419383165740,
    Int.ofNat 2965273889107, Int.negSucc 47864088129239, Int.ofNat 89571418862925, Int.negSucc 39468347402260, Int.negSucc 37459553913079, Int.ofNat 48967203818386, Int.negSucc 8963354291379, Int.negSucc 18622158096404,
    Int.ofNat 13379453322329, Int.ofNat 473531139708, Int.negSucc 5377530719000, Int.ofNat 3066434975964, Int.ofNat 473322817699, Int.negSucc 1875948023217, Int.ofNat 1116461230780, Int.ofNat 723318695378,
    Int.negSucc 1011992752655, Int.ofNat 205595939806, Int.ofNat 662220615180, Int.negSucc 572524602364, Int.negSucc 275590088469, Int.ofNat 460963279242, Int.negSucc 156921805320, Int.negSucc 439611331459,
    Int.ofNat 189736801804, Int.ofNat 269006757516, Int.negSucc 180859973503, Int.negSucc 67760501085, Int.ofNat 338229091460, Int.ofNat 209337513929, Int.negSucc 221637416464, Int.negSucc 322102152311,
    Int.negSucc 70772152049, Int.ofNat 141085106388, Int.ofNat 131988279765, Int.ofNat 27820974088, Int.negSucc 33709507050, Int.negSucc 33442177369, Int.negSucc 12059226141, Int.ofNat 1330775931,
    Int.ofNat 4314745857, Int.ofNat 2813812778, Int.ofNat 1104531107, Int.ofNat 286369147, Int.ofNat 24450744, Int.negSucc 14617545, Int.negSucc 10090811, Int.negSucc 3593668,
    Int.negSucc 964750, Int.negSucc 207699, Int.negSucc 35974, Int.negSucc 5349, Int.negSucc 618, Int.negSucc 63, Int.negSucc 5, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1368470507763912, Int.ofNat 2634169122814706, Int.negSucc 2392404084725005, Int.ofNat 2167750344710063, Int.negSucc 2085097046663552, Int.ofNat 2112779755308656, Int.negSucc 2030111054400183, Int.ofNat 1579335329072746,
    Int.negSucc 729799163065695, Int.negSucc 189416564531274, Int.ofNat 712185661482907, Int.negSucc 657863696562603, Int.ofNat 295161205055823, Int.negSucc 27573962956922, Int.negSucc 18834240215291, Int.ofNat 5480510969472,
    Int.negSucc 59506875776755, Int.ofNat 110341757077591, Int.negSucc 63009768509672, Int.negSucc 33920487734080, Int.ofNat 68525075517122, Int.negSucc 26406601103851, Int.negSucc 19864277167107, Int.ofNat 23875067617621,
    Int.negSucc 4912473720191, Int.negSucc 6739950959534, Int.ofNat 5969401642111, Int.negSucc 1510381026494, Int.negSucc 1423350659699, Int.ofNat 2199078624671, Int.negSucc 611341124572, Int.negSucc 625271363584,
    Int.ofNat 774436133242, Int.negSucc 47196482864, Int.negSucc 325272674423, Int.ofNat 40521019748, Int.ofNat 54283569080, Int.negSucc 12955080289, Int.negSucc 225838639661, Int.negSucc 164102131828,
    Int.ofNat 231385948590, Int.ofNat 125175906470, Int.negSucc 183493440210, Int.ofNat 51000839514, Int.ofNat 348834524246, Int.ofNat 100383922553, Int.negSucc 301985653985, Int.negSucc 283698388812,
    Int.ofNat 11067753734, Int.ofNat 166211782459, Int.ofNat 108532107687, Int.ofNat 1606911846, Int.negSucc 41073757579, Int.negSucc 28628648000, Int.negSucc 7048069200, Int.ofNat 3489567635,
    Int.ofNat 4308125745, Int.ofNat 2287304425, Int.ofNat 787766594, Int.ofNat 147937156, Int.negSucc 3062841, Int.negSucc 17580466, Int.negSucc 8032170, Int.negSucc 2511060,
    Int.negSucc 600165, Int.negSucc 113814, Int.negSucc 18256, Int.negSucc 2260, Int.negSucc 245, Int.negSucc 18, Int.negSucc 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 821355365803609, Int.negSucc 1602652254919049, Int.ofNat 1490540248324381, Int.negSucc 1319757387499679, Int.ofNat 1089543234373433, Int.negSucc 777771654484838, Int.ofNat 370345759437855, Int.ofNat 85419220914611,
    Int.negSucc 458015698404850, Int.ofNat 600619708625778, Int.negSucc 481477114376359, Int.ofNat 236838333007385, Int.negSucc 52556152185529, Int.negSucc 12427508073715, Int.ofNat 40400425915237, Int.negSucc 96849241614609,
    Int.ofNat 130026449502887, Int.negSucc 71393255196814, Int.negSucc 36838206785091, Int.ofNat 85707731322109, Int.negSucc 44119184858246, Int.negSucc 18034362503994, Int.ofNat 34067596961869, Int.negSucc 12218208971175,
    Int.negSucc 7552485595109, Int.ofNat 9357863357695, Int.negSucc 3159676752433, Int.negSucc 1371962611567, Int.ofNat 3153750230363, Int.negSucc 1875148242936, Int.negSucc 404813523164, Int.ofNat 1720177940199,
    Int.negSucc 898766186586, Int.negSucc 384623362235, Int.ofNat 837707633894, Int.negSucc 443025071532, Int.negSucc 352068111319, Int.ofNat 381297614844, Int.negSucc 215067409286, Int.negSucc 263006222966,
    Int.ofNat 313032577677, Int.ofNat 104964177316, Int.negSucc 211587392137, Int.ofNat 140132560814, Int.ofNat 357028194148, Int.negSucc 37558913576, Int.negSucc 362305502269, Int.negSucc 206766005892,
    Int.ofNat 88022776161, Int.ofNat 173797823725, Int.ofNat 75574305444, Int.negSucc 21818841353, Int.negSucc 43257571107, Int.negSucc 22473762895, Int.negSucc 1960744328, Int.ofNat 4786625691,
    Int.ofNat 3925998108, Int.ofNat 1767270089, Int.ofNat 478471972, Int.ofNat 62164380, Int.negSucc 21890100, Int.negSucc 15707094, Int.negSucc 5965436, Int.negSucc 1602110,
    Int.negSucc 334824, Int.negSucc 58057, Int.negSucc 7709, Int.negSucc 890, Int.negSucc 70, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 138493763768525, Int.ofNat 248899829523084, Int.negSucc 167538709600625, Int.ofNat 41719390647263, Int.ofNat 115518446105493, Int.negSucc 283014600295057, Int.ofNat 426907921002193, Int.negSucc 501426510933787,
    Int.ofNat 470071392319196, Int.negSucc 337872161735382, Int.ofNat 163703369336426, Int.negSucc 21290483010869, Int.negSucc 61024966928031, Int.ofNat 108861733744717, Int.negSucc 142142050923811, Int.ofNat 132052521363804,
    Int.negSucc 51477821411286, Int.negSucc 55921708395906, Int.ofNat 100995569742388, Int.negSucc 55611360087988, Int.negSucc 17359173368325, Int.ofNat 43991118153506, Int.negSucc 21303700390032, Int.negSucc 6509434265519,
    Int.ofNat 12690510072833, Int.negSucc 5321348225213, Int.negSucc 871282112430, Int.ofNat 2989908258969, Int.negSucc 2325534235840, Int.ofNat 314811301114, Int.ofNat 1680653551622, Int.negSucc 1209635914210,
    Int.negSucc 299478765789, Int.ofNat 1009618627252, Int.negSucc 492117117692, Int.negSucc 561345347169, Int.ofNat 542053631947, Int.ofNat 15928367858, Int.negSucc 553485818406, Int.ofNat 104151558764,
    Int.ofNat 398587328171, Int.negSucc 115802236433, Int.negSucc 165113683120, Int.ofNat 292432046700, Int.ofNat 271262496903, Int.negSucc 187841051799, Int.negSucc 364801301568, Int.negSucc 110415560471,
    Int.ofNat 152882731839, Int.ofNat 160497202258, Int.ofNat 37938190681, Int.negSucc 39959145236, Int.negSucc 41068240961, Int.negSucc 14520633741, Int.ofNat 1961575530, Int.ofNat 5370940156,
    Int.ofNat 3328945497, Int.ofNat 1196500745, Int.ofNat 265086336, Int.negSucc 3453845, Int.negSucc 25519330, Int.negSucc 12834205, Int.negSucc 3946170, Int.negSucc 917003,
    Int.negSucc 172390, Int.negSucc 24599, Int.negSucc 3021, Int.negSucc 251, Int.negSucc 19, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 189077196453775, Int.ofNat 384695181292847, Int.negSucc 401523142493567, Int.ofNat 421004858881875, Int.negSucc 431302847794140, Int.ofNat 418309185924713, Int.negSucc 369005437795181, Int.ofNat 277770295637437,
    Int.negSucc 154199344407500, Int.ofNat 23941469033102, Int.ofNat 81740196667881, Int.negSucc 145454004912080, Int.ofNat 167423772859409, Int.negSucc 152100116483245, Int.ofNat 94325828208510, Int.negSucc 959452592902,
    Int.negSucc 85923406493314, Int.ofNat 107386014169498, Int.negSucc 52125559649370, Int.negSucc 23699895769135, Int.ofNat 53186762516508, Int.negSucc 28894712689551, Int.negSucc 5908272466231, Int.ofNat 16963806207125,
    Int.negSucc 8882346454929, Int.ofNat 76936888182, Int.ofNat 3058625779268, Int.negSucc 2974354999278, Int.ofNat 1839644703276, Int.ofNat 685952595768, Int.negSucc 1675754839132, Int.ofNat 756160502878,
    Int.ofNat 444007108940, Int.negSucc 663641869016, Int.ofNat 51254766972, Int.ofNat 171904933218, Int.negSucc 129867063936, Int.negSucc 176823051478, Int.negSucc 129228162768, Int.ofNat 187180155927,
    Int.ofNat 192241720617, Int.negSucc 146559136185, Int.negSucc 21335049652, Int.ofNat 326468529612, Int.ofNat 147640743430, Int.negSucc 303777246080, Int.negSucc 328359653443, Int.ofNat 3126940264,
    Int.ofNat 193871138851, Int.ofNat 128277407490, Int.negSucc 523982673, Int.negSucc 50846324157, Int.negSucc 33693153807, Int.negSucc 7097958569, Int.ofNat 4978834716, Int.ofNat 5222017185,
    Int.ofNat 2497717044, Int.ofNat 754825917, Int.ofNat 87602423, Int.negSucc 29127136, Int.negSucc 24623982, Int.negSucc 8942167, Int.negSucc 2339683, Int.negSucc 478770,
    Int.negSucc 73585, Int.negSucc 9606, Int.negSucc 842, Int.negSucc 64, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 132379589749703, Int.negSucc 259112625139520, Int.ofNat 241152346019725, Int.negSucc 209157858601585, Int.ofNat 160909286007526, Int.negSucc 96444209080860, Int.ofNat 19137270313573, Int.ofNat 61632477893008,
    Int.negSucc 132048345818125, Int.ofNat 176595627734310, Int.negSucc 185397415288572, Int.ofNat 156842313750583, Int.negSucc 97407262089129, Int.ofNat 18137084493252, Int.ofNat 60460269557255, Int.negSucc 107389120825425,
    Int.ofNat 95204451230892, Int.negSucc 31508282204045, Int.negSucc 36340290680487, Int.ofNat 58068550660656, Int.negSucc 30477448092170, Int.negSucc 7624589805140, Int.ofNat 21127576005692, Int.negSucc 11802743592996,
    Int.ofNat 135424808808, Int.ofNat 4225504547636, Int.negSucc 3800142833417, Int.ofNat 2674702838635, Int.ofNat 14096800338, Int.negSucc 2305324372633, Int.ofNat 2086072073372, Int.ofNat 40595045566,
    Int.negSucc 1325666688298, Int.ofNat 933628360832, Int.negSucc 21278035847, Int.negSucc 753089207793, Int.ofNat 405064784339, Int.ofNat 41446515753, Int.negSucc 396375465139, Int.ofNat 266482723192,
    Int.ofNat 245185849033, Int.negSucc 221150395588, Int.ofNat 56105357208, Int.ofNat 371288238255, Int.negSucc 16624531073, Int.negSucc 398181757225, Int.negSucc 228341786108, Int.ofNat 111290626126,
    Int.ofNat 203379984584, Int.ofNat 80480898230, Int.negSucc 33359773590, Int.negSucc 52474179361, Int.negSucc 24159410486, Int.ofNat 40325249, Int.ofNat 6443622799, Int.ofNat 4435715722,
    Int.ofNat 1740245740, Int.ofNat 353473479, Int.negSucc 288884, Int.negSucc 40766676, Int.negSucc 18534816, Int.negSucc 5561638, Int.negSucc 1245457, Int.negSucc 206755,
    Int.negSucc 28696, Int.negSucc 2647, Int.negSucc 212, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 32977105650160, Int.negSucc 70648942731894, Int.ofNat 84230170899133, Int.negSucc 105171798862361, Int.ofNat 130426938121296, Int.negSucc 155327916346829, Int.ofNat 173339912554582, Int.negSucc 177398376122420,
    Int.ofNat 161225592608104, Int.negSucc 122840570205213, Int.ofNat 65532290032833, Int.ofNat 392409056174, Int.negSucc 61009862272275, Int.ofNat 98949513372324, Int.negSucc 100412485350729, Int.ofNat 61124625428684,
    Int.ofNat 390715749256, Int.negSucc 49487719787975, Int.ofNat 56324636006250, Int.negSucc 25278929775955, Int.negSucc 10892493346417, Int.ofNat 23316465053901, Int.negSucc 12912618148138, Int.negSucc 279177166124,
    Int.ofNat 4996528060513, Int.negSucc 3858076511834, Int.ofNat 2445479444110, Int.negSucc 409052116026, Int.negSucc 1929084702260, Int.ofNat 2574738776446, Int.negSucc 316367446365, Int.negSucc 1616095480878,
    Int.ofNat 1241147777383, Int.ofNat 55810696085, Int.negSucc 1044066587440, Int.ofNat 533312429752, Int.ofNat 308620511693, Int.negSucc 678545155220, Int.ofNat 25947207762, Int.ofNat 543368906785,
    Int.negSucc 81081179326, Int.negSucc 241643402769, Int.ofNat 281759614655, Int.ofNat 285065420066, Int.negSucc 221358811291, Int.negSucc 397920699573, Int.negSucc 94393691201, Int.ofNat 194617860238,
    Int.ofNat 178791487430, Int.ofNat 26624691339, Int.negSucc 55793270569, Int.negSucc 46719648135, Int.negSucc 12399329520, Int.ofNat 4907771387, Int.ofNat 6622308368, Int.ofNat 3418777417,
    Int.ofNat 967024598, Int.ofNat 122696348, Int.negSucc 53373931, Int.negSucc 34758579, Int.negSucc 12308075, Int.negSucc 3038216, Int.negSucc 546654, Int.negSucc 80692,
    Int.negSucc 7834, Int.negSucc 654, Int.negSucc 24, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 72641392565752, Int.ofNat 144441900064286, Int.negSucc 142066147494006, Int.ofNat 136240281097902, Int.negSucc 125649927839977, Int.ofNat 107504512807989, Int.negSucc 80889219263058, Int.ofNat 45038052309584,
    Int.negSucc 3211716218504, Int.negSucc 39725371765172, Int.ofNat 74739715680212, Int.negSucc 93610140129368, Int.ofNat 88752107552960, Int.negSucc 59751752891297, Int.ofNat 13734545325258, Int.ofNat 31417285071148,
    Int.negSucc 55263868983902, Int.ofNat 46282235734796, Int.negSucc 14327218137747, Int.negSucc 15549106034892, Int.ofNat 23793371359295, Int.negSucc 12900643190608, Int.negSucc 334571349570, Int.ofNat 5095341469874,
    Int.negSucc 3816354795745, Int.ofNat 2665099106782, Int.negSucc 1328860847352, Int.negSucc 791717922076, Int.ofNat 2676635002357, Int.negSucc 1486110472405, Int.negSucc 922341971209, Int.ofNat 1367305058769,
    Int.negSucc 362978970006, Int.negSucc 588010790388, Int.ofNat 404872392146, Int.ofNat 18036429496, Int.negSucc 366256401942, Int.negSucc 65758163747, Int.ofNat 306468837352, Int.ofNat 176180469267,
    Int.negSucc 176689888406, Int.negSucc 14755679610, Int.ofNat 323560111998, Int.ofNat 109753637047, Int.negSucc 354399536836, Int.negSucc 333241577923, Int.ofNat 55471263446, Int.ofNat 237197461948,
    Int.ofNat 125125522617, Int.negSucc 24606071280, Int.negSucc 65010912890, Int.negSucc 33423053300, Int.negSucc 2420143595, Int.ofNat 7837582787, Int.ofNat 5793870409, Int.ofNat 2163699710,
    Int.ofNat 459246947, Int.negSucc 36850612, Int.negSucc 57696434, Int.negSucc 25311571, Int.negSucc 6956238, Int.negSucc 1362313, Int.negSucc 213958, Int.negSucc 21847,
    Int.negSucc 1901, Int.negSucc 72, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 7652567891862, Int.negSucc 13209013060697, Int.ofNat 6539247446345, Int.ofNat 4137189225520, Int.negSucc 18748074564132, Int.ofNat 35809255553332, Int.negSucc 53746049076971, Int.ofNat 69175957202896,
    Int.negSucc 78687068683120, Int.ofNat 78066541681883, Int.negSucc 65139028561106, Int.ofNat 39836881712364, Int.negSucc 6977524884960, Int.negSucc 25306001405613, Int.ofNat 45865686329998, Int.negSucc 46954761822566,
    Int.ofNat 27977758862657, Int.negSucc 390476214783, Int.negSucc 19886637215386, Int.ofNat 22198433841856, Int.negSucc 10959992813391, Int.negSucc 1002398029625, Int.ofNat 5658399444898, Int.negSucc 4458598417105,
    Int.ofNat 3386528374478, Int.negSucc 2052557718301, Int.negSucc 430960095056, Int.ofNat 3215370619472, Int.negSucc 2948973349493, Int.negSucc 55109089016, Int.ofNat 2041195043029, Int.negSucc 1454659309319,
    Int.negSucc 90838399143, Int.ofNat 681659878531, Int.negSucc 747491436488, Int.ofNat 45025021710, Int.ofNat 317161711246, Int.negSucc 295414357867, Int.ofNat 151174549861, Int.ofNat 278712044118,
    Int.negSucc 185898593730, Int.ofNat 30636434506, Int.ofNat 348807452231, Int.negSucc 77505060514, Int.negSucc 451188207159, Int.negSucc 185012729348, Int.ofNat 189920361699, Int.ofNat 226340619550,
    Int.ofNat 52647171388, Int.negSucc 61952714051, Int.negSucc 59178905217, Int.negSucc 18448201154, Int.ofNat 5754308898, Int.ofNat 8366942752, Int.ofNat 4171281736, Int.ofNat 1203667569,
    Int.ofNat 68899995, Int.negSucc 80576230, Int.negSucc 48201149, Int.negSucc 14956943, Int.negSucc 3204823, Int.negSucc 535827, Int.negSucc 57522, Int.negSucc 5208,
    Int.negSucc 201, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30426767912765, Int.negSucc 61379210016495, Int.ofNat 62234495906292, Int.negSucc 63410779614418, Int.ofNat 63428773799757, Int.negSucc 61675413917923, Int.ofNat 56180977414193, Int.negSucc 46482055754808,
    Int.ofNat 31384605363971, Int.negSucc 12451094227587, Int.negSucc 8709606050873, Int.ofNat 27155406587537, Int.negSucc 38920859727013, Int.ofNat 39172524299300, Int.negSucc 27936496016185, Int.ofNat 8485785556727,
    Int.ofNat 10345091327374, Int.negSucc 20226983328729, Int.ofNat 17685901332934, Int.negSucc 7141254969293, Int.negSucc 2226859884370, Int.ofNat 5925127838739, Int.negSucc 4837104722443, Int.ofNat 3474936087100,
    Int.negSucc 1927784881291, Int.negSucc 768913481699, Int.ofNat 3687895376793, Int.negSucc 3483897052660, Int.ofNat 230858334609, Int.ofNat 2715348303215, Int.negSucc 2353691587996, Int.negSucc 116545629817,
    Int.ofNat 1293726925732, Int.negSucc 1199423486960, Int.ofNat 32331576987, Int.ofNat 782080843920, Int.negSucc 662421644294, Int.negSucc 161043657590, Int.ofNat 699025968305, Int.negSucc 47786272077,
    Int.negSucc 331934611893, Int.ofNat 307431584527, Int.ofNat 257361502778, Int.negSucc 339652713978, Int.negSucc 407151651201, Int.ofNat 10403159134, Int.ofNat 267537484452, Int.ofNat 165061169529,
    Int.negSucc 18876225322, Int.negSucc 78450165815, Int.negSucc 43752493882, Int.negSucc 2864553665, Int.ofNat 9774537056, Int.ofNat 7041291216, Int.ofNat 2616983944, Int.ofNat 380241199,
    Int.negSucc 80453488, Int.negSucc 84460192, Int.negSucc 30208164, Int.negSucc 7126893, Int.negSucc 1269297, Int.negSucc 143182, Int.negSucc 13482, Int.negSucc 532,
    Int.negSucc 15, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13964276056724, Int.ofNat 26901627360092, Int.negSucc 24690474435431, Int.ofNat 20269189600869, Int.negSucc 14432517791727, Int.ofNat 6309958315252, Int.ofNat 2927329275932, Int.negSucc 13353809625165,
    Int.ofNat 22877665074959, Int.negSucc 30412688520105, Int.ofNat 33358977359415, Int.negSucc 30726666007115, Int.ofNat 21875338127706, Int.negSucc 8769715948087, Int.negSucc 5018750678330, Int.ofNat 14903333637434,
    Int.negSucc 17353290326298, Int.ofNat 12588151692834, Int.negSucc 4134541761177, Int.negSucc 2652520929219, Int.ofNat 5365579428512, Int.negSucc 4858804480364, Int.ofNat 3651951251652, Int.negSucc 1821267762580,
    Int.negSucc 793756236488, Int.ofNat 3709672946616, Int.negSucc 3502609437516, Int.ofNat 433576863062, Int.ofNat 2566779959595, Int.negSucc 2616030794282, Int.negSucc 54751917712, Int.ofNat 1506485320782,
    Int.negSucc 1091903137544, Int.negSucc 158421331753, Int.ofNat 709652640320, Int.negSucc 535492574297, Int.negSucc 285321456667, Int.ofNat 653382844508, Int.ofNat 183606873356, Int.negSucc 383414993710,
    Int.ofNat 57594261022, Int.ofNat 382106195699, Int.negSucc 44790275373, Int.negSucc 457802015755, Int.negSucc 247782085573, Int.ofNat 188840636055, Int.ofNat 270946212324, Int.ofNat 72859043220,
    Int.negSucc 73393609667, Int.negSucc 73798063281, Int.negSucc 21120729976, Int.ofNat 7565195858, Int.ofNat 10373095108, Int.ofNat 4965007801, Int.ofNat 1089971356, Int.negSucc 3567615,
    Int.negSucc 134611061, Int.negSucc 57299070, Int.negSucc 15001328, Int.negSucc 2847959, Int.negSucc 337394, Int.negSucc 33005, Int.negSucc 1334, Int.negSucc 38,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9354502599206, Int.ofNat 19081288807399, Int.negSucc 20452527136513, Int.ofNat 22333052951294, Int.negSucc 24699399971588, Int.ofNat 26777634834807, Int.negSucc 28205924018134, Int.ofNat 27982873554454,
    Int.negSucc 25660960082869, Int.ofNat 20554175721517, Int.negSucc 12999749230018, Int.ofNat 3616377263061, Int.ofNat 5663650316656, Int.negSucc 12941889520002, Int.ofNat 15997270205524, Int.negSucc 14323941519919,
    Int.ofNat 8700117656632, Int.negSucc 1847631742717, Int.negSucc 3479565241774, Int.ofNat 6056910481062, Int.negSucc 5851255550680, Int.ofNat 4595161104287, Int.negSucc 1775707013703, Int.negSucc 1345456567083,
    Int.ofNat 4230958458722, Int.negSucc 4065652555966, Int.ofNat 851306259291, Int.ofNat 2294364285586, Int.negSucc 2911949196168, Int.ofNat 696595566073, Int.ofNat 1187004729877, Int.negSucc 1157207634306,
    Int.ofNat 77868283198, Int.ofNat 197279469761, Int.negSucc 325542488278, Int.ofNat 118644784801, Int.ofNat 202968420050, Int.ofNat 115451237682, Int.ofNat 1452476925, Int.negSucc 107336015218,
    Int.ofNat 154430050168, Int.ofNat 233491683562, Int.negSucc 258744218983, Int.negSucc 457706795271, Int.negSucc 22814760206, Int.ofNat 307620978150, Int.ofNat 199126617370, Int.negSucc 25523301551,
    Int.negSucc 97085734346, Int.negSucc 49985687886, Int.negSucc 1593415356, Int.ofNat 12984441866, Int.ofNat 8377581608, Int.ofNat 2472931524, Int.ofNat 253539941, Int.negSucc 190745863,
    Int.negSucc 102006407, Int.negSucc 29924182, Int.negSucc 6060069, Int.negSucc 753522, Int.negSucc 76511, Int.negSucc 3165, Int.negSucc 93, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10719389620884, Int.negSucc 21425543780233, Int.ofNat 20615774631611, Int.negSucc 19629150727996, Int.ofNat 17562533629103, Int.negSucc 14980389759842, Int.ofNat 11006311648205, Int.negSucc 6387683911127,
    Int.ofNat 613791559832, Int.ofNat 5087231640927, Int.negSucc 10561658862639, Int.ofNat 14220018455010, Int.negSucc 15601481786807, Int.ofNat 13882323774093, Int.negSucc 9443318068585, Int.ofNat 3534143209536,
    Int.ofNat 2507753666110, Int.negSucc 6412517953611, Int.ofNat 8159278519891, Int.negSucc 6845649479948, Int.ofNat 4185671528408, Int.negSucc 134806573825, Int.negSucc 3518486314078, Int.ofNat 5479296457881,
    Int.negSucc 4364664991452, Int.ofNat 512348356493, Int.ofNat 3033136198239, Int.negSucc 3627514765002, Int.ofNat 1388954791087, Int.ofNat 1100391356534, Int.negSucc 1890234460053, Int.ofNat 708934389695,
    Int.ofNat 8423398755, Int.negSucc 532597232560, Int.ofNat 725510463159, Int.negSucc 159943572079, Int.negSucc 327587461266, Int.ofNat 541232863914, Int.ofNat 34917495348, Int.negSucc 294812513584,
    Int.ofNat 288259731489, Int.ofNat 111448707732, Int.negSucc 489428903462, Int.negSucc 304137943979, Int.ofNat 222318385955, Int.ofNat 317902061917, Int.ofNat 73540130437, Int.negSucc 96182898419,
    Int.negSucc 85837735642, Int.negSucc 21025665211, Int.ofNat 12665093729, Int.ofNat 12628622720, Int.ofNat 4859916115, Int.ofNat 862588993, Int.negSucc 228017091, Int.negSucc 170214338,
    Int.negSucc 56634559, Int.negSucc 12243135, Int.negSucc 1596728, Int.negSucc 168146, Int.negSucc 7115, Int.negSucc 215, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 690140681112, Int.negSucc 1790244137478, Int.ofNat 2561856924511, Int.negSucc 4089500981392, Int.ofNat 5898847869530, Int.negSucc 8192029621351, Int.ofNat 10469206330184, Int.negSucc 12585255051856,
    Int.ofNat 14056214351413, Int.negSucc 14378697781465, Int.ofNat 13367692760893, Int.negSucc 10503623252458, Int.ofNat 6448130055647, Int.negSucc 1189247323799, Int.negSucc 3580347287791, Int.ofNat 7502256510310,
    Int.negSucc 8915246306028, Int.ofNat 8166124103790, Int.negSucc 5053536436482, Int.ofNat 939588990499, Int.ofNat 3159100373495, Int.negSucc 5721994681809, Int.ofNat 5774409118567, Int.negSucc 2922798151058,
    Int.negSucc 1146740730115, Int.ofNat 4198283126792, Int.negSucc 3941962170426, Int.ofNat 965607667377, Int.ofNat 1678993501526, Int.negSucc 2624091626326, Int.ofNat 1037449430611, Int.ofNat 486263628773,
    Int.negSucc 1047075513714, Int.ofNat 883784001153, Int.negSucc 83681065676, Int.negSucc 736862965755, Int.ofNat 807764547391, Int.ofNat 370120926941, Int.negSucc 640326158826, Int.ofNat 94429241896,
    Int.ofNat 439841969364, Int.negSucc 307936228751, Int.negSucc 528943051593, Int.ofNat 11299768332, Int.ofNat 369304820082, Int.ofNat 210913027998, Int.negSucc 52819803396, Int.negSucc 118683046315,
    Int.negSucc 52484572572, Int.ofNat 6208900685, Int.ofNat 16884715409, Int.ofNat 8566030106, Int.ofNat 2073178929, Int.negSucc 193992050, Int.negSucc 265636587, Int.negSucc 101810261,
    Int.negSucc 23509184, Int.negSucc 3213418, Int.negSucc 350671, Int.negSucc 15178, Int.negSucc 469, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6293540008199, Int.ofNat 12672131558939, Int.negSucc 12636155882921, Int.ofNat 12684143632313, Int.negSucc 12425542476670, Int.ofNat 12007826763387, Int.negSucc 10967769533421, Int.ofNat 9467901588154,
    Int.negSucc 7100953122296, Int.ofNat 4198681908093, Int.negSucc 645352868505, Int.negSucc 2901990130369, Int.ofNat 6140165263787, Int.negSucc 8222926107585, Int.ofNat 8801745123318, Int.negSucc 7449923734714,
    Int.ofNat 4582878653734, Int.negSucc 635540439033, Int.negSucc 2960672763725, Int.ofNat 5592288617419, Int.negSucc 5757421980963, Int.ofNat 4013158764890, Int.negSucc 361480729137, Int.negSucc 2964288903777,
    Int.ofNat 4326569180636, Int.negSucc 3116227769771, Int.negSucc 202694143688, Int.ofNat 2302566748223, Int.negSucc 2489041961236, Int.ofNat 704374000373, Int.ofNat 1017364824157, Int.negSucc 1298149329575,
    Int.ofNat 458500238496, Int.ofNat 243418968777, Int.negSucc 650402729272, Int.ofNat 647270590835, Int.ofNat 515985315634, Int.negSucc 623033780965, Int.negSucc 134987441104, Int.ofNat 509711568315,
    Int.negSucc 24699966304, Int.negSucc 568126886596, Int.negSucc 258367206178, Int.ofNat 300451142755, Int.ofNat 348005122694, Int.ofNat 43926643106, Int.negSucc 132517278329, Int.negSucc 94366674069,
    Int.negSucc 10105486860, Int.ofNat 19527808104, Int.ofNat 13774556099, Int.ofNat 4202213108, Int.ofNat 1173114, Int.negSucc 386311243, Int.negSucc 174030123, Int.negSucc 42947205,
    Int.negSucc 6147357, Int.negSucc 694656, Int.negSucc 30748, Int.negSucc 971, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2211804497431, Int.negSucc 4325155594888, Int.ofNat 3810378761540, Int.negSucc 3081207990260, Int.ofNat 1927767761417, Int.negSucc 548046516773, Int.negSucc 1181377902580, Int.ofNat 3031664211612,
    Int.negSucc 4924316780325, Int.ofNat 6603741210588, Int.negSucc 7710487871255, Int.ofNat 8127776819665, Int.negSucc 7305724435884, Int.ofNat 5663049483201, Int.negSucc 2730754700120, Int.negSucc 191145416620,
    Int.ofNat 3374264630321, Int.negSucc 5006277975139, Int.ofNat 5550843601460, Int.negSucc 3958633057132, Int.ofNat 1328325470215, Int.ofNat 1582555392265, Int.negSucc 3651840778539, Int.ofNat 3413715534074,
    Int.negSucc 1726301113286, Int.negSucc 920075282253, Int.ofNat 2273395755895, Int.negSucc 1760400643230, Int.ofNat 197863275027, Int.ofNat 900731811268, Int.negSucc 1036425723121, Int.ofNat 51686038476,
    Int.ofNat 344072261405, Int.negSucc 116503335208, Int.ofNat 325799338824, Int.ofNat 202165915845, Int.negSucc 268693966462, Int.negSucc 106874461503, Int.ofNat 250519268322, Int.ofNat 153074885848,
    Int.negSucc 364178964852, Int.negSucc 466645147176, Int.ofNat 93912556558, Int.ofNat 428768416528, Int.ofNat 189911532924, Int.negSucc 108793417392, Int.negSucc 140583762309, Int.negSucc 39559866440,
    Int.ofNat 18193667466, Int.ofNat 20402802784, Int.ofNat 7593376618, Int.ofNat 488559445, Int.negSucc 520479518, Int.negSucc 283169829, Int.negSucc 74709197, Int.negSucc 11187703,
    Int.negSucc 1308162, Int.negSucc 59208, Int.negSucc 1910, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 2948671550237, Int.negSucc 5839524579106, Int.ofNat 6192659018013, Int.negSucc 6369403766376, Int.ofNat 6907532119625, Int.negSucc 7079605519934, Int.ofNat 7498300237112, Int.negSucc 7239927413205,
    Int.ofNat 7066964665124, Int.negSucc 5888764589491, Int.ofNat 4717792801148, Int.negSucc 2466803314461, Int.ofNat 462484913142, Int.ofNat 2123611506247, Int.negSucc 3827645177285, Int.ofNat 5111044255961,
    Int.negSucc 4985827676231, Int.ofNat 3765540226374, Int.negSucc 1668848356481, Int.negSucc 889821308619, Int.ofNat 2649516155184, Int.negSucc 3428678150005, Int.ofNat 2530730174628, Int.negSucc 710771429277,
    Int.negSucc 1055850987705, Int.ofNat 1867797175612, Int.negSucc 1408258628832, Int.ofNat 112977795991, Int.ofNat 378111438702, Int.negSucc 676016718749, Int.ofNat 249818601294, Int.ofNat 38649632356,
    Int.ofNat 296209360073, Int.ofNat 251496620657, Int.negSucc 415497455145, Int.ofNat 131140781609, Int.ofNat 294440527893, Int.negSucc 207210998798, Int.ofNat 57535401336, Int.ofNat 28706778405,
    Int.negSucc 497887938317, Int.negSucc 217159950397, Int.ofNat 400729492568, Int.ofNat 363372373189, Int.negSucc 32628616858, Int.negSucc 181055779882, Int.negSucc 83775766537, Int.ofNat 10144607872,
    Int.ofNat 28002635563, Int.ofNat 12544353734, Int.ofNat 1431934056, Int.negSucc 643286875, Int.negSucc 439063495, Int.negSucc 123855044, Int.negSucc 19383714, Int.negSucc 2343702,
    Int.negSucc 108456, Int.negSucc 3573, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2674672794038, Int.ofNat 5535018822296, Int.negSucc 5102228659936, Int.ofNat 5009833524920, Int.negSucc 4265760250582, Int.ofNat 3783581357972, Int.negSucc 2630664444170, Int.ofNat 1664887468976,
    Int.negSucc 123399173768, Int.negSucc 1209679429501, Int.ofNat 2790945493922, Int.negSucc 3969433381974, Int.ofNat 4833778330551, Int.negSucc 5016195893031, Int.ofNat 4395738010904, Int.negSucc 3090076244096,
    Int.ofNat 1139495352039, Int.ofNat 872505282155, Int.negSucc 2529735423260, Int.ofNat 3356660287203, Int.negSucc 2955943780122, Int.ofNat 1723205410922, Int.ofNat 29844955796, Int.negSucc 1474192740401,
    Int.ofNat 1784412366368, Int.negSucc 1569642070906, Int.ofNat 282083304241, Int.ofNat 306382301691, Int.negSucc 747963173179, Int.ofNat 858283441463, Int.negSucc 331792286832, Int.ofNat 100236578981,
    Int.ofNat 568184058684, Int.negSucc 852899550107, Int.ofNat 255256854198, Int.ofNat 878100133119, Int.negSucc 614838625220, Int.negSucc 313007301315, Int.ofNat 468095559257, Int.negSucc 308738714083,
    Int.negSucc 558621068869, Int.ofNat 240854279101, Int.ofNat 530529514702, Int.ofNat 100246062370, Int.negSucc 204295274545, Int.negSucc 141649100990, Int.negSucc 7007462697, Int.ofNat 35758855077,
    Int.ofNat 19212038588, Int.ofNat 3001729088, Int.negSucc 716390145, Int.negSucc 649442595, Int.negSucc 195831903, Int.negSucc 31993153, Int.negSucc 3997495, Int.negSucc 189122,
    Int.negSucc 6365, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 875855251681, Int.ofNat 1857070004187, Int.negSucc 2036011018581, Int.ofNat 2406552074447, Int.negSucc 2826146877505, Int.ofNat 3370180417340, Int.negSucc 3886675040839, Int.ofNat 4394794538292,
    Int.negSucc 4715106318074, Int.ofNat 4842810597070, Int.negSucc 4558724049844, Int.ofNat 3952386152379, Int.negSucc 2784273347788, Int.ofNat 1426902753922, Int.ofNat 338610919185, Int.negSucc 1764418774477,
    Int.ofNat 3062513288010, Int.negSucc 3403095233740, Int.ofNat 3086456367506, Int.negSucc 1922050667252, Int.ofNat 221684011696, Int.ofNat 1089455242005, Int.negSucc 2262611414364, Int.ofNat 1936757537679,
    Int.negSucc 1371133237594, Int.ofNat 37210964774, Int.ofNat 944031818978, Int.negSucc 1199883228141, Int.ofNat 1120573915311, Int.negSucc 282784480801, Int.negSucc 575446049664, Int.ofNat 1023560681198,
    Int.negSucc 734414054445, Int.negSucc 3090080331, Int.ofNat 1276308506516, Int.negSucc 761226830694, Int.negSucc 775708090110, Int.ofNat 795562472066, Int.ofNat 36237611958, Int.negSucc 846056259755,
    Int.negSucc 26838504915, Int.ofNat 657981115982, Int.ofNat 278774978764, Int.negSucc 201550487228, Int.negSucc 208915179832, Int.negSucc 34372897111, Int.ofNat 42627988779, Int.ofNat 27519365266,
    Int.ofNat 5331136068, Int.negSucc 692497543, Int.negSucc 917433104, Int.negSucc 295519028, Int.negSucc 50332882, Int.negSucc 6495057, Int.negSucc 314145, Int.negSucc 10801,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2197968800094, Int.negSucc 4204352093185, Int.ofNat 4339412848206, Int.negSucc 4062044303567, Int.ofNat 4089649411278, Int.negSucc 3625288561599, Int.ofNat 3431525798022, Int.negSucc 2650206775430,
    Int.ofNat 2120474472675, Int.negSucc 970986976711, Int.ofNat 119764140582, Int.ofNat 1200143091552, Int.negSucc 2076823350171, Int.ofNat 3010025098939, Int.negSucc 3346262708999, Int.ofNat 3194507974691,
    Int.negSucc 2568287314336, Int.ofNat 1183647975963, Int.ofNat 11044296563, Int.negSucc 1606147189581, Int.ofNat 2128495902516, Int.negSucc 2385647045979, Int.ofNat 1520406522347, Int.negSucc 323987214956,
    Int.negSucc 797743243237, Int.ofNat 1579194019611, Int.negSucc 1426573175451, Int.ofNat 627298366350, Int.ofNat 286691944125, Int.negSucc 1122646396866, Int.ofNat 1208958399812, Int.negSucc 135146634724,
    Int.negSucc 477227926308, Int.ofNat 1230827123310, Int.negSucc 587807825094, Int.negSucc 1077064718102, Int.ofNat 910092984302, Int.ofNat 388867700136, Int.negSucc 1019029304584, Int.negSucc 333016603888,
    Int.ofNat 726036596046, Int.ofNat 476671520116, Int.negSucc 170922377392, Int.negSucc 278634537836, Int.negSucc 70950292787, Int.ofNat 47606258028, Int.ofNat 37094951059, Int.ofNat 8461421008,
    Int.negSucc 525695874, Int.negSucc 1239167399, Int.negSucc 425887903, Int.negSucc 75516883, Int.negSucc 10058263, Int.negSucc 497351, Int.negSucc 17473, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 18455320687, Int.ofNat 179632846087, Int.ofNat 150341845694, Int.negSucc 210225788360, Int.ofNat 699178967208, Int.negSucc 958925556526, Int.ofNat 1537003099222, Int.negSucc 1938122626055,
    Int.ofNat 2445575372178, Int.negSucc 2825321533912, Int.ofNat 2990124881764, Int.negSucc 3082670002903, Int.ofNat 2610895009335, Int.negSucc 2187367169407, Int.ofNat 1032595431221, Int.negSucc 189276834658,
    Int.negSucc 1133909239979, Int.ofNat 1794353814556, Int.negSucc 2318665311512, Int.ofNat 2077113129140, Int.negSucc 1296870662183, Int.ofNat 251975949092, Int.ofNat 891405640636, Int.negSucc 1562778932444,
    Int.ofNat 1453917686117, Int.negSucc 961122353455, Int.negSucc 235479081465, Int.ofNat 979327873264, Int.negSucc 1083143802478, Int.ofNat 913074100993, Int.ofNat 505782656460, Int.negSucc 868431972776,
    Int.ofNat 788984810509, Int.negSucc 196726809643, Int.negSucc 1060115609860, Int.ofNat 799877490515, Int.ofNat 592349579468, Int.negSucc 1059128589700, Int.negSucc 586144184594, Int.ofNat 735679593277,
    Int.ofNat 658053976755, Int.negSucc 119428273381, Int.negSucc 342524581336, Int.negSucc 113246170461, Int.ofNat 50047318523, Int.ofNat 47272929261, Int.ofNat 12291456016, Int.negSucc 186167240,
    Int.negSucc 1602226455, Int.negSucc 586492803, Int.negSucc 108101156, Int.negSucc 14853086, Int.negSucc 750863, Int.negSucc 26958, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1310489436837, Int.ofNat 2479585519129, Int.negSucc 2640092329862, Int.ofNat 2493072439391, Int.negSucc 2648725482246, Int.ofNat 2428475419039, Int.negSucc 2505070815832, Int.ofNat 2117200251422,
    Int.negSucc 2006818021864, Int.ofNat 1377609661327, Int.negSucc 999431894197, Int.ofNat 170155613611, Int.ofNat 416524383581, Int.negSucc 1187860561607, Int.ofNat 1688449933337, Int.negSucc 1961267926189,
    Int.ofNat 1942203592670, Int.negSucc 1433724594456, Int.ofNat 727780365085, Int.ofNat 173623573369, Int.negSucc 1054602962567, Int.ofNat 1322841022102, Int.negSucc 1499496730930, Int.ofNat 653629848774,
    Int.ofNat 933141296, Int.negSucc 777988585994, Int.ofNat 1269561039523, Int.negSucc 556082387345, Int.ofNat 277927107509, Int.ofNat 790023934238, Int.negSucc 950294733536, Int.ofNat 245495845433,
    Int.ofNat 227379421521, Int.negSucc 762700756844, Int.ofNat 525264423573, Int.ofNat 563826375679, Int.negSucc 984118094940, Int.negSucc 707641970326, Int.ofNat 705032398109, Int.ofNat 786980173627,
    Int.negSucc 61595756880, Int.negSucc 392699864820, Int.negSucc 155614916394, Int.ofNat 49903265660, Int.ofNat 57164339520, Int.ofNat 16550906722, Int.ofNat 324722315, Int.negSucc 1985562383,
    Int.negSucc 772167760, Int.negSucc 147700564, Int.negSucc 20924109, Int.negSucc 1081482, Int.negSucc 39688, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 329475913609, Int.negSucc 676779053910, Int.ofNat 563572405887, Int.negSucc 471596043862, Int.ofNat 272759195936, Int.negSucc 56145148315, Int.negSucc 209792587402, Int.ofNat 542132593408,
    Int.negSucc 821682658111, Int.ofNat 1197182459921, Int.negSucc 1379724106245, Int.ofNat 1632162295092, Int.negSucc 1571537348246, Int.ofNat 1479186618580, Int.negSucc 1106139935253, Int.ofNat 554164103725,
    Int.negSucc 52292688961, Int.negSucc 742070388661, Int.ofNat 907698974844, Int.negSucc 1385170987722, Int.ofNat 875751290409, Int.negSucc 614430814185, Int.negSucc 131711353371, Int.ofNat 794571688019,
    Int.negSucc 734072042441, Int.ofNat 959219182838, Int.ofNat 4855683707, Int.negSucc 331748952742, Int.ofNat 669662398092, Int.negSucc 691320502416, Int.negSucc 103123542075, Int.ofNat 514270491707,
    Int.negSucc 378178480349, Int.ofNat 178653051270, Int.ofNat 335317480925, Int.negSucc 827306576893, Int.negSucc 662911840060, Int.ofNat 657392891401, Int.ofNat 837529056777, Int.negSucc 14700113530,
    Int.negSucc 423229090169, Int.negSucc 191349024902, Int.ofNat 47770161487, Int.ofNat 65788775339, Int.ofNat 20814023731, Int.ofNat 964710756, Int.negSucc 2361232709, Int.negSucc 972390433,
    Int.negSucc 192684686, Int.negSucc 28130164, Int.negSucc 1486644, Int.negSucc 55778, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 582010859933, Int.negSucc 1071884435625, Int.ofNat 1190510370594, Int.negSucc 1129726863077, Int.ofNat 1246967337443, Int.negSucc 1203895301030, Int.ofNat 1262879186304, Int.negSucc 1209713850157,
    Int.ofNat 1125650452247, Int.negSucc 1033529430415, Int.ofNat 720003879200, Int.negSucc 590703087841, Int.ofNat 27737266842, Int.ofNat 64033257940, Int.negSucc 738424929066, Int.ofNat 644302758183,
    Int.negSucc 1112012037141, Int.ofNat 733313649666, Int.negSucc 677272216918, Int.ofNat 193183506628, Int.ofNat 344309830955, Int.negSucc 444429298836, Int.ofNat 926324596995, Int.negSucc 376616053147,
    Int.ofNat 309047396781, Int.ofNat 281221303951, Int.negSucc 599971192428, Int.ofNat 393092227864, Int.negSucc 245002766642, Int.negSucc 169534494910, Int.ofNat 572446050793, Int.negSucc 115621877455,
    Int.negSucc 148712220715, Int.ofNat 30107338715, Int.negSucc 619505394493, Int.negSucc 473809962195, Int.ofNat 608099402569, Int.ofNat 800880135772, Int.ofNat 7537314369, Int.negSucc 431055024964,
    Int.negSucc 214257413146, Int.ofNat 44691156751, Int.ofNat 72235267133, Int.ofNat 24560502195, Int.ofNat 1651647027, Int.negSucc 2697790783, Int.negSucc 1171715789, Int.negSucc 240076847,
    Int.negSucc 36101697, Int.negSucc 1951059, Int.negSucc 74860, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 330493979751, Int.ofNat 405198340563, Int.negSucc 627993157728, Int.ofNat 317266560545, Int.negSucc 521697219473, Int.ofNat 132637165932, Int.negSucc 327153509747, Int.negSucc 149393587653,
    Int.negSucc 43623400894, Int.negSucc 488722504206, Int.ofNat 281570880783, Int.negSucc 769502135123, Int.ofNat 528029251854, Int.negSucc 805536705246, Int.ofNat 533945424297, Int.negSucc 448148994659,
    Int.ofNat 226907905915, Int.ofNat 203202212496, Int.negSucc 209466659085, Int.ofNat 683754215378, Int.negSucc 372517792998, Int.ofNat 486385831594, Int.negSucc 64549844519, Int.negSucc 217722997193,
    Int.ofNat 308040851750, Int.negSucc 460807415144, Int.ofNat 209350067200, Int.ofNat 155987004777, Int.negSucc 86308308074, Int.ofNat 409785268498, Int.negSucc 67085277049, Int.negSucc 383429965290,
    Int.negSucc 207982983403, Int.negSucc 384833116530, Int.negSucc 207477356256, Int.ofNat 558035675439, Int.ofNat 687134113697, Int.ofNat 55370572, Int.negSucc 416156059796, Int.negSucc 220250569750,
    Int.ofNat 41778504792, Int.ofNat 75813112610, Int.ofNat 27274083357, Int.ofNat 2277541103, Int.negSucc 2964695338, Int.negSucc 1351458425, Int.negSucc 285755182, Int.negSucc 44241064,
    Int.negSucc 2445302, Int.negSucc 95974, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 252231232556, Int.ofNat 205493770226, Int.negSucc 519531677747, Int.ofNat 249243268764, Int.negSucc 555627702491, Int.ofNat 323510855810, Int.negSucc 583820851980, Int.ofNat 397532697880,
    Int.negSucc 554593508531, Int.ofNat 421086175157, Int.negSucc 409747492809, Int.ofNat 338112428219, Int.negSucc 121615686202, Int.ofNat 127864245278, Int.ofNat 243142364473, Int.negSucc 139040700802,
    Int.ofNat 489275703593, Int.negSucc 292620363050, Int.ofNat 394209343828, Int.negSucc 184424784434, Int.negSucc 23490602776, Int.ofNat 109194388580, Int.negSucc 335907759318, Int.ofNat 280012759845,
    Int.negSucc 106758896002, Int.ofNat 157686759672, Int.ofNat 331675436596, Int.negSucc 44021255818, Int.ofNat 119036273350, Int.negSucc 172323047390, Int.negSucc 479363718303, Int.negSucc 288270461679,
    Int.negSucc 147652060984, Int.ofNat 52096237104, Int.ofNat 497076590811, Int.ofNat 521649287086, Int.negSucc 31917906098, Int.negSucc 381140626233, Int.negSucc 208411244351, Int.ofNat 39806136450,
    Int.ofNat 76159138941, Int.ofNat 28554399037, Int.ofNat 2733171336, Int.negSucc 3136809859, Int.negSucc 1492454671, Int.negSucc 324982504, Int.negSucc 51779373, Int.negSucc 2927480,
    Int.negSucc 117568, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 146540088409, Int.negSucc 218289526706, Int.ofNat 286118649562, Int.negSucc 185200720402, Int.ofNat 260570886970, Int.negSucc 114150510753, Int.ofNat 204499524720, Int.negSucc 1608325674,
    Int.ofNat 106047847394, Int.ofNat 141785184195, Int.negSucc 32208044924, Int.ofNat 275628926017, Int.negSucc 175598788295, Int.ofNat 326829911547, Int.negSucc 252756656562, Int.ofNat 226070266065,
    Int.negSucc 189857880777, Int.negSucc 6828195086, Int.ofNat 12704136515, Int.negSucc 196658124087, Int.ofNat 227014555685, Int.negSucc 120131693161, Int.ofNat 275597387721, Int.ofNat 175878164325,
    Int.ofNat 114764465061, Int.ofNat 245339184005, Int.negSucc 122940956966, Int.negSucc 164733640875, Int.negSucc 289295310957, Int.negSucc 428222780382, Int.negSucc 208781691884, Int.ofNat 61376007953,
    Int.ofNat 235978058446, Int.ofNat 414339283083, Int.ofNat 337502746263, Int.negSucc 75364189327, Int.negSucc 330582140113, Int.negSucc 181195136960, Int.ofNat 38945982085, Int.ofNat 73283246201,
    Int.ofNat 28209718724, Int.ofNat 2936136777, Int.negSucc 3198060429, Int.negSucc 1578371527, Int.negSucc 353189837, Int.negSucc 57888290, Int.negSucc 3348378, Int.negSucc 137641,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 73256347272, Int.negSucc 73132539912, Int.ofNat 152755821253, Int.negSucc 95754377350, Int.ofNat 168569815259, Int.negSucc 137460378766, Int.ofNat 184557387084, Int.negSucc 188013762252,
    Int.ofNat 184242745112, Int.negSucc 226217373338, Int.ofNat 147664534979, Int.negSucc 219794060252, Int.ofNat 64655275624, Int.negSucc 137384395244, Int.negSucc 42217168876, Int.ofNat 23405433378,
    Int.negSucc 103822279680, Int.ofNat 206087241769, Int.negSucc 41009440793, Int.ofNat 301637563458, Int.ofNat 128747221060, Int.ofNat 220110747423, Int.ofNat 213088586737, Int.negSucc 15756277402,
    Int.ofNat 7091817324, Int.negSucc 255818233203, Int.negSucc 324550927295, Int.negSucc 303256304662, Int.negSucc 265909033111, Int.negSucc 40312034579, Int.ofNat 209494407425, Int.ofNat 311863421754,
    Int.ofNat 308139671604, Int.ofNat 166702857125, Int.negSucc 114819020957, Int.negSucc 270305990735, Int.negSucc 143710743426, Int.ofNat 38757873851, Int.ofNat 67550950169, Int.ofNat 26301961707,
    Int.ofNat 2853044966, Int.negSucc 3143581416, Int.negSucc 1598785187, Int.negSucc 366841528, Int.negSucc 61826687, Int.negSucc 3659425, Int.negSucc 154027, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 104162943886, Int.ofNat 49611741052, Int.negSucc 205528743846, Int.ofNat 42582749040, Int.negSucc 194127997448, Int.ofNat 27726185432, Int.negSucc 165565261862, Int.ofNat 5314846299,
    Int.negSucc 108016529143, Int.negSucc 19570470745, Int.negSucc 12598153667, Int.negSucc 32958030035, Int.ofNat 115235722133, Int.negSucc 12987613857, Int.ofNat 242860519259, Int.ofNat 54839127341,
    Int.ofNat 308812768870, Int.ofNat 145570530683, Int.ofNat 249099980322, Int.ofNat 172859544207, Int.ofNat 52296919970, Int.ofNat 40519386245, Int.negSucc 193478273579, Int.negSucc 209135741177,
    Int.negSucc 320537258616, Int.negSucc 314683945772, Int.negSucc 193647707085, Int.negSucc 62546190902, Int.ofNat 123024751358, Int.ofNat 274897578035, Int.ofNat 288002529067, Int.ofNat 189485395080,
    Int.ofNat 32824745755, Int.negSucc 138075527003, Int.negSucc 206667279460, Int.negSucc 102343658081, Int.ofNat 38425730238, Int.ofNat 59613593450, Int.ofNat 23129934283, Int.ofNat 2508071540,
    Int.negSucc 2980071898, Int.negSucc 1551235744, Int.negSucc 364158319, Int.negSucc 63087107, Int.negSucc 3821793, Int.negSucc 164773, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4567624440, Int.ofNat 47048990661, Int.ofNat 11192308195, Int.ofNat 68869265253, Int.ofNat 18219344223, Int.ofNat 112023148653, Int.ofNat 32663445768, Int.ofNat 173131352854,
    Int.ofNat 57758255068, Int.ofNat 241531845032, Int.ofNat 94788541878, Int.ofNat 294805215633, Int.ofNat 137143653394, Int.ofNat 298931068742, Int.ofNat 162549666447, Int.ofNat 219999010683,
    Int.ofNat 132228889598, Int.ofNat 50809912975, Int.ofNat 13767999818, Int.negSucc 158741047885, Int.negSucc 165506812311, Int.negSucc 298518729664, Int.negSucc 278785559993, Int.negSucc 255504051987,
    Int.negSucc 175617765268, Int.negSucc 24553721631, Int.ofNat 105917360050, Int.ofNat 213564400390, Int.ofNat 258507652633, Int.ofNat 201082934570, Int.ofNat 77637550908, Int.negSucc 53016905809,
    Int.negSucc 139862803459, Int.negSucc 145773430432, Int.negSucc 63191274899, Int.ofNat 37122994953, Int.ofNat 50302459320, Int.ofNat 19156719468, Int.ofNat 1974977024, Int.negSucc 2724460982,
    Int.negSucc 1441705388, Int.negSucc 345495612, Int.negSucc 61502440, Int.negSucc 3814303, Int.negSucc 168518, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 141969710028, Int.ofNat 144332127597, Int.ofNat 286777756570, Int.ofNat 149117690584, Int.ofNat 292784073905, Int.ofNat 156767918264, Int.ofNat 294210314538, Int.ofNat 162592121869,
    Int.ofNat 278012211799, Int.ofNat 157834015188, Int.ofNat 227768839254, Int.ofNat 129278311278, Int.ofNat 130123772593, Int.ofNat 62738681912, Int.negSucc 12929516010, Int.negSucc 45675050084,
    Int.negSucc 169816409838, Int.negSucc 170731601550, Int.negSucc 276006161292, Int.negSucc 246191999874, Int.negSucc 259469054366, Int.negSucc 192239504095, Int.negSucc 99626640758, Int.negSucc 597436124,
    Int.ofNat 115719923925, Int.ofNat 190326201874, Int.ofNat 214166969892, Int.ofNat 184931962263, Int.ofNat 96320016920, Int.negSucc 8772571731, Int.negSucc 92184498567, Int.negSucc 122333018754,
    Int.negSucc 92670272375, Int.negSucc 30789141581, Int.ofNat 34343384229, Int.ofNat 40504818835, Int.ofNat 14904559256, Int.ofNat 1355736706, Int.negSucc 2401243698, Int.negSucc 1283394405,
    Int.negSucc 313266700, Int.negSucc 57282049, Int.negSucc 3637933, Int.negSucc 164773, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 58092375837, Int.ofNat 176241030019, Int.ofNat 111392579017, Int.ofNat 159496490376, Int.ofNat 95890165507, Int.ofNat 123496171369, Int.ofNat 66637628408, Int.ofNat 64834188782,
    Int.ofNat 19978344349, Int.negSucc 17217739791, Int.negSucc 45387428772, Int.negSucc 115221418984, Int.negSucc 123229817345, Int.negSucc 207998303185, Int.negSucc 193692866745, Int.negSucc 260006691308,
    Int.negSucc 221765570321, Int.negSucc 233076041185, Int.negSucc 170397025183, Int.negSucc 113944646340, Int.negSucc 34463372807, Int.ofNat 54636757892, Int.ofNat 122809307751, Int.ofNat 173378143310,
    Int.ofNat 185426115589, Int.ofNat 151018397700, Int.ofNat 91320687197, Int.ofNat 9610917002, Int.negSucc 59548241280, Int.negSucc 95177836485, Int.negSucc 92766554350, Int.negSucc 50645168142,
    Int.negSucc 7452937087, Int.ofNat 30067127088, Int.ofNat 31040968956, Int.ofNat 10848790378, Int.ofNat 753547486, Int.negSucc 2038990273, Int.negSucc 1094137152, Int.negSucc 271433683,
    Int.negSucc 50966661, Int.negSucc 3315606, Int.negSucc 154027, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 49763283424, Int.negSucc 87159056170, Int.negSucc 107616298453, Int.negSucc 99453390677, Int.negSucc 130825514063, Int.negSucc 122693294906, Int.negSucc 165378201763, Int.negSucc 153190750922,
    Int.negSucc 203283799008, Int.negSucc 183250719370, Int.negSucc 230973517813, Int.negSucc 199828022399, Int.negSucc 230133903593, Int.negSucc 185687666036, Int.negSucc 183474166370, Int.negSucc 126162681014,
    Int.negSucc 86751550546, Int.negSucc 22895567912, Int.ofNat 37191587487, Int.ofNat 91589763093, Int.ofNat 135475991791, Int.ofNat 156604878783, Int.ofNat 149845744167, Int.ofNat 122529159320,
    Int.ofNat 67938373094, Int.ofNat 11276342768, Int.negSucc 41632505562, Int.negSucc 75737571037, Int.negSucc 76572810491, Int.negSucc 60000842894, Int.negSucc 20868794495, Int.ofNat 6688592199,
    Int.ofNat 24721881372, Int.ofNat 22561877788, Int.ofNat 7339024393, Int.ofNat 249213285, Int.negSucc 1666589105, Int.negSucc 893148030, Int.negSucc 224713303, Int.negSucc 43315332,
    Int.negSucc 2887334, Int.negSucc 137641, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 90279785397, Int.negSucc 209104577001, Int.negSucc 180548973159, Int.negSucc 208719957157, Int.negSucc 179192741895, Int.negSucc 204782296229, Int.negSucc 172578279259, Int.negSucc 191340271529,
    Int.negSucc 154641540888, Int.negSucc 160979870240, Int.negSucc 118690780832, Int.negSucc 107897701453, Int.negSucc 60877075448, Int.negSucc 33031428197, Int.ofNat 14304527359, Int.ofNat 50351860351,
    Int.ofNat 88850723366, Int.ofNat 115333033409, Int.ofNat 132506636156, Int.ofNat 130846423334, Int.ofNat 117615844211, Int.ofNat 83823859401, Int.ofNat 45718444439, Int.ofNat 986851258,
    Int.negSucc 36789679792, Int.negSucc 57844653606, Int.negSucc 67050063832, Int.negSucc 50165684935, Int.negSucc 31269091772, Int.negSucc 2520103853, Int.ofNat 13127243689, Int.ofNat 18990301923,
    Int.ofNat 15484802115, Int.ofNat 4563370933, Int.negSucc 112437362, Int.negSucc 1309788331, Int.negSucc 697904552, Int.negSucc 177715782, Int.negSucc 35156881, Int.negSucc 2402113,
    Int.negSucc 117568, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49984861119, Int.negSucc 81500952794, Int.negSucc 94976111073, Int.negSucc 72244133306, Int.negSucc 79590719737, Int.negSucc 53065465316, Int.negSucc 53042160401, Int.negSucc 23405740899,
    Int.negSucc 15513720343, Int.ofNat 15635990963, Int.ofNat 29827353945, Int.ofNat 59225272572, Int.ofNat 74839222165, Int.ofNat 97198365887, Int.ofNat 106159776915, Int.ofNat 115030283600,
    Int.ofNat 109045466307, Int.ofNat 99761423792, Int.ofNat 76314595787, Int.ofNat 50736977893, Int.ofNat 18625886811, Int.negSucc 11605633529, Int.negSucc 34127448062, Int.negSucc 51820968280,
    Int.negSucc 50281565738, Int.negSucc 46374625883, Int.negSucc 25788889739, Int.negSucc 10521922012, Int.ofNat 6644657031, Int.ofNat 14165752919, Int.ofNat 13568198741, Int.ofNat 9976983009,
    Int.ofNat 2555950705, Int.negSucc 323949448, Int.negSucc 988545606, Int.negSucc 521842119, Int.negSucc 134230244, Int.negSucc 27245595, Int.negSucc 1908830, Int.negSucc 95974,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24407650334, Int.ofNat 40420175487, Int.ofNat 52090612691, Int.ofNat 47322138404, Int.ofNat 61352411783, Int.ofNat 59884020718, Int.ofNat 74729534523, Int.ofNat 75290987701,
    Int.ofNat 88641828804, Int.ofNat 88803560690, Int.ofNat 97608093788, Int.ofNat 94018379726, Int.ofNat 95000538411, Int.ofNat 84549095805, Int.ofNat 75515273622, Int.ofNat 57518066891,
    Int.ofNat 39327735047, Int.ofNat 17747183905, Int.negSucc 4149929057, Int.negSucc 20768274159, Int.negSucc 37361863377, Int.negSucc 40417783883, Int.negSucc 44270111654, Int.negSucc 32673889169,
    Int.negSucc 24659273093, Int.negSucc 8328563272, Int.ofNat 1609335481, Int.ofNat 9492649158, Int.ofNat 12158416185, Int.ofNat 8972773758, Int.ofNat 5985990848, Int.ofNat 1235399973,
    Int.negSucc 406774805, Int.negSucc 715553552, Int.negSucc 373225329, Int.negSucc 96799832, Int.negSucc 20154940, Int.negSucc 1448480, Int.negSucc 74860, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 39303344939, Int.ofNat 83977466927, Int.ofNat 78627416408, Int.ofNat 83546347210, Int.ofNat 78107279523, Int.ofNat 81566175725, Int.ofNat 75398155750, Int.ofNat 76010552079,
    Int.ofNat 68165242046, Int.ofNat 64514606624, Int.ofNat 54233018193, Int.ofNat 45489978951, Int.ofNat 32984842356, Int.ofNat 19731181405, Int.ofNat 6959778108, Int.negSucc 8159471322,
    Int.negSucc 17447798238, Int.negSucc 29985149581, Int.negSucc 31751153911, Int.negSucc 37320289059, Int.negSucc 30224528871, Int.negSucc 27561243540, Int.negSucc 15405659131, Int.negSucc 8237973985,
    Int.ofNat 1455849399, Int.ofNat 6753634580, Int.ofNat 8762693102, Int.ofNat 8997373092, Int.ofNat 5455097320, Int.ofNat 3303476213, Int.ofNat 456346167, Int.negSucc 397920454,
    Int.negSucc 496074678, Int.negSucc 255199098, Int.negSucc 66626681, Int.negSucc 14227389, Int.negSucc 1049302, Int.negSucc 55778, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20649712098, Int.ofNat 39805862889, Int.ofNat 39611485653, Int.ofNat 36705891133, Int.ofNat 34440669257, Int.ofNat 30306895084, Int.ofNat 25605934357, Int.ofNat 20484735829,
    Int.ofNat 13255808957, Int.ofNat 7692210028, Int.negSucc 1554001947, Int.negSucc 6476425586, Int.negSucc 16368453941, Int.negSucc 19029230830, Int.negSucc 27410159021, Int.negSucc 26157409863,
    Int.negSucc 30760568969, Int.negSucc 24974540128, Int.negSucc 24669473555, Int.negSucc 15852353988, Int.negSucc 11773751382, Int.negSucc 3510379476, Int.ofNat 1159373148, Int.ofNat 5230154802,
    Int.ofNat 7429209634, Int.ofNat 6570902066, Int.ofNat 5903089664, Int.ofNat 3016000671, Int.ofNat 1641893591, Int.ofNat 57289157, Int.negSucc 336913665, Int.negSucc 328941323,
    Int.negSucc 166732061, Int.negSucc 43751850, Int.negSucc 9579944, Int.negSucc 725403, Int.negSucc 39688, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1262594600, Int.negSucc 5499848890, Int.negSucc 3586246762, Int.negSucc 7754427692, Int.negSucc 6614611044, Int.negSucc 11904898042, Int.negSucc 11100478373, Int.negSucc 17152534684,
    Int.negSucc 16084939530, Int.negSucc 22182176644, Int.negSucc 20141119526, Int.negSucc 25254977136, Int.negSucc 21608678454, Int.negSucc 24654365107, Int.negSucc 19210857602, Int.negSucc 19531229957,
    Int.negSucc 12936658313, Int.negSucc 10825307136, Int.negSucc 4647946179, Int.negSucc 1487426365, Int.ofNat 2396256386, Int.ofNat 4776641642, Int.ofNat 5413746899, Int.ofNat 5967030099,
    Int.ofNat 4241216216, Int.ofNat 3463711262, Int.ofNat 1486861564, Int.ofNat 703948507, Int.negSucc 105493034, Int.negSucc 256621965, Int.negSucc 208338520, Int.negSucc 104019690,
    Int.negSucc 27398026, Int.negSucc 6150430, Int.negSucc 478380, Int.negSucc 26958, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9413804047, Int.negSucc 12370333965, Int.negSucc 19109055168, Int.negSucc 12818299023, Int.negSucc 19791565187, Int.negSucc 13462195961, Int.negSucc 20407762545, Int.negSucc 13826841384,
    Int.negSucc 20260498920, Int.negSucc 13307967777, Int.negSucc 18605879340, Int.negSucc 11376685826, Int.negSucc 14973768317, Int.negSucc 7890383052, Int.negSucc 9559113852, Int.negSucc 3385882837,
    Int.negSucc 3457501879, Int.ofNat 903212318, Int.ofNat 1582143312, Int.ofNat 3545008111, Int.ofNat 4031296307, Int.ofNat 3815268360, Int.ofNat 3653221215, Int.ofNat 2338152411,
    Int.ofNat 1791743790, Int.ofNat 656976883, Int.ofNat 271768786, Int.negSucc 117678331, Int.negSucc 164363908, Int.negSucc 122039619, Int.negSucc 60813962, Int.negSucc 16256989,
    Int.negSucc 3756663, Int.negSucc 300802, Int.negSucc 17473, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r2_e0_M : List (List Int) := c2_LHB_4_r2_e0_p0 ++ c2_LHB_4_r2_e0_p1 ++ c2_LHB_4_r2_e0_p2 ++ c2_LHB_4_r2_e0_p3 ++ c2_LHB_4_r2_e0_p4 ++ c2_LHB_4_r2_e0_p5 ++ c2_LHB_4_r2_e0_p6
private def c2_LHB_4_r2_e0 : List (List Int) × Nat := (c2_LHB_4_r2_e0_M, 41177709067890916)
private def c2_LHB_4_r2 : List (List (List Int) × Nat) := [c2_LHB_4_r2_e0]

private def c2_LHB_4_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 481154473738811130, Int.ofNat 636439230288536403, Int.ofNat 73205062193299143, Int.negSucc 617721867098871931, Int.ofNat 660397058094262068, Int.negSucc 310133041956959825, Int.negSucc 76212737989231068, Int.ofNat 243563160903287301,
    Int.negSucc 190092568486531374, Int.ofNat 60547804842312201, Int.ofNat 26313377053280499, Int.negSucc 46182329369437459, Int.ofNat 31189457898701853, Int.negSucc 13368601372689975, Int.ofNat 3873340337851509, Int.negSucc 766571429537666,
    Int.ofNat 135602553449021, Int.negSucc 45756576149153, Int.ofNat 13512079232338, Int.ofNat 4246352472070, Int.negSucc 5210939152173, Int.ofNat 42641310264, Int.ofNat 1887642974923, Int.negSucc 461543318524,
    Int.negSucc 675502343985, Int.ofNat 439905159055, Int.ofNat 223792057224, Int.negSucc 358879218508, Int.ofNat 97406043811, Int.ofNat 143805541907, Int.negSucc 145244402457, Int.ofNat 49793295298,
    Int.ofNat 13879410187, Int.negSucc 69493630747, Int.ofNat 55203266699, Int.negSucc 41554966939, Int.negSucc 61565882328, Int.ofNat 81042443724, Int.negSucc 3244587094, Int.negSucc 64758766284,
    Int.ofNat 77961287939, Int.ofNat 64564605766, Int.negSucc 72623696740, Int.negSucc 27513463475, Int.ofNat 65031643933, Int.negSucc 9675530143, Int.negSucc 98207375337, Int.negSucc 29610898643,
    Int.ofNat 81904156625, Int.ofNat 81219792968, Int.ofNat 31548680, Int.negSucc 51821262687, Int.negSucc 40844576627, Int.negSucc 6818393150, Int.ofNat 12585719087, Int.ofNat 12928739452,
    Int.ofNat 6047750790, Int.ofNat 842797913, Int.negSucc 990885890, Int.negSucc 967337792, Int.negSucc 512123310, Int.negSucc 194979049, Int.negSucc 53481246, Int.negSucc 9739385,
    Int.negSucc 5184, Int.ofNat 760261, Int.ofNat 381113, Int.ofNat 121624, Int.ofNat 31895, Int.ofNat 6877, Int.ofNat 1311, Int.ofNat 214,
    Int.ofNat 31, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25431026767554021, Int.ofNat 434636628827857732, Int.negSucc 1202415624485634908, Int.ofNat 1597752840430917598, Int.negSucc 1235284272980254928, Int.ofNat 405822725019666373, Int.ofNat 293247186739928497, Int.negSucc 514570939077045011,
    Int.ofNat 347074232888442578, Int.negSucc 84910493951096275, Int.negSucc 69064946742651753, Int.ofNat 93282544982712878, Int.negSucc 58334620749870278, Int.ofNat 23563986400602086, Int.negSucc 6371120309114778, Int.ofNat 1147208017448364,
    Int.negSucc 199825303139746, Int.ofNat 79647351270507, Int.negSucc 22421763794989, Int.negSucc 10167644568432, Int.ofNat 10047626428600, Int.ofNat 751813283329, Int.negSucc 4226330532027, Int.ofNat 1204138088195,
    Int.ofNat 1236461896085, Int.negSucc 873612502810, Int.negSucc 103456500328, Int.ofNat 308817784522, Int.ofNat 118691973374, Int.negSucc 212991843072, Int.negSucc 81608938532, Int.ofNat 290383557830,
    Int.negSucc 164299738165, Int.negSucc 172457364604, Int.ofNat 244098431596, Int.negSucc 113656759767, Int.negSucc 192754399005, Int.ofNat 200903288500, Int.ofNat 17158575371, Int.negSucc 151075972762,
    Int.ofNat 150940524163, Int.ofNat 137411690021, Int.negSucc 145738208904, Int.negSucc 57306920826, Int.ofNat 131652744070, Int.negSucc 21210849584, Int.negSucc 196692472900, Int.negSucc 56906215508,
    Int.ofNat 164349996427, Int.ofNat 161941275615, Int.negSucc 1256009024, Int.negSucc 104168275292, Int.negSucc 81172390653, Int.negSucc 13164248418, Int.ofNat 25374347831, Int.ofNat 25774294239,
    Int.ofNat 12003359447, Int.ofNat 1620397417, Int.negSucc 2001726883, Int.negSucc 1924029358, Int.negSucc 1022892814, Int.negSucc 383279101, Int.negSucc 106846951, Int.negSucc 18513972,
    Int.negSucc 115405, Int.ofNat 1579400, Int.ofNat 742399, Int.ofNat 244222, Int.ofNat 62186, Int.ofNat 13682, Int.ofNat 2549, Int.ofNat 424,
    Int.ofNat 60, Int.ofNat 7, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1633192094121043247, Int.negSucc 3101256700665823734, Int.ofNat 2563687433377066488, Int.negSucc 1648817497128132493, Int.ofNat 571034645911942473, Int.ofNat 285790418407550974, Int.negSucc 643788764964114974, Int.ofNat 535042572276807284,
    Int.negSucc 227016186676331788, Int.negSucc 19469973686688086, Int.ofNat 109611388735672762, Int.negSucc 91300250530263986, Int.ofNat 45290201367593995, Int.negSucc 14540338437440590, Int.ofNat 2743993771945013, Int.negSucc 211938487024996,
    Int.ofNat 47658166952248, Int.negSucc 56278562467548, Int.ofNat 11488833524659, Int.ofNat 13881379534466, Int.negSucc 8909561402989, Int.negSucc 1950197292587, Int.ofNat 3862241352906, Int.negSucc 225179006871,
    Int.negSucc 1599271277019, Int.ofNat 700673294302, Int.ofNat 599985242518, Int.negSucc 691941067601, Int.ofNat 121633917050, Int.ofNat 290531741358, Int.negSucc 250662961747, Int.ofNat 83985647869,
    Int.ofNat 6286695601, Int.negSucc 116740333418, Int.ofNat 112221941694, Int.negSucc 101400429968, Int.negSucc 112467173679, Int.ofNat 170279032268, Int.negSucc 17340650570, Int.negSucc 126821323659,
    Int.ofNat 163880790415, Int.ofNat 122002687221, Int.negSucc 150135038318, Int.negSucc 48527596145, Int.ofNat 130893203225, Int.negSucc 26689113518, Int.negSucc 197099967953, Int.negSucc 51522608462,
    Int.ofNat 168309013229, Int.ofNat 159021896242, Int.negSucc 5259642449, Int.negSucc 105173515818, Int.negSucc 79919877973, Int.negSucc 11632392233, Int.ofNat 25882231140, Int.ofNat 25609005448,
    Int.ofNat 11664503178, Int.ofNat 1441158996, Int.negSucc 2041574920, Int.negSucc 1917724008, Int.negSucc 998633571, Int.negSucc 374961252, Int.negSucc 101171348, Int.negSucc 17788120,
    Int.ofNat 289434, Int.ofNat 1535030, Int.ofNat 741118, Int.ofNat 233368, Int.ofNat 60384, Int.ofNat 12913, Int.ofNat 2434, Int.ofNat 394,
    Int.ofNat 57, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1601261569692938454, Int.ofNat 2700681525475694258, Int.negSucc 1441034128169566248, Int.ofNat 18473815896182213, Int.ofNat 965431133948089337, Int.negSucc 1229127823827438720, Int.ofNat 909236552660209489, Int.negSucc 383870370281084898,
    Int.negSucc 14036922144599144, Int.ofNat 167864281224217732, Int.negSucc 147598664424836286, Int.ofNat 74675994764625920, Int.negSucc 22055928296854717, Int.ofNat 1548766493666808, Int.ofNat 1701938012589424, Int.negSucc 713263475600524,
    Int.ofNat 52907872660571, Int.ofNat 38029937893704, Int.ofNat 4806884812031, Int.negSucc 18777118357861, Int.ofNat 6160573003185, Int.ofNat 4611836447288, Int.negSucc 4078056168853, Int.negSucc 206140754579,
    Int.ofNat 1600460022780, Int.negSucc 430564696655, Int.negSucc 416543900924, Int.ofNat 229850267831, Int.ofNat 297135087764, Int.negSucc 254425970834, Int.negSucc 142089391048, Int.ofNat 330850596430,
    Int.negSucc 161645674137, Int.negSucc 185073815763, Int.ofNat 243636544193, Int.negSucc 114625330709, Int.negSucc 180779034796, Int.ofNat 200422105015, Int.ofNat 4554760496, Int.negSucc 139832070827,
    Int.ofNat 161644110443, Int.ofNat 121561446377, Int.negSucc 153031298592, Int.negSucc 44199630128, Int.ofNat 132311816162, Int.negSucc 35739007765, Int.negSucc 197626831378, Int.negSucc 41281426810,
    Int.ofNat 173008327991, Int.ofNat 154732312921, Int.negSucc 11784993937, Int.negSucc 107029063408, Int.negSucc 77545062652, Int.negSucc 9179843855, Int.ofNat 26732521404, Int.ofNat 25247255263,
    Int.ofNat 11139651791, Int.ofNat 1143461714, Int.negSucc 2115659070, Int.negSucc 1887950018, Int.negSucc 971367726, Int.negSucc 354138461, Int.negSucc 95355524, Int.negSucc 15373156,
    Int.ofNat 490563, Int.ofNat 1585739, Int.ofNat 704340, Int.ofNat 223622, Int.ofNat 55866, Int.ofNat 12005, Int.ofNat 2201, Int.ofNat 357,
    Int.ofNat 50, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 291509242776934996, Int.ofNat 975957692686562374, Int.negSucc 1835889880329180640, Int.ofNat 2474864281075102334, Int.negSucc 2393630421856101859, Int.ofNat 1632820620049140701, Int.negSucc 654731136208617367, Int.negSucc 63703899509360164,
    Int.ofNat 340648225863924327, Int.negSucc 294202459274106983, Int.ofNat 143686764149662981, Int.negSucc 32889176935463618, Int.negSucc 8967574501339321, Int.ofNat 11512208980427581, Int.negSucc 4951901687377313, Int.ofNat 1029035928376680,
    Int.negSucc 7522910189672, Int.negSucc 28106636433201, Int.negSucc 24465830804819, Int.ofNat 21702240578473, Int.negSucc 1136295857897, Int.negSucc 7152254453320, Int.ofNat 2916381056924, Int.ofNat 1935210798364,
    Int.negSucc 1962096214845, Int.ofNat 22875121135, Int.ofNat 961112854501, Int.negSucc 524960046123, Int.negSucc 90903202542, Int.ofNat 258545358981, Int.negSucc 119030503377, Int.ofNat 49283916527,
    Int.negSucc 67130606866, Int.negSucc 51788605914, Int.ofNat 121423059793, Int.negSucc 155356185636, Int.negSucc 81890615523, Int.ofNat 193367288842, Int.negSucc 48371495149, Int.negSucc 117306793778,
    Int.ofNat 185537156128, Int.ofNat 99493968308, Int.negSucc 162688962664, Int.negSucc 28555800784, Int.ofNat 131499607771, Int.negSucc 48777572256, Int.negSucc 197187417543, Int.negSucc 27829320168,
    Int.ofNat 180371503824, Int.ofNat 147603472336, Int.negSucc 20955475883, Int.negSucc 108934306337, Int.negSucc 74221475171, Int.negSucc 5750524242, Int.ofNat 27763868570, Int.ofNat 24743513399,
    Int.ofNat 10374942609, Int.ofNat 747439934, Int.negSucc 2194617387, Int.negSucc 1858547302, Int.negSucc 922191842, Int.negSucc 331945974, Int.negSucc 85046092, Int.negSucc 13232981,
    Int.ofNat 1045321, Int.ofNat 1548795, Int.ofNat 676902, Int.ofNat 205093, Int.ofNat 51015, Int.ofNat 10639, Int.ofNat 1937, Int.ofNat 306,
    Int.ofNat 42, Int.ofNat 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2040915027755867558, Int.negSucc 4117911819320623767, Int.ofNat 4023601946928518735, Int.negSucc 3430465356773484256, Int.ofNat 2253740805571871163, Int.negSucc 859736572336695893, Int.negSucc 211839024545254231, Int.ofNat 662068938755524151,
    Int.negSucc 587829271661496366, Int.ofNat 303493345352549850, Int.negSucc 69655055961423184, Int.negSucc 30297462557360663, Int.ofNat 38514553658540079, Int.negSucc 19304235025070722, Int.ofNat 5330695957712525, Int.negSucc 525982317263501,
    Int.negSucc 128356425013817, Int.negSucc 784139833160, Int.ofNat 48285453172357, Int.negSucc 20316134606240, Int.negSucc 6487420819340, Int.ofNat 9803709142785, Int.negSucc 1504860788567, Int.negSucc 2933285080492,
    Int.ofNat 1546179699344, Int.ofNat 670514976482, Int.negSucc 832223278573, Int.negSucc 79083431715, Int.ofNat 614992726935, Int.negSucc 257580466451, Int.negSucc 269580318675, Int.ofNat 372661583140,
    Int.negSucc 136266229062, Int.negSucc 196894247207, Int.ofNat 223348928196, Int.negSucc 113966704601, Int.negSucc 145419141735, Int.ofNat 191881502291, Int.negSucc 23200678207, Int.negSucc 111302447982,
    Int.ofNat 180157515851, Int.ofNat 86253545484, Int.negSucc 163614778972, Int.negSucc 16691679403, Int.ofNat 129792056783, Int.negSucc 64835269508, Int.negSucc 195503372606, Int.negSucc 9037163497,
    Int.ofNat 187387325771, Int.ofNat 138064582900, Int.negSucc 32213393424, Int.negSucc 111069255906, Int.negSucc 69558516424, Int.negSucc 1505449831, Int.ofNat 28949483723, Int.ofNat 23964922421,
    Int.ofNat 9425856031, Int.ofNat 269489168, Int.negSucc 2291802115, Int.negSucc 1800504513, Int.negSucc 869465626, Int.negSucc 299813523, Int.negSucc 74850206, Int.negSucc 10052910,
    Int.ofNat 1419468, Int.ofNat 1550211, Int.ofNat 625484, Int.ofNat 185832, Int.ofNat 44713, Int.ofNat 9166, Int.ofNat 1627, Int.ofNat 252,
    Int.ofNat 34, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1952781779344892415, Int.ofNat 3686568201657650169, Int.negSucc 2989826685203037149, Int.ofNat 1826340629504552438, Int.negSucc 457379662594172366, Int.negSucc 651926856193661902, Int.ofNat 1139887692309815966, Int.negSucc 1005329408043087460,
    Int.ofNat 559071920416810765, Int.negSucc 150035866840477429, Int.negSucc 56137344358103419, Int.ofNat 89452884183502299, Int.negSucc 52941096211616347, Int.ofNat 17976277594312857, Int.negSucc 2779231268879654, Int.negSucc 352990427613351,
    Int.ofNat 172476473119241, Int.ofNat 70061706427289, Int.negSucc 66153584587558, Int.ofNat 9628170557935, Int.ofNat 16219476834566, Int.negSucc 10341584723621, Int.negSucc 1891340213570, Int.ofNat 4821955607415,
    Int.negSucc 1245907836819, Int.negSucc 1298236178381, Int.ofNat 1140596234036, Int.negSucc 11313462801, Int.negSucc 363063198610, Int.ofNat 75775020936, Int.ofNat 113582689921, Int.ofNat 38298227469,
    Int.negSucc 208777319110, Int.ofNat 42557642000, Int.ofNat 147206632157, Int.negSucc 236659081617, Int.negSucc 37215517895, Int.ofNat 224444868384, Int.negSucc 93014107747, Int.negSucc 96557567439,
    Int.ofNat 212917206897, Int.ofNat 59013768583, Int.negSucc 175958355059, Int.ofNat 5401521185, Int.ofNat 126075574989, Int.negSucc 84966502786, Int.negSucc 190666672134, Int.ofNat 12905585760,
    Int.ofNat 195344773875, Int.ofNat 125055176759, Int.negSucc 45815403774, Int.negSucc 112420951797, Int.negSucc 63613133270, Int.ofNat 3499686113, Int.ofNat 30071060815, Int.ofNat 22947509077,
    Int.ofNat 8264438014, Int.negSucc 273581007, Int.negSucc 2367404063, Int.negSucc 1736648814, Int.negSucc 797694776, Int.negSucc 266940916, Int.negSucc 62088463, Int.negSucc 7189857,
    Int.ofNat 1897104, Int.ofNat 1494028, Int.ofNat 570647, Int.ofNat 162850, Int.ofNat 38000, Int.ofNat 7597, Int.ofNat 1305, Int.ofNat 197,
    Int.ofNat 25, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 436048831774077737, Int.negSucc 651276648217343315, Int.ofNat 41635174360812209, Int.ofNat 767286492408886701, Int.negSucc 1448749269225145065, Int.ofNat 1688721336677990060, Int.negSucc 1404223822826537352, Int.ofNat 808027105615536454,
    Int.negSucc 237158914363586179, Int.negSucc 88869690483758211, Int.ofNat 164294855099164821, Int.negSucc 111271144084939076, Int.ofNat 44457797369219911, Int.negSucc 8968486423890873, Int.negSucc 641393412374745, Int.ofNat 777760349598990,
    Int.ofNat 8029044677632, Int.negSucc 155649123352645, Int.ofNat 62130833056330, Int.ofNat 10574774045249, Int.negSucc 24808639110544, Int.ofNat 7905159450521, Int.ofNat 5811806183024, Int.negSucc 5092978211764,
    Int.negSucc 354431273377, Int.ofNat 2279302939372, Int.negSucc 780550297482, Int.negSucc 768165274536, Int.ofNat 883425267547, Int.negSucc 81767747810, Int.negSucc 426905823838, Int.ofNat 328058120430,
    Int.negSucc 64882248683, Int.negSucc 172139031853, Int.ofNat 149835741277, Int.negSucc 111693160908, Int.negSucc 66452003874, Int.ofNat 163460239644, Int.negSucc 69604193290, Int.negSucc 56283674866,
    Int.ofNat 199758048233, Int.ofNat 26801596112, Int.negSucc 169085068275, Int.ofNat 25812971961, Int.ofNat 116462668469, Int.negSucc 106832504477, Int.negSucc 182278530105, Int.ofNat 40305439416,
    Int.ofNat 201027683274, Int.ofNat 108234835205, Int.negSucc 60530830636, Int.negSucc 112954465319, Int.negSucc 56134171985, Int.ofNat 9052289986, Int.ofNat 31049999807, Int.ofNat 21565638190,
    Int.ofNat 6941193419, Int.negSucc 837446504, Int.negSucc 2438350773, Int.negSucc 1639736714, Int.negSucc 722450703, Int.negSucc 228298813, Int.negSucc 49786869, Int.negSucc 4144007,
    Int.ofNat 2242681, Int.ofNat 1413269, Int.ofNat 507864, Int.ofNat 137753, Int.ofNat 31354, Int.ofNat 5988, Int.ofNat 1010, Int.ofNat 144,
    Int.ofNat 18, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 884504172141587380, Int.negSucc 1845082515510638006, Int.ofNat 2015823719486845121, Int.negSucc 2125024698225596615, Int.ofNat 1990145743618282652, Int.negSucc 1531876696066587182, Int.ofNat 863511389299972981, Int.negSucc 232367516583302138,
    Int.negSucc 153936769728762820, Int.ofNat 257392039198879196, Int.negSucc 188264042787646252, Int.ofNat 84725181974069447, Int.negSucc 20464487560426312, Int.negSucc 819794202180359, Int.ofNat 2215974821085320, Int.negSucc 326471870048276,
    Int.negSucc 298409941160327, Int.ofNat 180201043975924, Int.negSucc 22908770036177, Int.negSucc 36191710210626, Int.ofNat 28480410467489, Int.negSucc 1090202788126, Int.negSucc 10488343532577, Int.ofNat 4977181879233,
    Int.ofNat 1837090230907, Int.negSucc 2566081414814, Int.ofNat 398725863200, Int.ofNat 892342726576, Int.negSucc 419830645204, Int.negSucc 379328017994, Int.ofNat 373948961038, Int.ofNat 124333579084,
    Int.negSucc 404545054040, Int.ofNat 123792235010, Int.ofNat 193881094060, Int.negSucc 314715845637, Int.ofNat 9004759643, Int.ofNat 244644226583, Int.negSucc 135109632012, Int.negSucc 57100584005,
    Int.ofNat 229380145713, Int.negSucc 927519650, Int.negSucc 177058785524, Int.ofNat 51142254569, Int.ofNat 105018510319, Int.negSucc 131272397244, Int.negSucc 167664036506, Int.ofNat 69871641082,
    Int.ofNat 204708231400, Int.ofNat 87573312219, Int.negSucc 76635867502, Int.negSucc 111590945880, Int.negSucc 47120992478, Int.ofNat 14939952799, Int.ofNat 31625098443, Int.ofNat 19857637578,
    Int.ofNat 5475348340, Int.negSucc 1415690314, Int.negSucc 2457642658, Int.negSucc 1531725986, Int.negSucc 634042320, Int.negSucc 189941818, Int.negSucc 37280934, Int.negSucc 1413614,
    Int.ofNat 2446980, Int.ofNat 1315420, Int.ofNat 432812, Int.ofNat 114282, Int.ofNat 24442, Int.ofNat 4598, Int.ofNat 725, Int.ofNat 102,
    Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1080810546204272479, Int.ofNat 2118937510659918488, Int.negSucc 1968065630667693743, Int.ofNat 1660849005361433800, Int.negSucc 1179539404176173824, Int.ofNat 594159874456287189, Int.negSucc 59277981654220404, Int.negSucc 272741068770093892,
    Int.ofNat 354156678962470407, Int.negSucc 262989023273497603, Int.ofNat 127580509865670361, Int.negSucc 34618564542296224, Int.negSucc 1026214583633378, Int.ofNat 4714432814451325, Int.negSucc 1142500814473439, Int.negSucc 497620082492521,
    Int.ofNat 413890420738951, Int.negSucc 100840150878367, Int.negSucc 33902392789028, Int.ofNat 53282328052325, Int.negSucc 22074778781760, Int.negSucc 9298418401126, Int.ofNat 13345974776236, Int.negSucc 2033792347367,
    Int.negSucc 4423082788586, Int.ofNat 2927068437646, Int.ofNat 455204996008, Int.negSucc 1574901285598, Int.ofNat 678526587684, Int.ofNat 348577701736, Int.negSucc 454208442182, Int.ofNat 86077456403,
    Int.ofNat 36946267171, Int.negSucc 51126859024, Int.negSucc 2247470630, Int.negSucc 118253924907, Int.ofNat 73026636733, Int.ofNat 107694863570, Int.negSucc 133670952771, Int.ofNat 29812712179,
    Int.ofNat 208396839543, Int.negSucc 56452459072, Int.negSucc 156968061071, Int.ofNat 78955542834, Int.ofNat 82119625755, Int.negSucc 154895279194, Int.negSucc 146734991639, Int.ofNat 103577420082,
    Int.ofNat 203474463561, Int.ofNat 62013679876, Int.negSucc 92102649429, Int.negSucc 108058709919, Int.negSucc 36649031624, Int.ofNat 20853907244, Int.ofNat 31705948331, Int.ofNat 17746408066,
    Int.ofNat 3911024892, Int.negSucc 1935235165, Int.negSucc 2449113251, Int.negSucc 1391984907, Int.negSucc 543691744, Int.negSucc 151087493, Int.negSucc 25535001, Int.ofNat 710359,
    Int.ofNat 2597569, Int.ofNat 1152855, Int.ofNat 365952, Int.ofNat 88792, Int.ofNat 18769, Int.ofNat 3254, Int.ofNat 510, Int.ofNat 65,
    Int.ofNat 7, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 509513330066565446, Int.negSucc 952034430553695151, Int.ofNat 755284358520572505, Int.negSucc 450081733233056407, Int.ofNat 92222055084711390, Int.ofNat 225919515153388987, Int.negSucc 410175314519146548, Int.ofNat 421573442511722139,
    Int.negSucc 304522694874665377, Int.ofNat 153061082835264755, Int.negSucc 44046038880317237, Int.negSucc 2061066468800478, Int.ofNat 7895786086904214, Int.negSucc 2379607720354803, Int.negSucc 759151537138405, Int.ofNat 813123163136861,
    Int.negSucc 234614460077211, Int.negSucc 24573807169573, Int.ofNat 74595317475907, Int.negSucc 53741348238842, Int.ofNat 6741704509856, Int.ofNat 19990815900640, Int.negSucc 12789877889012, Int.negSucc 2056462215765,
    Int.ofNat 5772648612442, Int.negSucc 1665273822206, Int.negSucc 1637442055011, Int.ofNat 1569572084227, Int.ofNat 154107129706, Int.negSucc 1008669779782, Int.ofNat 431272536922, Int.ofNat 348962274983,
    Int.negSucc 549368337482, Int.ofNat 117842051838, Int.ofNat 235939975870, Int.negSucc 323623460704, Int.ofNat 41054129878, Int.ofNat 217280504369, Int.negSucc 147122745901, Int.ofNat 9933961441,
    Int.ofNat 209005347853, Int.negSucc 76178867509, Int.negSucc 148257496570, Int.ofNat 99521031119, Int.ofNat 57193126147, Int.negSucc 176483489232, Int.negSucc 116408982341, Int.ofNat 136572009935,
    Int.ofNat 196183832277, Int.ofNat 33280593624, Int.negSucc 106961522802, Int.negSucc 101562381608, Int.negSucc 24782239331, Int.ofNat 26435928675, Int.ofNat 31031164764, Int.ofNat 15295095245,
    Int.ofNat 2331771731, Int.negSucc 2407942328, Int.negSucc 2367220648, Int.negSucc 1240165634, Int.negSucc 449443557, Int.negSucc 113728595, Int.negSucc 15763835, Int.ofNat 2611718,
    Int.ofNat 2459719, Int.ofNat 1015597, Int.ofNat 286109, Int.ofNat 68759, Int.ofNat 13157, Int.ofNat 2280, Int.ofNat 319, Int.ofNat 41,
    Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 45985187160732176, Int.negSucc 126832198108356918, Int.ofNat 220859544368153207, Int.negSucc 342585801585210713, Int.ofNat 444009455609829055, Int.negSucc 476492273857050974, Int.ofNat 417239664686668462, Int.negSucc 288159727719001116,
    Int.ofNat 145290155049840350, Int.negSucc 41698748780613254, Int.negSucc 4575491291169307, Int.ofNat 10577345631937888, Int.negSucc 3456486140390335, Int.negSucc 1120723183619562, Int.ofNat 1362883868240110, Int.negSucc 422479267052841,
    Int.negSucc 27431761622761, Int.ofNat 93285585258923, Int.negSucc 80732209207580, Int.ofNat 36528343419044, Int.ofNat 15184318871207, Int.negSucc 27116645562443, Int.ofNat 7265552275834, Int.ofNat 7697040051867,
    Int.negSucc 6525726228069, Int.ofNat 326873042429, Int.ofNat 2474740113636, Int.negSucc 1456070874163, Int.negSucc 358726494563, Int.ofNat 770572540781, Int.negSucc 83733663409, Int.negSucc 359770979611,
    Int.ofNat 68020895051, Int.ofNat 207091249736, Int.negSucc 202928033764, Int.negSucc 153390636897, Int.ofNat 256464319933, Int.ofNat 34422738497, Int.negSucc 198075448971, Int.ofNat 133392304419,
    Int.ofNat 187837575192, Int.negSucc 148342830569, Int.negSucc 113960709543, Int.ofNat 127615332436, Int.ofNat 18425548561, Int.negSucc 192805523484, Int.negSucc 78177174390, Int.ofNat 169647191707,
    Int.ofNat 181400623078, Int.negSucc 4128259, Int.negSucc 118654031047, Int.negSucc 91663723982, Int.negSucc 12078508801, Int.ofNat 31259578250, Int.ofNat 29570082730, Int.ofNat 12526173837,
    Int.ofNat 765555802, Int.negSucc 2742457209, Int.negSucc 2243129302, Int.negSucc 1067631361, Int.negSucc 356324061, Int.negSucc 81141193, Int.negSucc 6824257, Int.ofNat 3439307,
    Int.ofNat 2365809, Int.ofNat 810176, Int.ofNat 225871, Int.ofNat 48047, Int.ofNat 9236, Int.ofNat 1410, Int.ofNat 199, Int.ofNat 21,
    Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 231948309603272366, Int.ofNat 466724604261821005, Int.negSucc 469375299433522869, Int.ofNat 456765808372708148, Int.negSucc 412043412647310133, Int.ofNat 328008899964197438, Int.negSucc 216546977546435970, Int.ofNat 106632024483256964,
    Int.negSucc 28041107190468084, Int.negSucc 7573397451284331, Int.ofNat 11231341197925092, Int.negSucc 3538386959912707, Int.negSucc 1610917110562022, Int.ofNat 1912317622883913, Int.negSucc 613571580550123, Int.negSucc 59547909956399,
    Int.ofNat 122326815720955, Int.negSucc 92624094662144, Int.ofNat 69003202133239, Int.negSucc 8549688855508, Int.negSucc 35524912669237, Int.ofNat 24913355407944, Int.ofNat 3260486626120, Int.negSucc 11719146942554,
    Int.ofNat 4336904194790, Int.ofNat 2587512776745, Int.negSucc 3360120012685, Int.ofNat 788606241831, Int.ofNat 1316915362070, Int.negSucc 1230857631282, Int.ofNat 15949966421, Int.ofNat 568852221704,
    Int.negSucc 432872192115, Int.negSucc 24727945577, Int.ofNat 192533119812, Int.negSucc 181094302129, Int.ofNat 55446896412, Int.ofNat 97361572446, Int.negSucc 100573094314, Int.ofNat 107280244425,
    Int.ofNat 125668685192, Int.negSucc 151043252516, Int.negSucc 74769680389, Int.ofNat 130807536906, Int.negSucc 22955772891, Int.negSucc 199054392760, Int.negSucc 29163928399, Int.ofNat 196635619187,
    Int.ofNat 156477702210, Int.negSucc 33864129774, Int.negSucc 126680179699, Int.negSucc 78378547580, Int.ofNat 1167707448, Int.ofNat 34937875314, Int.ofNat 27147246036, Int.ofNat 9534441102,
    Int.negSucc 639739726, Int.negSucc 2976073840, Int.negSucc 2045482176, Int.negSucc 888219914, Int.negSucc 270547651, Int.negSucc 50935303, Int.negSucc 1216050, Int.ofNat 4236624,
    Int.ofNat 1974063, Int.ofNat 662249, Int.ofNat 158507, Int.ofNat 34038, Int.ofNat 5660, Int.ofNat 878, Int.ofNat 104, Int.ofNat 11,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 168123985449436874, Int.negSucc 327922375407700337, Int.ofNat 302019011658746042, Int.negSucc 257162129645133918, Int.ofNat 195048790334590117, Int.negSucc 123830509251907788, Int.ofNat 57849007735336620, Int.negSucc 11635278510635740,
    Int.negSucc 8699019605001719, Int.ofNat 9145216576937468, Int.negSucc 2331263318077383, Int.negSucc 2105270831726499, Int.ofNat 2206756342141031, Int.negSucc 708095297899883, Int.negSucc 114968428437946, Int.ofNat 161093329566774,
    Int.negSucc 88894404799491, Int.ofNat 89205787310994, Int.negSucc 45951490693385, Int.negSucc 29700169208727, Int.ofNat 47379420330802, Int.negSucc 11800017218036, Int.negSucc 14606888348997, Int.ofNat 11971926663598,
    Int.negSucc 411444049728, Int.negSucc 4328179607727, Int.ofNat 2612217143626, Int.ofNat 527368812298, Int.negSucc 1663913162678, Int.ofNat 504394122215, Int.ofNat 734682003255, Int.negSucc 718923586861,
    Int.negSucc 112472746602, Int.ofNat 513927300696, Int.negSucc 325332398340, Int.negSucc 215582577392, Int.ofNat 394795445716, Int.negSucc 23324750349, Int.negSucc 215187248059, Int.ofNat 210412005414,
    Int.ofNat 116785317598, Int.negSucc 210641411414, Int.negSucc 34504671140, Int.ofNat 142780998242, Int.negSucc 71707680692, Int.negSucc 193495358870, Int.ofNat 25197278346, Int.ofNat 216160586128,
    Int.ofNat 123335712808, Int.negSucc 69218568249, Int.negSucc 128841041925, Int.negSucc 61361719670, Int.ofNat 13939746725, Int.ofNat 36988196082, Int.ofNat 23869210923, Int.ofNat 6481808267,
    Int.negSucc 1893700681, Int.negSucc 3022773117, Int.negSucc 1808137437, Int.negSucc 708692314, Int.negSucc 189393274, Int.negSucc 29240898, Int.ofNat 3838280, Int.ofNat 3931419,
    Int.ofNat 1714619, Int.ofNat 471191, Int.ofNat 114260, Int.ofNat 20778, Int.ofNat 3535, Int.ofNat 455, Int.ofNat 55, Int.ofNat 4,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 67366180914570811, Int.ofNat 128343869702616998, Int.negSucc 109986423776271481, Int.ofNat 82364688469350404, Int.negSucc 50503574119184194, Int.ofNat 21279901303067620, Int.negSucc 1225053913860218, Int.negSucc 6764968846406986,
    Int.ofNat 5281478707632819, Int.negSucc 512304998916647, Int.negSucc 2325057606787599, Int.ofNat 2077632580997093, Int.negSucc 647642269398769, Int.negSucc 156721490372288, Int.ofNat 184146424934344, Int.negSucc 79125927247999,
    Int.ofNat 98147982438680, Int.negSucc 87683058595355, Int.negSucc 6881123458905, Int.ofNat 65932691746545, Int.negSucc 36785233390450, Int.negSucc 11411317187331, Int.ofNat 21944276727651, Int.negSucc 6838519926237,
    Int.negSucc 4728554270477, Int.ofNat 5549125043891, Int.negSucc 1644146812046, Int.negSucc 1506627339666, Int.ofNat 1817253877849, Int.negSucc 300206351650, Int.negSucc 713453685050, Int.ofNat 386159337278,
    Int.ofNat 82950530340, Int.negSucc 213399653903, Int.negSucc 36038051356, Int.ofNat 126064534348, Int.ofNat 76966442821, Int.negSucc 122079522784, Int.ofNat 5523440891, Int.ofNat 213241966347,
    Int.negSucc 21686714762, Int.negSucc 194180814689, Int.ofNat 37399814988, Int.ofNat 116783983861, Int.negSucc 122285048771, Int.negSucc 169733897020, Int.ofNat 86761039764, Int.ofNat 222802991132,
    Int.ofNat 78484166649, Int.negSucc 100266246258, Int.negSucc 124086423136, Int.negSucc 41910791114, Int.ofNat 25599057159, Int.ofNat 37224114525, Int.ofNat 19764280700, Int.ofNat 3463577475,
    Int.negSucc 2814051167, Int.negSucc 2946026029, Int.negSucc 1525930516, Int.negSucc 532130180, Int.negSucc 125437596, Int.negSucc 9919378, Int.ofNat 5400502, Int.ofNat 3829591,
    Int.ofNat 1253983, Int.ofNat 349294, Int.ofNat 69874, Int.ofNat 13077, Int.ofNat 1814, Int.ofNat 242, Int.ofNat 22, Int.ofNat 1,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15787940484600949, Int.negSucc 29100080936976701, Int.ofNat 22347751327393707, Int.negSucc 13227646752963443, Int.ofNat 4435861112582127, Int.ofNat 1454571786985564, Int.negSucc 3194629788381551, Int.ofNat 1621952138790422,
    Int.ofNat 872881842301575, Int.negSucc 2103094683565132, Int.ofNat 1609456966109158, Int.negSucc 483338919595078, Int.negSucc 152285554407333, Int.ofNat 177569443667778, Int.negSucc 84529507032113, Int.ofNat 115532123273472,
    Int.negSucc 126653538847197, Int.ofNat 21904655997705, Int.ofNat 78675322503862, Int.negSucc 68845219109882, Int.ofNat 1371825546020, Int.ofNat 31053557644570, Int.negSucc 17206347291617, Int.negSucc 2897706151880,
    Int.ofNat 8246239386207, Int.negSucc 3987790027004, Int.negSucc 933360084436, Int.ofNat 2845100418715, Int.negSucc 1527801016342, Int.negSucc 742721690254, Int.ofNat 1317941415560, Int.negSucc 478804694933,
    Int.negSucc 447019663341, Int.ofNat 571109780346, Int.negSucc 204471689326, Int.negSucc 227409941261, Int.ofNat 333968484516, Int.negSucc 30679259288, Int.negSucc 115108430471, Int.ofNat 196130243829,
    Int.negSucc 14958850383, Int.negSucc 190166822865, Int.ofNat 65362521437, Int.ofNat 90718293821, Int.negSucc 161766688871, Int.negSucc 127292502688, Int.ofNat 144140237623, Int.ofNat 212408280499,
    Int.ofNat 29025323090, Int.negSucc 126585429390, Int.negSucc 112042518285, Int.negSucc 20208855190, Int.ofNat 35031908046, Int.ofNat 35298785615, Int.ofNat 15095052009, Int.ofNat 773946126,
    Int.negSucc 3472943333, Int.negSucc 2695828495, Int.negSucc 1224630349, Int.negSucc 379488425, Int.negSucc 68060346, Int.negSucc 70754, Int.ofNat 6968540, Int.ofNat 2946679,
    Int.ofNat 970211, Int.ofNat 215440, Int.ofNat 44587, Int.ofNat 6671, Int.ofNat 964, Int.ofNat 97, Int.ofNat 9, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 2054909274531439, Int.ofNat 3568695650274103, Int.negSucc 2200367989045949, Int.ofNat 659139612229746, Int.ofNat 312670972200778, Int.negSucc 298598085067169, Int.negSucc 498954109190738, Int.ofNat 1358530528501067,
    Int.negSucc 1579937632209784, Int.ofNat 1058254027525495, Int.negSucc 307249814734193, Int.negSucc 124433962244244, Int.ofNat 172060534183241, Int.negSucc 127205479298872, Int.ofNat 154860731693287, Int.negSucc 153029005053697,
    Int.ofNat 35326979990891, Int.ofNat 92552390656071, Int.negSucc 101229783727080, Int.ofNat 19519353203724, Int.ofNat 38867776990873, Int.negSucc 32063326995980, Int.ofNat 2554014927137, Int.ofNat 10661312187916,
    Int.negSucc 7402985931009, Int.ofNat 937683680341, Int.ofNat 2578409883142, Int.negSucc 2510019906890, Int.ofNat 191081699394, Int.ofNat 1382519136431, Int.negSucc 858532234648, Int.negSucc 430931246982,
    Int.ofNat 698883844552, Int.negSucc 199857405609, Int.negSucc 402877616206, Int.ofNat 426009075525, Int.ofNat 135621686488, Int.negSucc 334022031815, Int.ofNat 115658607740, Int.ofNat 259540683265,
    Int.negSucc 176873777295, Int.negSucc 164575724314, Int.ofNat 140787485462, Int.ofNat 36056674472, Int.negSucc 196155704130, Int.negSucc 66778753760, Int.ofNat 196909212595, Int.ofNat 185077892867,
    Int.negSucc 27701265388, Int.negSucc 142705571429, Int.negSucc 91672024695, Int.ofNat 1232463330, Int.ofNat 41369896343, Int.ofNat 31463679886, Int.ofNat 10181320845, Int.negSucc 1566855652,
    Int.negSucc 3714116364, Int.negSucc 2348083350, Int.negSucc 929401619, Int.negSucc 239104781, Int.negSucc 32446805, Int.ofNat 8473714, Int.ofNat 5931784, Int.ofNat 2435316,
    Int.ofNat 608645, Int.ofNat 140378, Int.ofNat 22711, Int.ofNat 3561, Int.ofNat 384, Int.ofNat 40, Int.ofNat 2, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 557831915021888, Int.negSucc 1058062349660723, Int.ofNat 937508504883947, Int.negSucc 870364784565361, Int.ofNat 936995697506786, Int.negSucc 1091828624309105, Int.ofNat 1165022299603642, Int.negSucc 991769673511919,
    Int.ofNat 577378678448868, Int.negSucc 123904306630473, Int.negSucc 151262338994732, Int.ofNat 217262227679486, Int.negSucc 204854916676735, Int.ofNat 198529434203890, Int.negSucc 148638272601934, Int.ofNat 14647852789042,
    Int.ofNat 115173662675924, Int.negSucc 125793200564938, Int.ofNat 33465100094475, Int.ofNat 45958097053750, Int.negSucc 48197319276935, Int.ofNat 9923263890816, Int.ofNat 13593058735076, Int.negSucc 12264181792075,
    Int.ofNat 3397218593383, Int.ofNat 2270424786607, Int.negSucc 3730935808196, Int.ofNat 2037131794444, Int.ofNat 667787383930, Int.negSucc 1666931413924, Int.ofNat 558559345707, Int.ofNat 395273574547,
    Int.negSucc 480857416388, Int.ofNat 92892586697, Int.ofNat 146498877782, Int.negSucc 50421608734, Int.negSucc 7083961295, Int.ofNat 2170029512, Int.ofNat 123859013206, Int.ofNat 58268541671,
    Int.negSucc 175225234414, Int.negSucc 60631896841, Int.ofNat 136811575082, Int.negSucc 35713540217, Int.negSucc 196994975129, Int.ofNat 13414588612, Int.ofNat 230456716038, Int.ofNat 134601741972,
    Int.negSucc 79752387194, Int.negSucc 146645138658, Int.negSucc 65732544132, Int.ofNat 21368569311, Int.ofNat 44088716030, Int.ofNat 25788998217, Int.ofNat 5328625622, Int.negSucc 3216972879,
    Int.negSucc 3677480200, Int.negSucc 1911024991, Int.negSucc 643893787, Int.negSucc 139628877, Int.negSucc 2373106, Int.ofNat 9451568, Int.ofNat 5462924, Int.ofNat 1571590,
    Int.ofNat 408498, Int.ofNat 71747, Int.ofNat 12225, Int.ofNat 1406, Int.ofNat 160, Int.ofNat 10, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 488062837773756, Int.ofNat 961639610335106, Int.negSucc 922517366010604, Int.ofNat 863975605802340, Int.negSucc 776567256434168, Int.ofNat 633822849601631, Int.negSucc 415607810863779, Int.ofNat 144775479936034,
    Int.ofNat 105244167796976, Int.negSucc 257072021837045, Int.ofNat 293537267473014, Int.negSucc 259127033565585, Int.ofNat 193066309920963, Int.negSucc 90172965527515, Int.negSucc 45117742150435, Int.ofNat 144895836061767,
    Int.negSucc 134263848077551, Int.ofNat 33244036498970, Int.ofNat 54870871757372, Int.negSucc 62045022850228, Int.ofNat 17318561817409, Int.ofNat 16091746436828, Int.negSucc 17268319941993, Int.ofNat 5554738461908,
    Int.ofNat 2269721978591, Int.negSucc 4463964813919, Int.ofNat 3225415312002, Int.negSucc 95862589949, Int.negSucc 2300401418764, Int.ofNat 1696028387734, Int.ofNat 231447636580, Int.negSucc 1154953404519,
    Int.ofNat 670948155077, Int.ofNat 119753466333, Int.negSucc 553602839219, Int.ofNat 400820698343, Int.ofNat 186290323364, Int.negSucc 311262473054, Int.ofNat 137565215248, Int.ofNat 146851046122,
    Int.negSucc 229156243437, Int.negSucc 40901345159, Int.ofNat 151672155652, Int.negSucc 94782787946, Int.negSucc 175887079339, Int.ofNat 94516470313, Int.ofNat 240140961570, Int.ofNat 72396749948,
    Int.negSucc 126823467932, Int.negSucc 137078601233, Int.negSucc 34315653551, Int.ofNat 37545460367, Int.ofNat 42563780063, Int.ofNat 18982707666, Int.ofNat 1103941439, Int.negSucc 4313054153,
    Int.negSucc 3299067951, Int.negSucc 1442092527, Int.negSucc 414969067, Int.negSucc 55206795, Int.ofNat 8484712, Int.ofNat 10701021, Int.ofNat 3688761, Int.ofNat 1098868,
    Int.ofNat 210651, Int.ofNat 39117, Int.ofNat 4795, Int.ofNat 586, Int.ofNat 42, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 149863738051041, Int.negSucc 282933631077776, Int.ofNat 233430359550217, Int.negSucc 153585056832054, Int.ofNat 47152975213385, Int.ofNat 77081460899512, Int.negSucc 200150133871873, Int.ofNat 292541040207113,
    Int.negSucc 326460204506066, Int.ofNat 293567588815078, Int.negSucc 210087488590230, Int.ofNat 100461713873461, Int.ofNat 16672857345024, Int.negSucc 117428516810525, Int.ofNat 160211767495990, Int.negSucc 114795991537718,
    Int.ofNat 11736925409564, Int.ofNat 67998840389831, Int.negSucc 70550631264187, Int.ofNat 21201810012868, Int.ofNat 18753960188885, Int.negSucc 22446319315157, Int.ofNat 8178926220127, Int.ofNat 1889755161063,
    Int.negSucc 4517225023792, Int.ofNat 3836381397248, Int.negSucc 1329431453179, Int.negSucc 1658912441404, Int.ofNat 2258588975022, Int.negSucc 381906753504, Int.negSucc 1237199666764, Int.ofNat 852193850080,
    Int.ofNat 152744983729, Int.negSucc 627590048423, Int.ofNat 386849109068, Int.ofNat 306213758844, Int.negSucc 410200210521, Int.ofNat 11013458258, Int.ofNat 354629591457, Int.negSucc 130402223159,
    Int.negSucc 259685329537, Int.ofNat 113945639482, Int.ofNat 111044673775, Int.negSucc 173816642174, Int.negSucc 117655964277, Int.ofNat 179758472004, Int.ofNat 220240614167, Int.negSucc 6667536646,
    Int.negSucc 157296471369, Int.negSucc 111823823910, Int.negSucc 2967385317, Int.ofNat 48150658574, Int.ofNat 37472420024, Int.ofNat 11705850053, Int.negSucc 2385013713, Int.negSucc 4611772043,
    Int.negSucc 2745324378, Int.negSucc 1004116491, Int.negSucc 215340705, Int.negSucc 13188680, Int.ofNat 17320969, Int.ofNat 7785793, Int.ofNat 2729809, Int.ofNat 575419,
    Int.ofNat 116917, Int.ofNat 15290, Int.ofNat 1996, Int.ofNat 153, Int.ofNat 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 110978646317856, Int.negSucc 228090177157725, Int.ofNat 244902483251835, Int.negSucc 267602729910043, Int.ofNat 288458840664050, Int.negSucc 297037557008700, Int.ofNat 282129006251214, Int.negSucc 235494915990281,
    Int.ofNat 157723481004032, Int.negSucc 60273138081557, Int.negSucc 37342852753241, Int.ofNat 114691720269550, Int.negSucc 152260252186843, Int.ofNat 135142625318095, Int.negSucc 64766344214505, Int.negSucc 24659029110769,
    Int.ofNat 79036392062774, Int.negSucc 68222174825289, Int.ofNat 16894679978499, Int.ofNat 23116662089709, Int.negSucc 26864593082438, Int.ofNat 10390964438755, Int.ofNat 2127283207083, Int.negSucc 5198168588119,
    Int.ofNat 4709772638876, Int.negSucc 2829815101350, Int.negSucc 547171310922, Int.ofNat 2778756614084, Int.negSucc 1891122282047, Int.negSucc 515697613887, Int.ofNat 1234384035831, Int.negSucc 474118782492,
    Int.negSucc 210331156465, Int.ofNat 351288089446, Int.negSucc 104123097283, Int.negSucc 51894744317, Int.ofNat 89144907994, Int.ofNat 70928400945, Int.ofNat 37310852724, Int.negSucc 139364425395,
    Int.negSucc 102316983288, Int.ofNat 123269480728, Int.ofNat 18600243613, Int.negSucc 192552238451, Int.negSucc 21371779417, Int.ofNat 235514992797, Int.ofNat 161127597804, Int.negSucc 79719865312,
    Int.negSucc 167283690328, Int.negSucc 76813904439, Int.ofNat 26281161572, Int.ofNat 52248596169, Int.ofNat 29094249793, Int.ofNat 4726875993, Int.negSucc 4559833906, Int.negSucc 4410207225,
    Int.negSucc 2071233439, Int.negSucc 601117615, Int.negSucc 95321914, Int.ofNat 19233478, Int.ofNat 14456009, Int.ofNat 6246232, Int.ofNat 1463101, Int.ofNat 327012,
    Int.ofNat 45696, Int.ofNat 6376, Int.ofNat 512, Int.ofNat 41, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 99267537488365, Int.ofNat 195297061420010, Int.negSucc 184734125400058, Int.ofNat 165223474744848, Int.negSucc 134406634360730, Int.ofNat 91065370268997, Int.negSucc 36108969499603, Int.negSucc 25202464096038,
    Int.ofNat 83327383665203, Int.negSucc 125640641875709, Int.ofNat 140628259278439, Int.negSucc 121682418259043, Int.ofNat 70953157261803, Int.negSucc 2661611491793, Int.negSucc 56457436732484, Int.ofNat 77912893919300,
    Int.negSucc 53095757562574, Int.ofNat 5573759131896, Int.ofNat 27190506538555, Int.negSucc 27721037459932, Int.ofNat 10291816160007, Int.ofNat 3182024142073, Int.negSucc 6185879337693, Int.ofNat 5064468979662,
    Int.negSucc 3424996706015, Int.ofNat 81610137690, Int.ofNat 3168721205452, Int.negSucc 3186813226402, Int.ofNat 199401395261, Int.ofNat 1923317079955, Int.negSucc 1470570521887, Int.negSucc 254169667,
    Int.ofNat 743319112074, Int.negSucc 663844565509, Int.ofNat 182711397185, Int.ofNat 464978926025, Int.negSucc 389008110706, Int.negSucc 28517381282, Int.ofNat 271683121912, Int.negSucc 202900934570,
    Int.negSucc 138685250781, Int.ofNat 174467541021, Int.negSucc 37120965915, Int.negSucc 191303563032, Int.ofNat 76777915606, Int.ofNat 259084956936, Int.ofNat 82393104542, Int.negSucc 145876550970,
    Int.negSucc 154998498816, Int.negSucc 32439838279, Int.ofNat 48232863508, Int.ofNat 48878725690, Int.ofNat 19134975735, Int.negSucc 909442140, Int.negSucc 5713755873, Int.negSucc 3682345920,
    Int.negSucc 1385146716, Int.negSucc 318181786, Int.negSucc 2848660, Int.ofNat 22426071, Int.ofNat 13096478, Int.ofNat 3462026, Int.ofNat 857238, Int.ofNat 128267,
    Int.ofNat 19128, Int.ofNat 1610, Int.ofNat 135, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14951129397992, Int.ofNat 33258642737571, Int.negSucc 43111736371689, Int.ofNat 58513936412160, Int.negSucc 77666553097630, Int.ofNat 97434888241992, Int.negSucc 113342520901198, Int.ofNat 119947844017057,
    Int.negSucc 112117373528110, Int.ofNat 87197195065116, Int.negSucc 46917277798141, Int.negSucc 1008041561982, Int.ofNat 44044859963199, Int.negSucc 67366496646787, Int.ofNat 61646266077943, Int.negSucc 30287319167365,
    Int.negSucc 7328470833759, Int.ofNat 28650275881093, Int.negSucc 25126881359535, Int.ofNat 8713331852728, Int.ofNat 3501505940239, Int.negSucc 6268981468404, Int.ofNat 4911191442919, Int.negSucc 3598677315371,
    Int.ofNat 924870226317, Int.ofNat 2732150518453, Int.negSucc 3712341331736, Int.ofNat 941468351838, Int.ofNat 1947645169441, Int.negSucc 2040051176230, Int.ofNat 83469234448, Int.ofNat 1064006117689,
    Int.negSucc 767038351737, Int.ofNat 74954224619, Int.ofNat 605121760842, Int.negSucc 465109542166, Int.negSucc 168804941841, Int.ofNat 476685188256, Int.negSucc 85847990171, Int.negSucc 366379382792,
    Int.ofNat 108986704940, Int.ofNat 173280300608, Int.negSucc 167700234640, Int.negSucc 134453527921, Int.ofNat 194235814177, Int.ofNat 235989003950, Int.negSucc 24907837743, Int.negSucc 184392334996,
    Int.negSucc 116439560052, Int.ofNat 10104602934, Int.ofNat 59904831123, Int.ofNat 40016512292, Int.ofNat 9003763781, Int.negSucc 5037071165, Int.negSucc 5575692937, Int.negSucc 2748491342,
    Int.negSucc 817405503, Int.negSucc 94896596, Int.ofNat 24600585, Int.ofNat 24916583, Int.ofNat 7614389, Int.ofNat 2108876, Int.ofNat 338771, Int.ofNat 54019,
    Int.ofNat 4757, Int.ofNat 420, Int.ofNat 14, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 47069902588481, Int.negSucc 93850751183073, Int.ofNat 92980104729631, Int.negSucc 90296846214046, Int.ofNat 84723710043229, Int.negSucc 74325867433605, Int.ofNat 58102773573771, Int.negSucc 35373016549496,
    Int.ofNat 7914678011338, Int.ofNat 20846770983615, Int.negSucc 44752912685654, Int.ofNat 57528900679592, Int.negSucc 54170982522029, Int.ofNat 34972161300268, Int.negSucc 6847819150034, Int.negSucc 17737840395500,
    Int.ofNat 27567979731864, Int.negSucc 20924465696266, Int.ofNat 6742865404978, Int.ofNat 3549613846725, Int.negSucc 6400881579967, Int.ofNat 5692867982929, Int.negSucc 4466792470276, Int.ofNat 1879423996118,
    Int.ofNat 2274566678980, Int.negSucc 4471615786348, Int.ofNat 2235654414190, Int.ofNat 1272448862632, Int.negSucc 2438378306886, Int.ofNat 817481509615, Int.ofNat 777740705085, Int.negSucc 741084934465,
    Int.ofNat 174401261800, Int.ofNat 229081065728, Int.negSucc 227856896392, Int.ofNat 42916457600, Int.ofNat 196479312838, Int.negSucc 25575937762, Int.negSucc 207214777293, Int.negSucc 71428784000,
    Int.ofNat 148999616741, Int.ofNat 18785650091, Int.negSucc 193518109979, Int.negSucc 2832349068, Int.ofNat 259532790930, Int.ofNat 149099829884, Int.negSucc 117832350211, Int.negSucc 187013904270,
    Int.negSucc 65380882713, Int.ofNat 46367128704, Int.ofNat 60896097849, Int.ofNat 26744489874, Int.ofNat 148619897, Int.negSucc 6849308883, Int.negSucc 4750132762, Int.negSucc 1780192818,
    Int.negSucc 347618191, Int.ofNat 370899, Int.ofNat 42191948, Int.ofNat 15526359, Int.ofNat 4873796, Int.ofNat 843250, Int.ofNat 143876, Int.ofNat 13251,
    Int.ofNat 1223, Int.ofNat 43, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r3_e0_p3 : List (List Int) := [
  [
    Int.negSucc 9273629181144, Int.ofNat 17174615514850, Int.negSucc 12998523289856, Int.ofNat 6099382798254, Int.ofNat 3363972287673, Int.negSucc 14793433883792, Int.ofNat 27052484774589, Int.negSucc 38279631909990,
    Int.ofNat 45984241226244, Int.negSucc 47603569616264, Int.ofNat 41270008519390, Int.negSucc 27112886235603, Int.ofNat 7928224589976, Int.ofNat 10798611279422, Int.negSucc 22704588192406, Int.ofNat 23864061682090,
    Int.negSucc 15416552578244, Int.ofNat 3762067480636, Int.ofNat 4693097798270, Int.negSucc 7518045472005, Int.ofNat 7034679656469, Int.negSucc 5159752252649, Int.ofNat 1580910554150, Int.ofNat 2981144800065,
    Int.negSucc 5586258586550, Int.ofNat 3352762959527, Int.ofNat 1076618770165, Int.negSucc 3270277766125, Int.ofNat 1959313208665, Int.ofNat 377479623506, Int.negSucc 1238855042044, Int.ofNat 761585077688,
    Int.negSucc 119561306146, Int.negSucc 237329995480, Int.ofNat 550710945668, Int.negSucc 216429694735, Int.negSucc 250573702883, Int.ofNat 258971793975, Int.negSucc 101813888380, Int.negSucc 173731685818,
    Int.ofNat 158751831659, Int.negSucc 13253690717, Int.negSucc 177523147219, Int.ofNat 106700342928, Int.ofNat 271155153948, Int.ofNat 42445684829, Int.negSucc 191959290328, Int.negSucc 157368406132,
    Int.negSucc 4274249323, Int.ofNat 68723753260, Int.ofNat 50385732074, Int.ofNat 12604436636, Int.negSucc 5709426973, Int.negSucc 7092273385, Int.negSucc 3396372310, Int.negSucc 912746519,
    Int.negSucc 96737261, Int.ofNat 60894072, Int.ofNat 29211836, Int.ofNat 10590095, Int.ofNat 1981129, Int.ofNat 361978, Int.ofNat 34842, Int.ofNat 3353,
    Int.ofNat 121, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17505071488889, Int.ofNat 35438243009129, Int.negSucc 36480562650344, Int.ofNat 37924942845663, Int.negSucc 39046536312439, Int.ofNat 39212896661142, Int.negSucc 37324270636109, Int.ofNat 32733860651530,
    Int.negSucc 24719826359067, Int.ofNat 13809445331083, Int.negSucc 1012805220384, Int.negSucc 10979175977295, Int.ofNat 19573917145402, Int.negSucc 22016848577915, Int.ofNat 18004193888870, Int.negSucc 9265990194567,
    Int.negSucc 134914251974, Int.ofNat 6586610011331, Int.negSucc 8831173412285, Int.ofNat 7642944475993, Int.negSucc 4628609222176, Int.ofNat 117245093613, Int.ofNat 4301063809766, Int.negSucc 6042542781659,
    Int.ofNat 3351011274026, Int.ofNat 1536406336277, Int.negSucc 4061251682470, Int.ofNat 2493033539811, Int.ofNat 449405545833, Int.negSucc 1917276462685, Int.ofNat 1277204134406, Int.ofNat 35815965057,
    Int.negSucc 586489059571, Int.ofNat 780975189317, Int.negSucc 278537665341, Int.negSucc 511383950135, Int.ofNat 566531532763, Int.ofNat 52616520833, Int.negSucc 502468605718, Int.ofNat 103894279788,
    Int.ofNat 249151175711, Int.negSucc 183516077114, Int.negSucc 123617700743, Int.ofNat 248666741690, Int.ofNat 222071212171, Int.negSucc 99132277929, Int.negSucc 220125559049, Int.negSucc 89653613770,
    Int.ofNat 47176446356, Int.ofNat 72331511181, Int.ofNat 33721577502, Int.ofNat 454144135, Int.negSucc 8820522486, Int.negSucc 5736487644, Int.negSucc 2003365888, Int.negSucc 355097699,
    Int.ofNat 65881720, Int.ofNat 50274100, Int.ofNat 21646572, Int.ofNat 4399170, Int.ofNat 861533, Int.ofNat 86616, Int.ofNat 8682, Int.ofNat 323,
    Int.ofNat 10, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11626496776575, Int.negSucc 22724383498154, Int.ofNat 21424065724213, Int.negSucc 18915045238534, Int.ofNat 15372222522181, Int.negSucc 10409259021812, Int.ofNat 4373280509063, Int.ofNat 2634340830576,
    Int.negSucc 9691925100345, Int.ofNat 15873222408276, Int.negSucc 19791942572142, Int.ofNat 20340076888007, Int.negSucc 17067928808332, Int.ofNat 10451659721864, Int.negSucc 2411767143570, Int.negSucc 4873921354591,
    Int.ofNat 9150200075592, Int.negSucc 9841995256857, Int.ofNat 7379475402781, Int.negSucc 3025952328569, Int.negSucc 1808964696156, Int.ofNat 5498480611771, Int.negSucc 5955757205195, Int.ofNat 2661970005437,
    Int.ofNat 1903959098986, Int.negSucc 4234165469675, Int.ofNat 2471308351514, Int.ofNat 604658298228, Int.negSucc 2027386362033, Int.ofNat 1317923579825, Int.ofNat 248842480886, Int.negSucc 747969599825,
    Int.ofNat 528800676095, Int.negSucc 79436299622, Int.negSucc 372744482695, Int.ofNat 439077919687, Int.ofNat 90436479568, Int.negSucc 477937633997, Int.negSucc 33374752124, Int.ofNat 305692067780,
    Int.negSucc 35941612114, Int.negSucc 235984044048, Int.ofNat 85807302181, Int.ofNat 304213174555, Int.ofNat 69511468017, Int.negSucc 201516613359, Int.negSucc 184215621142, Int.negSucc 15013631022,
    Int.ofNat 79246190665, Int.ofNat 61276778579, Int.ofNat 14369135911, Int.negSucc 8091163854, Int.negSucc 8547606834, Int.negSucc 3857050684, Int.negSucc 920078880, Int.ofNat 20195523,
    Int.ofNat 77859261, Int.ofNat 41635001, Int.ofNat 9244460, Int.ofNat 1942416, Int.ofNat 203842, Int.ofNat 21256, Int.ofNat 811, Int.ofNat 26,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4468660582411, Int.negSucc 9333881500804, Int.ofNat 10363312878876, Int.negSucc 12055007232583, Int.ofNat 14086993308793, Int.negSucc 16298689825290, Int.ofNat 18134988926719, Int.negSucc 19216381918324,
    Int.ofNat 18864319330920, Int.negSucc 16748676072368, Int.ofNat 12616961826312, Int.negSucc 6829438337107, Int.ofNat 245786718648, Int.ofNat 5871872732859, Int.negSucc 9986490578822, Int.ofNat 11260960811254,
    Int.negSucc 9306391307034, Int.ofNat 5101273571569, Int.ofNat 114959328519, Int.negSucc 4597903515268, Int.ofNat 6692180341052, Int.negSucc 5667237531636, Int.ofNat 1636790870130, Int.ofNat 2511896332757,
    Int.negSucc 4318409703076, Int.ofNat 2620299519974, Int.ofNat 452031606113, Int.negSucc 1871124146263, Int.ofNat 1343630921645, Int.negSucc 53398181607, Int.negSucc 507323308017, Int.ofNat 346345952739,
    Int.negSucc 111906651572, Int.ofNat 109418286616, Int.ofNat 144425544625, Int.negSucc 230104514968, Int.negSucc 86240000972, Int.ofNat 5771716933, Int.ofNat 18267735996, Int.ofNat 85228719385,
    Int.negSucc 94232970140, Int.negSucc 98815781073, Int.ofNat 207283101132, Int.ofNat 233864291168, Int.negSucc 76327846091, Int.negSucc 243244511221, Int.negSucc 113454696433, Int.ofNat 55836654706,
    Int.ofNat 87561924244, Int.ofNat 37439764825, Int.negSucc 2221651431, Int.negSucc 11002460350, Int.negSucc 6641075454, Int.negSucc 1998974248, Int.negSucc 149307350, Int.ofNat 104801573,
    Int.ofNat 75352859, Int.ofNat 18406096, Int.ofNat 4153636, Int.ofNat 454685, Int.ofNat 49277, Int.ofNat 1925, Int.ofNat 64, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8136287435404, Int.ofNat 16252313281830, Int.negSucc 15898841804653, Int.ofNat 15387228835333, Int.negSucc 14305921393488, Int.ofNat 12776392859416, Int.negSucc 10353542769639, Int.ofNat 7269027840777,
    Int.negSucc 3267595399167, Int.negSucc 1060483624269, Int.ofNat 5519292239214, Int.negSucc 9108984290300, Int.ofNat 11295725018878, Int.negSucc 11290886412766, Int.ofNat 8989984415810, Int.negSucc 4861408354473,
    Int.negSucc 220391011086, Int.ofNat 4556853004975, Int.negSucc 7187539850483, Int.ofNat 6817589656246, Int.negSucc 3971280706873, Int.negSucc 394213806396, Int.ofNat 3895014963743, Int.negSucc 4599108606600,
    Int.ofNat 2516376007931, Int.ofNat 592184865447, Int.negSucc 2226177570033, Int.ofNat 1727979428608, Int.negSucc 467041771762, Int.negSucc 370816679099, Int.ofNat 684886798989, Int.negSucc 475576321035,
    Int.ofNat 369198201022, Int.ofNat 126625831071, Int.negSucc 694054250357, Int.ofNat 304109592516, Int.ofNat 289850948058, Int.negSucc 435662131644, Int.ofNat 19982027557, Int.ofNat 241942467374,
    Int.negSucc 159936186476, Int.negSucc 40533782697, Int.ofNat 298239178588, Int.ofNat 124864407022, Int.negSucc 223050636555, Int.negSucc 221465025368, Int.negSucc 7476761924, Int.ofNat 99389944632,
    Int.ofNat 67863782014, Int.ofNat 11763086409, Int.negSucc 11499252471, Int.negSucc 10294607237, Int.negSucc 3843391557, Int.negSucc 567060198, Int.ofNat 111730696, Int.ofNat 128276967,
    Int.ofNat 34761579, Int.ofNat 8433736, Int.ofNat 962324, Int.ofNat 108299, Int.ofNat 4325, Int.ofNat 149, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 318153761026, Int.negSucc 396534796884, Int.negSucc 232138579588, Int.ofNat 1312846394080, Int.negSucc 2747360453527, Int.ofNat 4489031525016, Int.negSucc 6400451121148, Int.ofNat 8213940250463,
    Int.negSucc 9734445431691, Int.ofNat 10450412892763, Int.negSucc 10244906804860, Int.ofNat 8607440824020, Int.negSucc 5871289919591, Int.ofNat 2006289081088, Int.ofNat 1938268842421, Int.negSucc 5379439276434,
    Int.ofNat 7125306729157, Int.negSucc 6773586444271, Int.ofNat 4314350061175, Int.negSucc 532010684793, Int.negSucc 2992752890339, Int.ofNat 4829382991481, Int.negSucc 4090548059337, Int.ofNat 1302725178623,
    Int.ofNat 1459423119520, Int.negSucc 2746154004031, Int.ofNat 1924941643410, Int.negSucc 246426004284, Int.negSucc 702578384426, Int.ofNat 1127794442167, Int.negSucc 698190363556, Int.ofNat 110270858674,
    Int.ofNat 400937795121, Int.negSucc 829058510406, Int.ofNat 357483437013, Int.ofNat 548747999874, Int.negSucc 711226635328, Int.negSucc 174584799834, Int.ofNat 536395573032, Int.negSucc 59807489607,
    Int.negSucc 294662602378, Int.ofNat 221014529282, Int.ofNat 314999543300, Int.negSucc 109840180065, Int.negSucc 293956250644, Int.negSucc 105821782424, Int.ofNat 81130454003, Int.ofNat 99120481431,
    Int.ofNat 36038124033, Int.negSucc 7656766834, Int.negSucc 14336682455, Int.negSucc 6698723989, Int.negSucc 1418569524, Int.ofNat 59799719, Int.ofNat 205233983, Int.ofNat 62339422,
    Int.ofNat 16276682, Int.ofNat 1934410, Int.ofNat 225868, Int.ofNat 9222, Int.ofNat 325, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4275366858733, Int.negSucc 8647623685176, Int.ofNat 8658687490578, Int.negSucc 8796559830247, Int.ofNat 8726678013416, Int.negSucc 8587027927831, Int.ofNat 8023298321585, Int.negSucc 7118330087089,
    Int.ofNat 5605840577536, Int.negSucc 3600447584817, Int.ofNat 1121292865872, Int.ofNat 1560699422118, Int.negSucc 3999357475757, Int.ofNat 5807910052662, Int.negSucc 6361628087702, Int.ofNat 5574391738270,
    Int.negSucc 3372798942903, Int.ofNat 405729567688, Int.ofNat 2406800659564, Int.negSucc 4215360630439, Int.ofNat 4019808364362, Int.negSucc 2345304423003, Int.negSucc 347277651843, Int.ofNat 2230753137047,
    Int.negSucc 2482350636930, Int.ofNat 1395302753919, Int.ofNat 364692900275, Int.negSucc 1057049612697, Int.ofNat 1027707480218, Int.negSucc 474984749893, Int.negSucc 236053406703, Int.ofNat 549216599328,
    Int.negSucc 516159463346, Int.ofNat 155664842321, Int.ofNat 449542471002, Int.negSucc 631767545556, Int.negSucc 242768543795, Int.ofNat 559348585052, Int.ofNat 73923755792, Int.negSucc 376855606742,
    Int.ofNat 60438491130, Int.ofNat 387455400291, Int.ofNat 60525351705, Int.negSucc 283605513074, Int.negSucc 215202748942, Int.ofNat 20514373711, Int.ofNat 119924002980, Int.ofNat 70604517635,
    Int.ofNat 3361694309, Int.negSucc 17712751844, Int.negSucc 10720550309, Int.negSucc 2946350802, Int.negSucc 115907461, Int.ofNat 308173496, Int.ofNat 106268892, Int.ofNat 29886660,
    Int.ofNat 3696371, Int.ofNat 447452, Int.ofNat 18671, Int.ofNat 674, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1782628346113, Int.ofNat 3533478290554, Int.negSucc 3166841449917, Int.ofNat 2723799638873, Int.negSucc 1922791700152, Int.ofNat 1034190484241, Int.ofNat 193887350212, Int.negSucc 1440563358916,
    Int.ofNat 2851567535958, Int.negSucc 4044500647832, Int.ofNat 4992326497501, Int.negSucc 5360323597763, Int.ofNat 4993065970444, Int.negSucc 3905026125409, Int.ofNat 2001348363306, Int.ofNat 44144918644,
    Int.negSucc 2176325838244, Int.ofNat 3286995873781, Int.negSucc 3529416830904, Int.ofNat 2364326770647, Int.negSucc 579303693265, Int.negSucc 1129904069737, Int.ofNat 2111352083592, Int.negSucc 1648356979356,
    Int.ofNat 655333973077, Int.ofNat 502442840389, Int.negSucc 897872648906, Int.ofNat 575006414752, Int.negSucc 178678234709, Int.negSucc 114717587391, Int.ofNat 331402558406, Int.negSucc 201867200814,
    Int.ofNat 83128996944, Int.ofNat 12206658275, Int.negSucc 369402158945, Int.ofNat 16467324108, Int.ofNat 284484013664, Int.ofNat 39887811074, Int.negSucc 196718925183, Int.negSucc 48385623594,
    Int.ofNat 273879163688, Int.ofNat 209445657436, Int.negSucc 163163300675, Int.negSucc 296680337888, Int.negSucc 84980692249, Int.ofNat 116451197155, Int.ofNat 112233555395, Int.ofNat 24160869961,
    Int.negSucc 18784752955, Int.negSucc 15875707454, Int.negSucc 5423711978, Int.negSucc 508723751, Int.ofNat 433348632, Int.ofNat 172376689, Int.ofNat 52255413, Int.ofNat 6719682,
    Int.ofNat 842680, Int.ofNat 35931, Int.ofNat 1326, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 1647125958280, Int.ofNat 3302310401488, Int.negSucc 3521042169520, Int.ofNat 3719592643205, Int.negSucc 4095657684496, Int.ofNat 4334956822667, Int.negSucc 4671021083029, Int.ofNat 4670386574640,
    Int.negSucc 4643597475042, Int.ofNat 4055844081459, Int.negSucc 3359247556155, Int.ofNat 2030718682709, Int.negSucc 718827749034, Int.negSucc 914683292744, Int.ofNat 2118252555154, Int.negSucc 2983161073507,
    Int.ofNat 3046335350590, Int.negSucc 2342530591161, Int.ofNat 1165177160199, Int.ofNat 318872642730, Int.negSucc 1272828676545, Int.ofNat 1683291704380, Int.negSucc 1271215243244, Int.ofNat 464022420941,
    Int.ofNat 179969056227, Int.negSucc 538828063481, Int.ofNat 541500105967, Int.negSucc 313976695712, Int.ofNat 318404221667, Int.ofNat 66614164457, Int.negSucc 368544612070, Int.ofNat 343037574642,
    Int.negSucc 340933085864, Int.negSucc 275771262492, Int.ofNat 508804598084, Int.negSucc 75277209951, Int.negSucc 258150765829, Int.ofNat 176918748330, Int.ofNat 18231110023, Int.negSucc 12173212020,
    Int.ofNat 252287229986, Int.ofNat 57979396455, Int.negSucc 310283193318, Int.negSucc 224539109882, Int.ofNat 76723643531, Int.ofNat 154453210362, Int.ofNat 56197503839, Int.negSucc 15561250013,
    Int.negSucc 21864830623, Int.negSucc 9102623114, Int.negSucc 1234138611, Int.ofNat 568758412, Int.ofNat 266336281, Int.ofNat 87070701, Int.ofNat 11630009, Int.ofNat 1509845,
    Int.ofNat 65783, Int.ofNat 2481, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1939086144935, Int.negSucc 3948076874478, Int.ofNat 3752865423306, Int.negSucc 3672626001675, Int.ofNat 3304229818575, Int.negSucc 2985118394376, Int.ofNat 2359301174896, Int.negSucc 1709939358369,
    Int.ofNat 801252970728, Int.ofNat 144353926952, Int.negSucc 1157515746142, Int.ofNat 2092933307398, Int.negSucc 2749075507892, Int.ofNat 3115422744929, Int.negSucc 2891720525516, Int.ofNat 2288131477279,
    Int.negSucc 1193814221018, Int.negSucc 4211618115, Int.ofNat 1053664092038, Int.negSucc 1746264317437, Int.ofNat 1723278538787, Int.negSucc 1312170834994, Int.ofNat 499404509443, Int.ofNat 301353674450,
    Int.negSucc 697405361478, Int.ofNat 1049946697066, Int.negSucc 705564378932, Int.ofNat 358365654952, Int.ofNat 240188535314, Int.negSucc 910347112773, Int.ofNat 680809901554, Int.negSucc 206559998034,
    Int.negSucc 529549750934, Int.ofNat 881988487139, Int.negSucc 230307706356, Int.negSucc 702678492378, Int.ofNat 550562936595, Int.ofNat 278655856923, Int.negSucc 374927272351, Int.ofNat 146977997707,
    Int.ofNat 333279787596, Int.negSucc 233666092386, Int.negSucc 375852150149, Int.negSucc 4195488316, Int.ofNat 189017747536, Int.ofNat 98936023160, Int.negSucc 6196184774, Int.negSucc 28111794044,
    Int.negSucc 14140782914, Int.negSucc 2411467496, Int.ofNat 693178354, Int.ofNat 392392323, Int.ofNat 138361019, Int.ofNat 19175644, Int.ofNat 2575436, Int.ofNat 114653,
    Int.ofNat 4420, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 253211837060, Int.negSucc 507065738408, Int.ofNat 709790541517, Int.negSucc 906212224623, Int.ofNat 1290207849643, Int.negSucc 1638502146626, Int.ofNat 2122633348194, Int.negSucc 2506452725064,
    Int.ofNat 2906111391727, Int.negSucc 3108931480896, Int.ofNat 3137875844873, Int.negSucc 2900721665974, Int.ofNat 2311412032386, Int.negSucc 1542858406879, Int.ofNat 421984707995, Int.ofNat 539477768620,
    Int.negSucc 1566183784804, Int.ofNat 2013286238491, Int.negSucc 2124919958650, Int.ofNat 1649922165047, Int.negSucc 722602442886, Int.negSucc 113570128713, Int.ofNat 1116299855200, Int.negSucc 1298941377549,
    Int.ofNat 1297866630444, Int.negSucc 649129682218, Int.negSucc 287091357506, Int.ofNat 837465051906, Int.negSucc 1219673885406, Int.ofNat 644509641778, Int.ofNat 365310965343, Int.negSucc 952149333694,
    Int.ofNat 828857366538, Int.negSucc 39004675656, Int.negSucc 1032153433177, Int.ofNat 723125337364, Int.ofNat 619754827434, Int.negSucc 680736566511, Int.negSucc 75636805550, Int.ofNat 595919057885,
    Int.negSucc 76292598932, Int.negSucc 512327609961, Int.negSucc 120357990466, Int.ofNat 208622283886, Int.ofNat 149435051878, Int.ofNat 10333183712, Int.negSucc 33852626787, Int.negSucc 20523664840,
    Int.negSucc 4133206153, Int.ofNat 778160100, Int.ofNat 551852280, Int.ofNat 209817480, Int.ofNat 30137622, Int.ofNat 4184874, Int.ofNat 190353, Int.ofNat 7501,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1529396221861, Int.ofNat 2969319894214, Int.negSucc 3055816831649, Int.ofNat 2939267677162, Int.negSucc 2989111674697, Int.ofNat 2767775745231, Int.negSucc 2696443438505, Int.ofNat 2261784082806,
    Int.negSucc 1967127311521, Int.ofNat 1245924702665, Int.negSucc 690450777520, Int.negSucc 235275963284, Int.ofNat 907757716463, Int.negSucc 1694448057675, Int.ofNat 2119436291479, Int.negSucc 2251367065119,
    Int.ofNat 2057974751428, Int.negSucc 1279820216403, Int.ofNat 540237380396, Int.ofNat 633674336440, Int.negSucc 1218509637042, Int.ofNat 1684577259719, Int.negSucc 1426983743866, Int.ofNat 675487962681,
    Int.ofNat 130463150151, Int.negSucc 1069136409669, Int.ofNat 1273035636339, Int.negSucc 881087026761, Int.ofNat 87114930899, Int.ofNat 910873047695, Int.negSucc 1165108224857, Int.ofNat 362582238113,
    Int.ofNat 387960251566, Int.negSucc 1038403328893, Int.ofNat 603744651702, Int.ofNat 864766094473, Int.negSucc 819911197168, Int.negSucc 321915688795, Int.ofNat 783921047406, Int.ofNat 119390167544,
    Int.negSucc 612371489926, Int.negSucc 254444713080, Int.ofNat 209848971163, Int.ofNat 202610401821, Int.ofNat 33581108761, Int.negSucc 38319829905, Int.negSucc 28005181319, Int.negSucc 6426983862,
    Int.ofNat 793724334, Int.ofNat 741704508, Int.ofNat 303817912, Int.ofNat 45173103, Int.ofNat 6481313, Int.ofNat 301224, Int.ofNat 12134, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 261294780262, Int.negSucc 606233848396, Int.ofNat 391615866990, Int.negSucc 333053630644, Int.negSucc 1269900989, Int.ofNat 209823304782, Int.negSucc 631300194356, Int.ofNat 966131834906,
    Int.negSucc 1382100404468, Int.ofNat 1746006874263, Int.negSucc 1974419131926, Int.ofNat 2178596693012, Int.negSucc 1988813512632, Int.ofNat 1826191395392, Int.negSucc 1112885714462, Int.ofNat 557497930738,
    Int.ofNat 407737621469, Int.negSucc 1009742756990, Int.ofNat 1549328390698, Int.negSucc 1626775152389, Int.ofNat 1201048710140, Int.negSucc 577998795274, Int.negSucc 386605796261, Int.ofNat 1025176150204,
    Int.negSucc 1253447358631, Int.ofNat 1023113260532, Int.negSucc 118483526209, Int.negSucc 644132963286, Int.ofNat 1009936652802, Int.negSucc 927590985328, Int.negSucc 203044752763, Int.ofNat 775724442760,
    Int.negSucc 723080970244, Int.ofNat 255777504448, Int.ofNat 888629199083, Int.negSucc 751137476893, Int.negSucc 483326233956, Int.ofNat 860106247213, Int.ofNat 292268728200, Int.negSucc 665933433119,
    Int.negSucc 381396214946, Int.ofNat 194933417526, Int.ofNat 252163046160, Int.ofNat 61293774001, Int.negSucc 40969869527, Int.negSucc 36090959641, Int.negSucc 9220446431, Int.ofNat 717088476,
    Int.ofNat 953807523, Int.ofNat 420300282, Int.ofNat 64603980, Int.ofNat 9571969, Int.ofNat 454566, Int.ofNat 18721, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 886821132036, Int.negSucc 1676367846045, Int.ofNat 1805304181386, Int.negSucc 1723490276439, Int.ofNat 1866296307222, Int.negSucc 1752629870993, Int.ofNat 1854106619403, Int.negSucc 1636923256686,
    Int.ofNat 1610604176095, Int.negSucc 1221101514708, Int.ofNat 986344264423, Int.negSucc 423094621423, Int.negSucc 12920673620, Int.ofNat 598532915653, Int.negSucc 1051186460728, Int.ofNat 1342170843946,
    Int.negSucc 1475653691696, Int.ofNat 1192372770042, Int.negSucc 787976737454, Int.ofNat 84911297371, Int.ofNat 584610440165, Int.negSucc 985819615093, Int.ofNat 1212669038661, Int.negSucc 740801017729,
    Int.ofNat 207045656818, Int.ofNat 492265700780, Int.negSucc 1022281089668, Int.ofNat 653482938005, Int.negSucc 341113617452, Int.negSucc 532746990773, Int.ofNat 882606937033, Int.negSucc 282614501191,
    Int.negSucc 149837224019, Int.ofNat 696206790086, Int.negSucc 509628978062, Int.negSucc 494303945101, Int.ofNat 818415340911, Int.ofNat 386628251948, Int.negSucc 675012619417, Int.negSucc 475156038008,
    Int.ofNat 171274314404, Int.ofNat 291884218894, Int.ofNat 89594770161, Int.negSucc 41666325552, Int.negSucc 44079038549, Int.negSucc 12322468956, Int.ofNat 542084972, Int.ofNat 1175032788,
    Int.ofNat 555757354, Int.ofNat 88189848, Int.ofNat 13485905, Int.ofNat 654443, Int.ofNat 27562, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 324366486433, Int.ofNat 658527476117, Int.negSucc 584177512887, Int.ofNat 518603957125, Int.negSucc 383330846183, Int.ofNat 227375240007, Int.negSucc 37241935937, Int.negSucc 211032282681,
    Int.ofNat 427274679498, Int.negSucc 726192697764, Int.ofNat 895276386236, Int.negSucc 1131391100700, Int.ofNat 1139169960137, Int.negSucc 1143453191333, Int.ofNat 904449181475, Int.negSucc 563235846271,
    Int.ofNat 157256634666, Int.ofNat 405558443868, Int.negSucc 660216924807, Int.ofNat 1025594409312, Int.negSucc 801101475802, Int.ofNat 582794223289, Int.negSucc 52539042806, Int.negSucc 539106312556,
    Int.ofNat 619317391569, Int.negSucc 817916139186, Int.ofNat 168088475986, Int.ofNat 242744116747, Int.negSucc 526040801169, Int.ofNat 655581876436, Int.ofNat 53275904919, Int.negSucc 431793196380,
    Int.ofNat 408374824955, Int.negSucc 183748697171, Int.negSucc 365098120683, Int.ofNat 677853818812, Int.ofNat 374707056620, Int.negSucc 648557661558, Int.negSucc 516144758397, Int.ofNat 148628938460,
    Int.ofNat 316904719095, Int.ofNat 113744765002, Int.negSucc 40732948369, Int.negSucc 51156400486, Int.negSucc 15432429645, Int.ofNat 285735014, Int.ofNat 1388520982, Int.ofNat 702698184,
    Int.ofNat 114949117, Int.ofNat 18132512, Int.ofNat 899260, Int.ofNat 38735, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 385581811818, Int.ofNat 716362791913, Int.negSucc 795614806177, Int.ofNat 767764312969, Int.negSucc 853379090476, Int.ofNat 841545941405, Int.negSucc 895360850656, Int.ofNat 875963724178,
    Int.negSucc 838980092490, Int.ofNat 782065806492, Int.negSucc 590800209363, Int.ofNat 481285137069, Int.negSucc 115223329716, Int.negSucc 11182397906, Int.ofNat 460010205899, Int.negSucc 498517355068,
    Int.ofNat 799217711041, Int.negSucc 642051870039, Int.ofNat 550056891171, Int.negSucc 255950848248, Int.negSucc 204015379073, Int.ofNat 320246625039, Int.negSucc 709281869016, Int.ofNat 388697062177,
    Int.negSucc 269184983891, Int.negSucc 140852522751, Int.ofNat 505361158964, Int.negSucc 327802023854, Int.ofNat 244735093371, Int.ofNat 182262612941, Int.negSucc 487142327815, Int.ofNat 172673076126,
    Int.ofNat 122185166878, Int.negSucc 170871493912, Int.ofNat 471866331605, Int.ofNat 267047541989, Int.negSucc 595631523016, Int.negSucc 496778848942, Int.ofNat 135138839872, Int.ofNat 324519006816,
    Int.ofNat 129297542453, Int.negSucc 38837680384, Int.negSucc 56532212788, Int.negSucc 18182125095, Int.negSucc 11430205, Int.ofNat 1575892415, Int.ofNat 849892047, Int.ofNat 143101868,
    Int.ofNat 23273946, Int.ofNat 1179729, Int.ofNat 51987, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r3_e0_p5 : List (List Int) := [
  [
    Int.ofNat 239713429782, Int.negSucc 323698444203, Int.ofNat 456186794429, Int.negSucc 265732200260, Int.ofNat 380295202528, Int.negSucc 141596718009, Int.ofNat 238164362694, Int.ofNat 53558607558,
    Int.ofNat 24752439900, Int.ofNat 297668700411, Int.negSucc 229935908529, Int.ofNat 513968906285, Int.negSucc 437277279806, Int.ofNat 568160015623, Int.negSucc 465701522241, Int.ofNat 338930750992,
    Int.negSucc 236114259546, Int.negSucc 125484827539, Int.ofNat 134270090626, Int.negSucc 495418139624, Int.ofNat 320738945871, Int.negSucc 366788663362, Int.ofNat 107034485741, Int.ofNat 177594019577,
    Int.negSucc 216866425322, Int.ofNat 386657117851, Int.negSucc 137767256283, Int.negSucc 113297805782, Int.ofNat 162309865877, Int.negSucc 329785614249, Int.ofNat 69143197538, Int.ofNat 322975994980,
    Int.negSucc 6276826281, Int.ofNat 239958301992, Int.ofNat 106231702810, Int.negSucc 521415457554, Int.negSucc 423198313090, Int.ofNat 134019638248, Int.ofNat 314435846288, Int.ofNat 133291810827,
    Int.negSucc 36743056603, Int.negSucc 59576845619, Int.negSucc 20204082361, Int.negSucc 292914986, Int.ofNat 1719955509, Int.ofNat 983552826, Int.ofNat 170192502, Int.ofNat 28525209,
    Int.ofNat 1478037, Int.ofNat 66650, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 158932848766, Int.negSucc 183398894799, Int.ofNat 328957787369, Int.negSucc 216765553399, Int.ofNat 356309024033, Int.negSucc 274016364587, Int.ofNat 380773532988, Int.negSucc 332544312386,
    Int.ofNat 368591263967, Int.negSucc 354171894661, Int.ofNat 278276385681, Int.negSucc 293990760438, Int.ofNat 86896339705, Int.negSucc 130989419202, Int.negSucc 163919677670, Int.ofNat 86180245390,
    Int.negSucc 338370787787, Int.ofNat 225323589722, Int.negSucc 271953844674, Int.ofNat 159297321520, Int.ofNat 32609824836, Int.negSucc 61694749411, Int.ofNat 263908539332, Int.negSucc 178275257734,
    Int.ofNat 85694783082, Int.negSucc 38393005425, Int.negSucc 250407451492, Int.ofNat 117105510379, Int.negSucc 68385000421, Int.ofNat 76899917180, Int.ofNat 376951165547, Int.ofNat 65072395142,
    Int.ofNat 22511222053, Int.negSucc 52132009669, Int.negSucc 428151750039, Int.negSucc 312870299574, Int.ofNat 142480404264, Int.ofNat 288543157312, Int.ofNat 125070803464, Int.negSucc 35023463510,
    Int.negSucc 59933907546, Int.negSucc 21209551598, Int.negSucc 500310775, Int.ofNat 1807303145, Int.ofNat 1089362953, Int.ofNat 193407099, Int.ofNat 33390677, Int.ofNat 1768865,
    Int.ofNat 81647, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 121882363301, Int.ofNat 135568475413, Int.negSucc 238743872838, Int.ofNat 115124284702, Int.negSucc 220205477500, Int.ofNat 70846912495, Int.negSucc 179156039353, Int.negSucc 36254139,
    Int.negSucc 106327020844, Int.negSucc 91212540302, Int.negSucc 2680936930, Int.negSucc 176598415366, Int.ofNat 107228850443, Int.negSucc 207634361909, Int.ofNat 171170117923, Int.negSucc 137303074788,
    Int.ofNat 134712545484, Int.ofNat 20933904903, Int.ofNat 697357815, Int.ofNat 145331557664, Int.negSucc 129142128284, Int.ofNat 80870428409, Int.negSucc 123676682376, Int.negSucc 130090760250,
    Int.ofNat 12775283940, Int.negSucc 157059449860, Int.ofNat 119258878868, Int.ofNat 158385426991, Int.ofNat 113584979507, Int.ofNat 295253595494, Int.ofNat 37081265321, Int.negSucc 144515535511,
    Int.negSucc 161611476102, Int.negSucc 319387612349, Int.negSucc 189179180200, Int.ofNat 153324665742, Int.ofNat 250393479784, Int.ofNat 106441658539, Int.negSucc 33869363199, Int.negSucc 57580464363,
    Int.negSucc 21053939131, Int.negSucc 589582701, Int.ofNat 1830234529, Int.ofNat 1154953831, Int.ofNat 210039869, Int.ofNat 37336080, Int.ofNat 2022506, Int.ofNat 95587,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 39766735343, Int.ofNat 16914490928, Int.negSucc 82994817658, Int.ofNat 32778117003, Int.negSucc 91680159035, Int.ofNat 62281244607, Int.negSucc 100088411173, Int.ofNat 98815840040,
    Int.negSucc 98539724790, Int.ofNat 128507843474, Int.negSucc 75413311804, Int.ofNat 130296471949, Int.negSucc 25484128204, Int.ofNat 84561404990, Int.ofNat 35710962874, Int.negSucc 7300596800,
    Int.ofNat 63922650935, Int.negSucc 103799574792, Int.ofNat 12066018169, Int.negSucc 134112961127, Int.negSucc 98084670767, Int.negSucc 57593710044, Int.negSucc 129678085517, Int.ofNat 74578404773,
    Int.ofNat 40871258784, Int.ofNat 150711770242, Int.ofNat 253492195540, Int.ofNat 106048957985, Int.ofNat 133093725864, Int.negSucc 47319053638, Int.negSucc 237092686062, Int.negSucc 200383997623,
    Int.negSucc 203643987392, Int.negSucc 74965797143, Int.ofNat 158350202435, Int.ofNat 204587021457, Int.ofNat 81126638217, Int.negSucc 33059573256, Int.negSucc 52824411199, Int.negSucc 19769783332,
    Int.negSucc 543915319, Int.ofNat 1787657148, Int.ofNat 1172259493, Int.ofNat 218005926, Int.ofNat 39883021, Int.ofNat 2209677, Int.ofNat 106966, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 52031733514, Int.negSucc 11189172783, Int.ofNat 103102596265, Int.negSucc 8446322959, Int.ofNat 98475044085, Int.negSucc 2837922708, Int.ofNat 85257965986, Int.ofNat 4908159113,
    Int.ofNat 56831520208, Int.ofNat 11335678431, Int.ofNat 8796638080, Int.ofNat 8494839589, Int.negSucc 54125411182, Int.negSucc 14402418860, Int.negSucc 111199473110, Int.negSucc 60718645621,
    Int.negSucc 127470822257, Int.negSucc 107373197412, Int.negSucc 74071684781, Int.negSucc 96523909336, Int.ofNat 37749404729, Int.ofNat 21244295389, Int.ofNat 141099229608, Int.ofNat 186564349776,
    Int.ofNat 151105133516, Int.ofNat 202681718844, Int.ofNat 37208316899, Int.negSucc 35378855412, Int.negSucc 128486518310, Int.negSucc 250349999423, Int.negSucc 174387946620, Int.negSucc 94370744583,
    Int.ofNat 12938910554, Int.ofNat 151854311015, Int.ofNat 156128497331, Int.ofNat 53714265676, Int.negSucc 32104239243, Int.negSucc 46242711883, Int.negSucc 17557208598, Int.negSucc 378395683,
    Int.ofNat 1684906874, Int.ofNat 1139130793, Int.ofNat 216267691, Int.ofNat 40703473, Int.ofNat 2307009, Int.ofNat 114429, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13791586758, Int.negSucc 24943618173, Int.negSucc 29991018133, Int.negSucc 34659337324, Int.negSucc 37483337964, Int.negSucc 53616941031, Int.negSucc 50664634811, Int.negSucc 79577892060,
    Int.negSucc 69660451658, Int.negSucc 106291525300, Int.negSucc 92162422013, Int.negSucc 121566465333, Int.negSucc 110067320117, Int.negSucc 108527381244, Int.negSucc 106379037481, Int.negSucc 53706346839,
    Int.negSucc 58419725463, Int.ofNat 37741798712, Int.ofNat 43227046172, Int.ofNat 129090931800, Int.ofNat 160692684124, Int.ofNat 160309503931, Int.ofNat 196029242033, Int.ofNat 88937996335,
    Int.ofNat 65994865783, Int.negSucc 56840494623, Int.negSucc 148632779272, Int.negSucc 163631326676, Int.negSucc 200376132343, Int.negSucc 109073857854, Int.negSucc 5945513436, Int.ofNat 66714886189,
    Int.ofNat 132670998514, Int.ofNat 109770684877, Int.ofNat 28481240814, Int.negSucc 30484373990, Int.negSucc 38576225202, Int.negSucc 14735410846, Int.negSucc 134844595, Int.ofNat 1532661402,
    Int.ofNat 1059768464, Int.ofNat 205055335, Int.ofNat 39688696, Int.ofNat 2301808, Int.ofNat 117030, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 57145910265, Int.negSucc 121409358930, Int.negSucc 114391472502, Int.negSucc 122219353953, Int.negSucc 113443916923, Int.negSucc 121874539712, Int.negSucc 107686181871, Int.negSucc 116147357839,
    Int.negSucc 91103227722, Int.negSucc 98375015890, Int.negSucc 56934582886, Int.negSucc 60485262317, Int.negSucc 1607573035, Int.ofNat 2953778016, Int.ofNat 68759800952, Int.ofNat 86117793718,
    Int.ofNat 132400864668, Int.ofNat 161198041242, Int.ofNat 154132815507, Int.ofNat 177731471144, Int.ofNat 103976405897, Int.ofNat 92366040155, Int.negSucc 10713871158, Int.negSucc 69157304371,
    Int.negSucc 124550294907, Int.negSucc 180583407773, Int.negSucc 143319899344, Int.negSucc 117738280205, Int.negSucc 35520789627, Int.ofNat 51751254874, Int.ofNat 87577886893, Int.ofNat 104059868645,
    Int.ofNat 69381553721, Int.ofNat 8463991939, Int.negSucc 27877678033, Int.negSucc 30604370575, Int.negSucc 11670757223, Int.ofNat 131120995, Int.ofNat 1345249010, Int.ofNat 943856147,
    Int.ofNat 185817073, Int.ofNat 36972747, Int.ofNat 2194751, Int.ofNat 114429, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25086389109, Int.negSucc 25352237779, Int.negSucc 45277653712, Int.negSucc 15928626444, Int.negSucc 30046450406, Int.ofNat 3546973201, Int.negSucc 3237869826, Int.ofNat 33418039713,
    Int.ofNat 35761822401, Int.ofNat 71845792543, Int.ofNat 84440904600, Int.ofNat 112191268063, Int.ofNat 133694391376, Int.ofNat 141004961369, Int.ofNat 165149849295, Int.ofNat 139546528717,
    Int.ofNat 153739214981, Int.ofNat 92338774260, Int.ofNat 81491049286, Int.ofNat 2790120700, Int.negSucc 37462221180, Int.negSucc 93461501486, Int.negSucc 139973272061, Int.negSucc 136724022178,
    Int.negSucc 143819725047, Int.negSucc 86606879644, Int.negSucc 35222855896, Int.ofNat 22055898915, Int.ofNat 76891595289, Int.ofNat 83327819860, Int.ofNat 71862305890, Int.ofNat 37442300920,
    Int.negSucc 4976365368, Int.negSucc 24279396994, Int.negSucc 23025396420, Int.negSucc 8702972786, Int.ofNat 365917282, Int.ofNat 1138676266, Int.ofNat 804638088, Int.ofNat 160914023,
    Int.ofNat 32903594, Int.ofNat 1999747, Int.ofNat 106966, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 52968154642, Int.ofNat 109480898291, Int.ofNat 108836947095, Int.ofNat 116962521756, Int.ofNat 116705551486, Int.ofNat 130143535088, Int.ofNat 126809449283, Int.ofNat 144887876616,
    Int.ofNat 134010438655, Int.ofNat 153952662175, Int.ofNat 130624264076, Int.ofNat 147019077787, Int.ofNat 107781889954, Int.ofNat 113144036138, Int.ofNat 59543481263, Int.ofNat 47274079506,
    Int.negSucc 10218142987, Int.negSucc 39868002870, Int.negSucc 81594022345, Int.negSucc 115272739590, Int.negSucc 120944801770, Int.negSucc 133938807276, Int.negSucc 99490970559, Int.negSucc 74246103771,
    Int.negSucc 23425362889, Int.ofNat 23903678030, Int.ofNat 52648796953, Int.ofNat 75554256950, Int.ofNat 64642957164, Int.ofNat 42040423789, Int.ofNat 14816157919, Int.negSucc 12057585219,
    Int.negSucc 19985330886, Int.negSucc 16365287383, Int.negSucc 6088921715, Int.ofNat 531213768, Int.ofNat 928663492, Int.ofNat 656463051, Int.ofNat 133147752, Int.ofNat 27970376,
    Int.ofNat 1740985, Int.ofNat 95587, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 66655403070, Int.ofNat 111064485101, Int.ofNat 131536762291, Int.ofNat 106955153579, Int.ofNat 125240890445, Int.ofNat 97186038144, Int.ofNat 111690131414, Int.ofNat 79073422646,
    Int.ofNat 87129546341, Int.ofNat 49886473007, Int.ofNat 48496681529, Int.ofNat 8903660658, Int.negSucc 3565667334, Int.negSucc 39703063025, Int.negSucc 60970672230, Int.negSucc 84490341518,
    Int.negSucc 106236698708, Int.negSucc 107820694008, Int.negSucc 116897121917, Int.negSucc 93681386108, Int.negSucc 79651610374, Int.negSucc 41645730778, Int.negSucc 8702239936, Int.ofNat 22724687590,
    Int.ofNat 51502337300, Int.ofNat 57829627079, Int.ofNat 58399454763, Int.ofNat 41540347127, Int.ofNat 18739653443, Int.ofNat 871048345, Int.negSucc 14093842226, Int.negSucc 15467723581,
    Int.negSucc 10930590453, Int.negSucc 3975310975, Int.ofNat 610672852, Int.ofNat 728931599, Int.ofNat 512415212, Int.ofNat 105250044, Int.ofNat 22707657, Int.ofNat 1448044,
    Int.ofNat 81647, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4384833752, Int.ofNat 20691960135, Int.ofNat 5107394497, Int.ofNat 12422346392, Int.negSucc 5818825646, Int.negSucc 4026480867, Int.negSucc 23559672473, Int.negSucc 27850756771,
    Int.negSucc 46520105369, Int.negSucc 56398401154, Int.negSucc 70933421223, Int.negSucc 83939589986, Int.negSucc 90163313142, Int.negSucc 101336820482, Int.negSucc 95425417663, Int.negSucc 98162227837,
    Int.negSucc 79129447813, Int.negSucc 68396034027, Int.negSucc 40820141742, Int.negSucc 18128130457, Int.ofNat 7468466686, Int.ofNat 31188211959, Int.ofNat 43059723824, Int.ofNat 52623117865,
    Int.ofNat 46597854723, Int.ofNat 36280826734, Int.ofNat 21069302129, Int.ofNat 3504455553, Int.negSucc 6084211623, Int.negSucc 12866058076, Int.negSucc 11212527957, Int.negSucc 6809089273,
    Int.negSucc 2401148658, Int.ofNat 609244665, Int.ofNat 549940863, Int.ofNat 382555748, Int.ofNat 79461075, Int.ofNat 17602312, Int.ofNat 1150403, Int.ofNat 66650,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 36189474220, Int.negSucc 72076604881, Int.negSucc 74232792057, Int.negSucc 74984363063, Int.negSucc 79186665220, Int.negSucc 79687870224, Int.negSucc 85348015992, Int.negSucc 83886538430,
    Int.negSucc 89452840406, Int.negSucc 84146532497, Int.negSucc 87123195491, Int.negSucc 76475601869, Int.negSucc 73985588585, Int.negSucc 57822788372, Int.negSucc 47993569210, Int.negSucc 28499021412,
    Int.negSucc 12436708584, Int.ofNat 5535236889, Int.ofNat 22459545327, Int.ofNat 32884719702, Int.ofNat 42577367125, Int.ofNat 41833149752, Int.ofNat 38881623996, Int.ofNat 29345221744,
    Int.ofNat 16961630009, Int.ofNat 6616696610, Int.negSucc 4385679944, Int.negSucc 8206135352, Int.negSucc 10069696936, Int.negSucc 7586329277, Int.negSucc 3910344467, Int.negSucc 1322141162,
    Int.ofNat 546815943, Int.ofNat 398223770, Int.ofNat 273060534, Int.ofNat 57280022, Int.ofNat 13024852, Int.ofNat 872757, Int.ofNat 51987, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 34155306882, Int.negSucc 72018195329, Int.negSucc 67330300594, Int.negSucc 69966867481, Int.negSucc 64034997011, Int.negSucc 65090919419, Int.negSucc 57474902735, Int.negSucc 56106807334,
    Int.negSucc 46482001898, Int.negSucc 41822166905, Int.negSucc 30376530214, Int.negSucc 22115704260, Int.negSucc 9953224598, Int.ofNat 916896088, Int.ofNat 11625402284, Int.ofNat 22343737073,
    Int.ofNat 28840870086, Int.ofNat 35410458657, Int.ofNat 35673212188, Int.ofNat 34898845125, Int.ofNat 29330446237, Int.ofNat 21604234148, Int.ofNat 13700320486, Int.ofNat 3982093568,
    Int.negSucc 1472086837, Int.negSucc 6944610588, Int.negSucc 7562080468, Int.negSucc 6974656683, Int.negSucc 4772191672, Int.negSucc 2029410521, Int.negSucc 645050604, Int.ofNat 449519500,
    Int.ofNat 276361805, Int.ofNat 186258565, Int.ofNat 39411069, Int.ofNat 9196895, Int.ofNat 632095, Int.ofNat 38735, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10896805788, Int.negSucc 20102032263, Int.negSucc 20128863553, Int.negSucc 16942671928, Int.negSucc 15158021548, Int.negSucc 10699940059, Int.negSucc 7062030695, Int.negSucc 1718698778,
    Int.ofNat 3519836047, Int.ofNat 9063038247, Int.ofNat 15118818653, Int.ofNat 19820107229, Int.ofNat 25251697318, Int.ofNat 27867202248, Int.ofNat 30799247997, Int.ofNat 30345868666,
    Int.ofNat 29233545956, Int.ofNat 25665616383, Int.ofNat 20430559364, Int.ofNat 15106401722, Int.ofNat 7855743608, Int.ofNat 3170278932, Int.negSucc 2593965894, Int.negSucc 4628418631,
    Int.negSucc 6449327474, Int.negSucc 5763272474, Int.negSucc 4320991240, Int.negSucc 2776532128, Int.negSucc 914275803, Int.negSucc 260697520, Int.ofNat 341934742, Int.ofNat 183536458,
    Int.ofNat 121349764, Int.ofNat 25871706, Int.ofNat 6194566, Int.ofNat 436884, Int.ofNat 27562, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7691093780, Int.ofNat 15899596916, Int.ofNat 16177360090, Int.ofNat 17486758398, Int.ofNat 18381577329, Int.ofNat 20270813241, Int.ofNat 21435236224, Int.ofNat 23448031130,
    Int.ofNat 24386629306, Int.ofNat 25826497520, Int.ofNat 25972587626, Int.ofNat 26021680676, Int.ofNat 24909968568, Int.ofNat 22925190675, Int.ofNat 20448076276, Int.ofNat 16394910172,
    Int.ofNat 13024939139, Int.ofNat 7814677474, Int.ofNat 4574982493, Int.negSucc 87106071, Int.negSucc 2076719769, Int.negSucc 4562453436, Int.negSucc 4817673166, Int.negSucc 4739148613,
    Int.negSucc 3833796833, Int.negSucc 2391022246, Int.negSucc 1482475795, Int.negSucc 321039085, Int.negSucc 68233408, Int.ofNat 242184066, Int.ofNat 116472384, Int.ofNat 75469106,
    Int.ofNat 16196600, Int.ofNat 3978259, Int.ofNat 288050, Int.ofNat 18721, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9388865119, Int.ofNat 19665467753, Int.ofNat 18814270565, Int.ofNat 19806233154, Int.ofNat 18800295058, Int.ofNat 19844072097, Int.ofNat 18390889311, Int.ofNat 19340228248,
    Int.ofNat 17109930379, Int.ofNat 17780284592, Int.ofNat 14528264901, Int.ofNat 14784540860, Int.ofNat 10525083782, Int.ofNat 10381419816, Int.ofNat 5544904044, Int.ofNat 5220207746,
    Int.ofNat 657624725, Int.ofNat 512152344, Int.negSucc 2787249552, Int.negSucc 2459820108, Int.negSucc 3901668031, Int.negSucc 3117092186, Int.negSucc 2942595310, Int.negSucc 2070392814,
    Int.negSucc 1227137459, Int.negSucc 697197617, Int.negSucc 92028593, Int.ofNat 1566971, Int.ofNat 149190447, Int.ofNat 68336764, Int.ofNat 44048852, Int.ofNat 9607745,
    Int.ofNat 2430433, Int.ofNat 181087, Int.ofNat 12134, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_4_r3_e0_M : List (List Int) := c2_LHB_4_r3_e0_p0 ++ c2_LHB_4_r3_e0_p1 ++ c2_LHB_4_r3_e0_p2 ++ c2_LHB_4_r3_e0_p3 ++ c2_LHB_4_r3_e0_p4 ++ c2_LHB_4_r3_e0_p5 ++ c2_LHB_4_r3_e0_p6
private def c2_LHB_4_r3_e0 : List (List Int) × Nat := (c2_LHB_4_r3_e0_M, 51153918741360026)
private def c2_LHB_4_r3 : List (List (List Int) × Nat) := [c2_LHB_4_r3_e0]

private def c2_LHB_4_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x3b9c8c905dff5574c663 0xde6ae0b32d89dc15c876 true 0x7ced0c314eb2fa3c77149a90ad7f2558feabf7611b5639fba03765208ac29d7932200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbc1fe04a57670535d835f962bcaf6710903e976da967b18a1a4ed4169aba95c7bac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b185f998f860e7a7904f5f1240bc62fb2e9617d91fc31b95155ed405790c8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005169edc9d9d5023929ebf44920cb505eed0bc2e7bf04e9fdb06869dec090f79aea350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001675e63d4d3b7fdb35257b2d8fd195481b8a7d124c475151e5fe216669f668890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1ddb244f6a6b95fd98d4d19f477ab5cac0a356f72a71e89abe970726abc658ae300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000748107821a54e5ec9934f4fa2ee73de4c257d71eea267d2302c908972d27b7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a536684bb882e21ad5e132919421ff5eb0c8e0c6d27b028be4b3e329b60edce1b1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7af69fe0455cab710702a69195bdb57beb1d00c78d294d48c77fd0a287d9c1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006446dc7ab74ac2bbc5ef77bf8de06fe62367d7598b304b355a7490de2a57a5d01d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebeb769362041f68ef29724b1ae87e91d4ba6983b975b827d88fa702bf21c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000278ac2103e11b0994e4eddd2aa0c4b16afaf9af0b9f079a8b8b9a6da517a1eab3b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e6fdc483f7bd16c4219ecc3f52f0f9c1e89fc88d650c6f6616bf6eda8f4654000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abd8ca48b5a7612708c95da38e2f32742579e8ba9eeb49a6238be8500a0e7e8f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037aecb742c44172d8efc7428e96d9e49c162ac80920bf52cf1080435c5753e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000217ea2c416b9548dfd8fcbed67207a59535e310ff12a646bfbd973af7db744540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eefbbfcf1f0016ef264a8ac1332cd5b7a3f9307670e061ca2701bead059ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d34ed1b5d5ffcafdda93064b73e1ecf4f12bdb90cf95e3b2d82a439508ba9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dcc02bd1a3e4c61110c84b19a028b369c83ea3ad601f04d2e361973b9880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000866f9ba8186b2a487757f7c3e7227168f768f7311e89caf5c508f18fef6fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006741b5f8dc2c6e3e251d1d39524ab40df1a7544b5ff3f4893da803bdc9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3af6b4c5bb51f1fe16290eb401a0347aa13c9d9b612b4d6a691ada76c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aed16ca88e06932202e7e39821a42fa3e71ce0e9d5bbd95ab2f26db8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba7d8c134d57f724ac67f425e13dc142daa3f58005e39869dd29585a7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e19c09f4feac775152095cde486633317f51b68676e74f34082ff54800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000977b190e3fabdbb401d382b55a5fe31c56686b66be3dce199aa53bd2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e03c57a8bab4aad9351e209dfc07ae15a79d9d879f67c863d9fba2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060bee090685a32bc3cd389f7efca29fadd00bed465c5272b225e4d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acbb678eae15d54efd734844057a636f6470f6d0cb6d1e3911aa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030a9dc3abfe6f349acb5291ef7bd293a683eb74398fe3844d4b52800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006767c208b72aa5b8cc576954a3bfed74e4fca7f9aab5b3e1e42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013412ee385df775e0a1931ebfcd525e76e948661c7d22037600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030121183ebc98b8646935e0241ab32ec335dc825db04dbd40c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f79683223dee1ae8c1b45f9a1b1c2b6674ada9ebb9ff0d5f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001146f1d3b2e7bedbe908824446ccc3ecae1ef2c1226d27f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016ff96d0f25c7d898065c84f9737801227b34449248c1f9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c2b33ec7248e6c08add9864aa0367a8e17a5cd200fe580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000441aee40983e0a1087bc0fd36018ed2caa6438c9d0e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe1039c85f1095abded147729056922bfa11e4fbd440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000986e4332fef7b58b3dd1d5bd0ae82b93f1b11f74db200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000274fcade9960551f682bb984104a7e92a36acd4090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc09b4c67a42953c745ae3b1b9eeed8f2a5cd5b580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000464ed950aacc9254d8f37bfa511540ea99461780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a438468f0fb76e4198aa4f8812ef631e6be70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057714ec2c4b71fcce089a8ba0d7b324b393f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f186fbe0bcc56a34f2b73a5cff8401626c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047999d49129c7b2ec55ce936f6a470d624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d3e2d301d6c49121c8100fe89df6d304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000238df3d08c3c3985e97a1f8d4e3122c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025739d5c730e37ea778e2d3d0d7a1d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009612c3591dc60039a3c90ff97f1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000558e62cb492db446bee628a10e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a01cc9dafcbcdb6c41f9559000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000394fed6d074a1adc68628d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec2294c778f2ebe66036 0x3efd80979adc9ed1b2d201b39ed41e8bb52db2da999b53cc8e87d6a9310d5258c26400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002987cb4025c404d9112cd94997f4ec2a74772e88042ccbaa387de0ac6c6ff550ddea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059bbcfca98de42e93f0ae286cb139ec3785803458dbc279cdfec1693338e39200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e6777c731a1ef2b4fc36143e3e6c1c95dd8e0237498344e520c92d27663e4b38e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b5f40e2b34d5d6942a00bc9bb69fa77c52cb1d4b2ab44dd61092eed1f9ff3f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afc8a69f7610580bfdd5171803efd51df0e21f2200c66d712b848a0c61750997b540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4f6109f0b518aabefc86f20ed00fa0c8ac28acd7a5237abaeee471afd592900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088785b34362ad1fbc647fdfd842b6eb8764edda1d12b6310773973fed961f2cbeda0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb65a6e3fd0e83004653882bc83bb816a58e4c7af45cad4ba1f91b9bdab4fc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000422e3d6986eae07d1ff8ecb1b191df6c5ffada07ccdbdcf4ff4262f34b3c17469e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c26ffd303a184477ffe87632bfb2fddf20082f1f0139363cb59b044779be873000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001587791f3894e4c475837737c545731685795c422afc55068b4e181c0ac2ba461c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005da437b6ca85f4ce7fbf5d24d8aa11dc72798948e47979da00644624c51b2980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004eeb178dd728a2f1cd0a658c38b30cd128e89ab60fa2dab8d71efa6be87d0e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e24c7f4d6944b89ec80ec8212f0354ac9bb2e7f84372fda2d169a679db2d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2eca6be8305b3772434f7bff400b2710f27a97f8d8a9036829dc051641019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ce354e282a0617b30d9f50b01484afea72d88f8ea7c29db8768bb35b2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a596440383e7a786c03246581fa7c24a0b0c00918acb81c63818c780c0bb20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d6c3cabb7f75062fb344866db351b22a0f7a4dc08c813e3115a56b14860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000282103c41dd7ab4fe21c303b77e291fcfedf9dfa1a9930836cdf8c6f59aa800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c6bdfdbf945214913ee284183ad6ccdaa96b223aa3ec2a72c1e094c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f350c2c8dc9f5c6d65e534cfc85bae0d101b991478879147553d43d0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033531cda58928995c84b90b6a5319c1bafdadf3924a2f1484179901e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b4f8c3243ee0d6beef358b1241c9d17a8fde3465a26067c3cec4ef1fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a11805a99e39256e8e7cc0371caf0ab58a65615f89e334b6e312dac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f2ec22ab69ec2ab24dca35d97dfb6e005c4d97293c89bbf9ee1dcc50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032c807b1e0ea33ea34ab9e04c9b81fa2098296abe7c8063cc10613000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ac6df15d81e48b663cb5f6ba4f0ed4f0616273b2dca48ae60f7a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000227af19d478222485a77191fd428d507bf9c26984643d002360e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e32039a941ddabcc5d7a75a96ea8e25c99633c17c1611f9109000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123204f38153c6b40bfdc69701a06ff9b974aca7929d73abbe7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c38fb2e382cf23bf07b48a477ec2422b1632b9f05401de92e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007717f5bf786bc90829e9b64f09c6ad610598fe8e1735d63f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c18d8def47fb740338d350e1c67828ea13dac988427333be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025872843eda5619b62ec71ba13e03fa66ab5914cb8d159200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028f058b86cde32f284138291668a122e50055aae5fe46580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090323832b2632ff6d938d77ee1dd0bae64881c57f36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069a668b5361401dadf17dd069d6e689f0b5ced633088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f8b282985e75079b6ccabcf814662edc3caba0e4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbeb75c1fc09e028910ebcc6f10faeab64746786f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036de19885b05dcd86957c92fd16cf4ae3f5c3bde000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e9445c6c2db04bb81bf89dfd92a937f2104f28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000524aee9834672fdf6ba1204e43d812e58ab66000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a6cc6de69788881f2c704edc41d54b7e1e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053bad172ff9437e9cf85274ab23c65e633e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8dffb1c19168a5b2c633e3dfc13153700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003612335a9fdbf2ad0e90e936194b6d33e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a055da3da9b5b606a552969da6cad90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013fd07b6c178764da4998d8688554e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fcd9e79a2fd9c5e5fdbf57bc7bbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038e79a484fb2656bc505f67a0a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015b3626ff9aeae004396a80170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003660935102f415124d65a5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8e5f26d2e7c6dc92d6a 0x8cfb394b2149644b61aba10c426a188af1216e46bc9eb95198b0bd708f9c7d99efe0e0fccd8d443689da496a6ea9dd4f92cf0985516 0x419def25ace2dcd50f78c258655f31b5848b8ed81707edd1ecf8e43b2c0673c4a363f4c91471847967cd86ae74617abfaf7cda92fb6,
  BSMonomPM.mk 56 0x42f75d8785d4b016c9fe 0xb84c7a79c437b09b67f2 true 0x27d204d8004747e30c0f6eaef1f23016324d8e8ff4eaf9140fcd6fce134528e7c38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029fe74f4216bf094b5de91f8402b1c4174ea43a591be8a6e093040216cb0556d68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019cf3c07428d03ed3bf70a1c0e983b9c9bdcef5d4e2684fec7df3a3e74c9452debc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bcb167aa7601fbc5fec281e12b8d23e888481d4a3ddb73d87878f99fd9d80fb4bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d322afe01882960951e39cb94dcca34e63a34fdcf05f901b4a64323905b473a08c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054e01f7181626dc73dbbfff6cad35e5e67f98ee06f0d68b0161a94b2be15b8b6b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006974c23e69b5268c7b7bf5b654ac84a09a2174c6c57d1174222dc84026e2706b8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000765bbb49fbf6ba57c7ab75f793eeb39db4c7a312025c31f15b5d009eff4e269f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050659a41730a1cff0c78b3454dc2db8af087276f6af02466d9131bf859dc59acae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c149f306284fbcc78142704c417fc17cd6b85cdb06b7e7ed4be1814b1e84a29f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002646611e7e5c2e9346fdae2f03e0a25134fd3608e1a7dc47e4233e894ac8c85360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb68d15ef9e8df09835e3da25f59cfeb509dc975fbd8f677628d61bed733c4470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c389de18e0d52812f9832bc56aa671d9f01d95afe6d5029c5a93917ea0ff3e740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8d384553c95e17b3b24997599f1d0565a84aa2d6985aff73a9c9517fee7293800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bf8812d8432b9a45fb5ea47150145ee4a90e1f24b139e3e5d4ced3f356f00200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354e8942fdc3883a2ae64df76639ddcdc9592c61f4766e9e9e501bcd0b1e9fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073624706ad92c859d80a9f57212306303dc63e99645466b0c1dfa64b1a48840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e343e716926b7516ddbe5993cb1723f4c587d1a9fb9ff044639c721cb7e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e29c0a0983114e2add365f3fa2c1b9ec7540d93f4b029f4ca4b46f9a1b1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b47e3e7a9660ee14d1bb92c76f8db2c8a155a95cb1b966a67c36e52119600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000153a0b3f140206911129721e65acbbb58f465f964a9e9e7775f1a64ad670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad3d72fc5c91094b709789f9b1d2aeb7e398e6b954f87dbb7415d52eba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a37b2b5c11cf543f9df1ac9e3809ce03a1dae83f05787286e09e53f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f55b6402a57d4946e2fb8ac04a80d1e92a89e902f2dee11dde6758548000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001666815bc1b51635c0b964decb86a45422ded82e5de0eda0eae3793d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c79237821290f3f319cb92b7331152b3295295f736caaaa25d7b8e280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001016f4c8d2253d97d5bfa88f7a6f11bb153f6ab4a877c74a615f4420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143e38ecbaec819b08ca648cb5cfefe7ef9f7fa93758ed1f80be1df000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000930c3dfea5e27903936dc4f25dfd78613c6a29dea54d6b9618b4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b49c12b89e2ae9f5e93d27d6f792d4afc29d85d8d77bf46a375e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000431f5d1d9c846272295e982341c09bbbd104cb6d2f9fcc22636000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ef146ed922e9810e518ec2afb203b1dbc86132614ba5028f3e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018908b31bf1c28fda973a40bd70ded21b8fe7bc5975365721c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af105d1df85c13945037868a3fae9f6ea8769c1097f6273180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073749613c9caf8d3bc6d1e6540883141aca98e5920f25280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007203de3b58eaf769ac9e38794ea42719ef40c8a6e3e611200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b2a29fe1c9d37b239591c03e3a394bb68f67049c211780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171a342699079d19b378e911d0e74f2bc24fded208b64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051483cf9db56248a3037c368828aabed2320e5f535c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000386d5c9f2789222376a63c9dba5614b2c63c7fcce69000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be3c74e86a7c100af5c85e756247cfcb8b625e2bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006571966f8d59a1afe5e8c421057ab50967e7606d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152cdd670129b4fe1ca06e391e6e8c5ba2bb5c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081fb6b48429860072d3e120649ea1a43b03b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b84c44bc4a03e306a432cb184ba01909bed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000717b7dc5c1371fa824aad52dec9fbf15d38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018929f6ee6c512329170a82c9a98706594000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f44b106dccf3e2243671aa18be4e22ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd49ed769bc1731b57c9ce64cc3dd680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146684ab756562430ab15d04dd941800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004470fde9d98e57978f78b2cf0b280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033bd8f969b3e9088eefd78ae6f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008af4894a9064cc3f95bd0c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002df56e2baafe217d270273000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000927c0276139205de8705 0x4fa409b0008e8fc6181edd5de3e4602c649b1d1fe9d5f2281f9adf9c268a51cf8700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000531cc9ef5559e75de2aadf716ecff22d5edcaa84466dceac11bd436dca9ce647f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009dce84f93082c78d42c1e60aa260f7746888b03a7ebfa2330f379ea2724af7708b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a82bc988998a2fa2f75c1b718252c0e64a9699543957599d4f623739817367ad04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032287b90d6eb0e08e4e8c924d4cdb18df061de5ba1f3b139a0979a7450a30165146000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036942b8dc9f0601d1f0e500bed08a610709bbf51ebff08b39e1e09017a52885b12c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061faef4503684e65f8bae2d3053659a9f7f33e750a8cc7d4aeefa26635f52ae96c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cd861d399228b3229af04587518e552adea7aeec13ab595b827b6a91493ccee24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006238c8f2fcfbdaf65633367308881076ee2ea00db6c1fa426c81343027cfbedc2f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f5dfc51be307ea0f66713a52dfffcc5b537818b6f3bc1674aec0fbe88317fead8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a88a5ebfe02b39e51faa891462c4e128e71fc85a974fa27a7358e267f2c57c6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043b629e51e6803c30e154ded21526858c4b9aa666b54bbcb8d83b2c58b522a1e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a8255d3ffbc7d7232fa27e399533e5d15e07bf04ed1be221e667c70e22091120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab96a33ec3c7628b0afca6feaf0c3a15772b5937235a78fdafa0f6c32bd8beb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060a49566d63154218720ed0af10a80f2b524578e793158d4a3f2ca15d79172880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000742187e4a0faa19a9d702e50fb6ad1f549d3bc2a7c07a4d978008967de3f1dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000127d965ac2ea48e983f2b3b91d2f04574279ad7960e6b59466d67007f1f176900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000169b66cebf13fca6e77052dc1396d8e1ae43a79792eda07fbfacd81d608859400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029dc30c9f118935533f8bedcc5e38ae47454d267d5d2242442c0f3f79ac5e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033f9bd3cdccf82fc63368c40d8833849cafe49f4f8f6bc3c165e4d432aa7a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047aa93a5bfc9680f085f23d4b4ccd098c1da4bde9b06d3b43787d3b795b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a1fedc3e5058ab142d531c530326d8b5cfdda8be96b35d29d55b870b8500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e5f6cfbd824bb400da7ecb97e05381176500431df8902caef83f4be5f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077bb073807db5f6e7a85e83a07e596e815e98b430fa4e23596be5da8580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060d3e9ab24b4ccbc97c7489635080e2c648d878f5d1bffce030ddbe10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b3c1b6e4cf07d4e23b203807be0b906c630015903b74e63cf028c2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e2c5f1a952981137add94661626c9b16084918056e3e59a397879d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063002fc5b3bde6f51e416bcf5e2afabda176fa3f9f9fe9ac455fa010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032097e918ca722565e40be474b3f4b25704c9a6cbe45ab9c756e74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e53e35058d53ed2e0591f0288a46f3ee115136ffc1e20e8fcf93000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019897a7a1454ce1f90a9d2f3d95aad8947f5bee23011653dab3700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec781258c58514e30a8c29195ad4167df951e9544c437538098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6f35201906a3d7168d2542e96461e58806dd8e77f05bf550f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be561fd156fad20f6727082ccfb8738431dfa7737b011c2e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036bd9ad9bc6f0a98e59f6216a54cf348fd012df8b5a9484f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003940b87dedd4dede5c9ca67521d7a24a23ecd36ae3fa3f680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e662f152a57a9465f6bdaab29c9d052d256a4a2c76213c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d46fea198732605e85b34a10bd7377f4e1f678c5172fb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000306518b4caf41248ed30d5f8dd53f54be3e1dda0835c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025744740d78a1392d6b1d3a2aa936ce7ac5370cf08c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008068bc0303759169d19056d8ac1d28991129825e06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec0835bddda67b72d9bcc61a12257d5c006effa640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001074921c94219579e31a19cd271f4ea1d721ed24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007816caa28a62ebb8067991bc4fc2f9bb2844d7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019310e77a11418459710240cb10b228301c9ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fdc8be56a360c7e8720b93d0402316c953e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b61163fce05b04d5efc383fe706e3f6f3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a151b9129c82b3049ed11fc062861b6380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013aa0a5a92eae7cdde4b359fa33545fd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026c9885eb1115e9401b505a042632d080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086418c9c168f1c67033d9b05603b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090046b710c8c594dcc3fe2649770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c24872efca4307d7dd419c8b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7c47cbfd1d35dea4ccdeb300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc0928bf192b52da1ce3aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b031582a5fb3d40980e2 0x2c2fda140d5f33f43109d454a3b37dca6ab7ce82b0959cc739c6e638fe19c652206b4e6294b3a6d525a1782b9d1d81abf216ff0d35 0x5f90e5583e20c6d1c8080dc52fbcbbb019011805320194a35c8b25af9205fb2ec60886b40d53ba5af7b9c604e109c5715108c8b78c,
  BSMonomPM.mk 56 0x37cd0f091ec06a8c3f7d 0x9088d774f87795a1262e true 0x13b3023b38a6bcf2e1fd8441f6b11adb7e53cc470beabc42aee9583d9fb72f1ce29a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ceafb3f48b1ee93be68978807933910a2f5a7a242d612ba0829ca3e850a078134d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007951fbb02e507987109071bba9c4c0c4f49c3eb52fde318d73295d6fa2e107000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000271c5b2989833f93f548dd2015714963615c5cc56946536b837e773c88cd6d11eb24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007cc3f17dab701c599a08600b0efb56f5cf22ae36e9b6bb0533c246f1f607758000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000361c958a17ff46bb9d716a2f8d3adae301c985207d522f2ed5d6aecca249e1e010c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212bbb84baf5632100a7d2b8fa995c7e60132f57ae7f2ccc76161abda855879000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029cd68de7349eb1915a4878fdce29fce5ca7d316c4ee77d1108d38d32d8521ad6a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c9b542cc136032d918c60aea3758e80765f95439b3641cfaa32fa0c4bf8afc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142cf6e975d8626a5e1e9db88acca281dce6aac5811b684cbf68bf87a6656ede270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b63f81281c5b6ba20d2c92dcf1982d783fed0b4f8bdd48099a11c82c76c4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068894abc88d1a28e06a9991b4b8aeb9b492ef680feda0e16fac3c79080bab108c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002354b815bddcefcb8d160b6c5ae6be0e94698ad4878b080211e504077c420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d89dc793b713fe7dac5e1a6b95d1cd1a703270d5a866410ba22dc25137840c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dcba57c909ea63a3297f1be0c4dde5f2c709500d2fbf43251f216959198a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f7956156b921151a0b589b5f6f5a8a444136c54694542c841855aab6604e1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ba322c3d507bebf9f50e3c1194eaef80e7c2eb8b816fcd95a9825b961f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e62eca3818be8ce72d1f5bc8a2140c905c355bf2d595fa21312d59d87b5e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b92b4050c2583622fd13a6df4c3653bd6beebeb81649f241889cc6a3f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bfce274218d5bdb96815e392469f4b8b8fea853e25524a40ceae9ea6668800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a8358fd450eef1e7372b7cce1fcb87b45bdad6f71f858c3ea2db52890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0e98f613029ddd1a6c9e8d821f35f28acf29139ef94f2354015eb7b980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002db2ee6453dddd3976cf0544c8e2f56155d8a086bdbc927450aa53cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdc0350154cce5241b81ef70267f8b5fc302608f13e9bd5e24d2cd2ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c173fe7b1a39bb2dcb7e54c9afb2c2cb5225887829a4b287d6105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093c13e5bd94d3d33c7dc8bb42b7c32cf40655a2e97f517d5fb3e0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cd771b90812af2b15c5aefb3c5ca1046ea2479cbcce5e4ab578b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000538e31a61cb4108c6f65f5ffca9a66dfcf07110e7735a2b71d202800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fafd8463e12d6f2909d5578c92f5e349ac2e4fd2f7997cee82800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025373e5af49339f69e9735b349e09ce4b6d1005a88b227005be60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cfb5eaedac626dca3d9bfdb4d44f9ba9744913328ffcb7fc2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d050295e67e2fc513ac1399ba1d53861b2ed62c897d5a7db2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da181484796a33521657a68f8e3ca6fce47a7f7ed971cf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038e6a6447c834cc06bd22bdfaf86dc906085fc2f38fe2c8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004eea2b7d1dd04561be613ffaa3e2ac43cff9d6b6b4bdee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0539c536ce0d70aaada24242ead84564396f938b02b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015be123bf44a09a8874c6a0fcaec4a33f50f11963f7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001efe54e5f2a21a567a94333ca339c771fb4d63b7b65c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047d8452fe0c5cd9f0239d6ce0d70f83c95fb3d79c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bd201cea95d93bc03ef37310c1f6dd0c43f2294f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adf93480e5a8a4941e057fc257cff2b2299558b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005440f0f6ab262ee36075ee842b1a253a02ea5ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b0b140eff52e15d282f8af06fc724082a546000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053a991f8127a1df1a97b80cc11b4383fa00500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015cd6a93269ca7d18b677aef317d0b32495000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037d3d5ca989aeda15db69915bdc8c66abc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102cd05a7c908285a4dff8be20efc33700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001750da8a3fd1e1d442905e2ae9a92188000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e709bc7aa344e5bcd9d2123fe40a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005708112a8194c202f2c915acf44400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000167bf78a6831b9663310e91a87c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000954febf3fcfc2fb783695f0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150a1dbb007bd60458f40760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084415a4f19587a864d26 0x272d302b5383a87897c58f49cd405ac1321a2911c39f244cb20fd5d415dfcdc7fda800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e84f1cd9236ed712949620cd7395b1ff7c9841532e79402ac3a8801731770786880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b269a63f459e6538c5da607e57a7588bcd85554d4b27f68904891aee5f5ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019419de52ec8e7bf704392c0739440dc2e89f76ba32f454301f1afccf32b86e3cc1b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000269111ca2587ae3074e5ab8ab53b970f722f990706e90df9c8345582a6e2e0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031f4393c8ba4ca361c07f6857a3a1cf3d591e47a50108660154b49bb6504d9c7ef600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123fc6efda362ff0c76cdfd89bafe985ede8e83caa99308f3d3be97469c756c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032bb0fbb52d7292c22d43aba92d5f165fffb842283b4f05b6c721fac5d0a46817aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030fb8df9e9992b33d81f86473174a2d7cbb6761a63d95cf8903a03478f4455a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea4662a7bd49f174f0e79ff072603abc7f90da31516e7b61c15e924342d8e7dc94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004042ee84fdc13b1577a04ec0d1495ea515ad6c648b329c78252b0f997c0dca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c06e579ac2464d87e7365da2730038ab944b0482bdc88b6801b660247020a5f74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000307b7d893b1af7ee18c650c291bf1c05d1e386f6b4cd579b077881f547715400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034095cc669879bba37eceffa2163c4f18c9a98f43a28d486f4ea96ca391c22628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000172eee8d3aad1c898d7c34a5e0fcfe57b6c85aca55aed4ebd98004e8bf08200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a19920f4f23a08d313bded63cbee98a6234408a877c99467093015dee57d7430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077d2af7e7823dfaae9e464288ebf18b261392e3356001f255caa940290280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017305f512c5db55be159f9c810cc10be3b0593ecbcdf23ebf1cd479aab7e8b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b545820eb4933f067e13b9c996bbded19d203aced783bbdfe312089d740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000283ad08fa62fcb20db7933310d84c644fcc1955eccb9696ace6f8a5499a0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048ae812eb06d660ffc92adf43c060ca242457f013408ab4f340caa8fe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003596e4bd297881b8627ab010c1b7da284ed6b18f8e65052f1e3c8212ed30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009021e64aef89ac8834840d1bdf6dee7dd9ccbd5d815bec53e8c47ec800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003772f72447b91cb1cdec43cddc1861b1d5f642605e8f32f53566b96b510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8ada3b61fac3eeb39d13727579b3a9d8c2b0f45b1026ec9d8148f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ceaaa1815ff48506dd41ddc3d770ece71de72ef99db95272dea45a7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9c98124107db343418e29ac9682f1d204effaaaeaf9a604ffe4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9e1ec1b153a79b6ca92ebba686fb6b45443f43b88eb653076eb500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000de6bf26e216347dbb80b828ed4d5a576a46fb09ff71b22d5c0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e5d5a5d21dc5f93b2072e902312fa00e83abb5f03951c88c826d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099839268d8cec2c909d9c0ce851fdf1bd2c33791709fd01f42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ac60ed9b34ef86ecde1b01189ddd3e63cac298fa4e48ad39fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000521d4cc3a097b1bec1a79996ce5df8e40a042883ed4c906f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c165d6213ad152172967b3b4680f8b9d2567945a32dfcbf680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021e88ccb211c9fdd70c453a173628fdd480cca1e30577040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c1b869d0036bc037a3a7927ba7c635916541beabbabbc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab93349a50e312582c15dd3c89f3e7a047c47b8275720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013fca4ebdcf7cf198d02e3577adb3df5771981a4e5605000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029060958fb819c4d8386b97a08775754d13c14e570800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb58abc695c12e929c1c76fa4e97eb72d0793c71e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000746e5f57612df8ceeec38f545c8fcf00606a3a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049fc7a6cbf946c01dbab9c73349aaf2c286321dd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eea836c61702844a8fed6d3bb58fa334b7eff200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057ef83c22859ff7685bc429dcfdc27cb3d16b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015432fed17ca52881e042966c956b2a9432780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048179c3070cfe07f292f39704a067999c1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013f981702244b2dbd3a0a254b4281e899400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000267a40f77acd89ffad0fdbfa357dcb7960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6b75e48da1653418fb98bf9d01ddc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3a644abc46e705cd7aeaa75590d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037af07d94b2355f74371847f2e8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffbcc43f719c6d0e883cc3cb3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c490752e2cb589d0ceba9070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f6fa4b2383250b8df61636000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ef37f96350e407493ca 0x14842719c87c7ee1682783eab4b09107a62e0d41b8120c76e7d9903d6788b6581bcfbc6d9ce838413aaa171559e9599e47041436a0c 0x2c2ef30dfef45fb8b8a2ce56891c1cde50b84c685af2d3672b562828049d9df2ce49b2d66fa5d51888704fbb3010ef5710144501a30,
  BSMonomPM.mk 56 0x2f2783fa0690113ab37f 0x70d15e46da219c4c21bb true 0x16383019944e8aefa0469804e92ce8aaab892484bd5d85a745578b1524ad89301ed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c93700047614512d2d77c32b44b6868fe20b7ba7a9769e7a8bd5f55e684fa38ee08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000864204967077b043eacda846a0d7a95d283f4d1494ee22cffeb4adabce853ebb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e59653731b662f6ebe687e66a91443cc9586866b644eb35d75d4d7e3f2b4a2518fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d620e213390181c3ca02e5e0a4d76b74b62dd9412a39594389dd355a4f0504500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c65a3fa34e3be5ad05c47c97a4afc59b4ea48fdb1c1933eb3f7ebc277bab560a6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b660eac4a29e5e54f41aa3f33d9bfaf95df5e3ab9fc29fe342d725f070b65e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd93388723679a9cf59b10b96124cbaae7038fba0c9bc62b7353266878aa8a19598000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5e08c67b6eb54df1955f858cbf5ca60305e1a087b4c9ab3ce3ca08faa944f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000116d3d587e4fd31945752b61395a281a4be104b7d24bce06d8c1c358c3bc108ce38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000164e22a4026032045b852a4df76d51a1bd2e775a048e7ecc1c6abdd646a62eb90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d6be51544135b8bf553c9be354fea90f2fdbfab8d994523697508a27c2a6649500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b555ced90e20a18d31e04d15dc0317c20649880dc78203e6fb41fcc425cb7740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d9390f968bd64c4ce5d5580c6988704fab171a50e420da8c1a56214558d19e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dabfb8e06e67a8469d4abfdfaf327a9095692e1db42abd761593014e9a9f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bc7e4943b418610c6ded1861e39dd7efe17f55609db8c908286a62547f1ab80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebc1e9b762266acaa37eacc9afea7e41880b7b5bae71c3fb7efaceecae11c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2805e2d368714b4c94e57599e70dec79804be62edc247d12cfc87432d3340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028f41fa6d8f0b00a791de378b969615f612a7d8a0de6daf50ecb37e85916000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016cadff7da1cc50dcbf3b0a74202fd32654681ebbaab70f65331485ae2df200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054d8ab8883cc0a33653894f0d8420fdc38e6d4c630f42d9c0b1729d39d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e4ee9e875381b1303ca5bfac3918a37689448324d9f1ad0268388afa7d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000856e81f1f7226ecc47b6505803d271b1a82cfb270d732699d8e18aa5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f4b46e9d6da6e71c86ad9acc9d903d4d026c1e81c4acab2ecafa7d202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a15df5575165d484f28e9766cdce1a648d6bcd0a29e2b3427c98b070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001949cfc51b28511614cbc9806139abe186a31535216813ec6c40f4ea8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097662660a2c52909c531b8122c5c1faf2afb35401914ce7278c0840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101199ccdc79cc6aeb72f8450bc665f92920dec23f5896a04ac91f30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ec58e81657110ac2907db45578e88e25804b583df95fe87c3af800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080b12b77225b4304af17c0a1fa4bc1dbb145170fb760c24b197c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f512739909a7a9ce085bb3ad29755934a22afbe960276cf6300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032b192dce37f85c715472524e87489594cdf1f465db3318c6550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c3b7521df342c8ad77702acb6746d4948ace90572490d4e6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa77e5d9a2f963b2cd9884d7bdb80264e481cc2824122bbe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c550d8185c92de782862cb4745fc88a93ccba866fb562e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c37641f4c31f3ee0b029df199ad1629b6338c814b338e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000299e7f42b46b1b375fb264dcdef92477106423eea656b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b27d1d303d40ebaa579b9ed556067563fdb3379142150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000868314d4316a722acc861efb621588956080d9b16c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191e8b90ae6e49ba2874993c7feb9e1827388fe1c92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001436bd9c55c686bc3abca5bc5bd3cdfef428dea6b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2623d9dfa87e955c7b5d24ba41aa4b5dddaf0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000232b727ae40c501146ef16d10058785fa9cafdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033570be0100897f7e04f54880b1d38d153d2f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a98053de03b29822ba81a82892bb5b35a680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bbc0de4e0fd9aee463ab1278df08eeb60b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f9d532f6eb985c40027904f6c8836bf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189af9dc743a58b5d5f8e563cdfb487c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010703e7698cd757bf0acc78fab162240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008521554911fba43d7e2fe059fcf4100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004346278818be4eb8a847cb15d650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001719db5f652de2226c8bec6b00400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c158779060e9e3fd668b5d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017447e8c591ccb1965fc59a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052ebad4e7a79b6dbbdbd 0xb2da4cd999a0cdfffd50b36fc097f75d0f9102e22a8bef5fa24df0271541c8f1c0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001031a67abbaeba15272f1a974867903f0d191ee5a5c248d8efe045db735b4a1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075629a89ed01f35e9f46c7881c557f6aced92957231a74708ddba1855cdb883fd480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002273ecab79199c1b16002b82f51d81d1362863027d16fef0295b7004e2765d660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000163a34f7bb56b138e75f42f1b8bef34d6282d8ab5618c695f25f7d4fedffe2ff86a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbebf47867472aa0f995a1f17cd58b92bafe004f3e9cf753c13d44bf6d99dbc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec44434440405b95ccfea101b2c95976d0bc921e2450cb22d2eb0d3073032c06d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001894233e597b6113a4a41075d195526d66de2f08d6ee5c19c6abf941df0821440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c5f2936d0409b196dc4b2421e7b56a015a76d1e6c8e77b80b54d839d6540d90980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a5c4f97a1cc859b920ff6ce1a0f326eb62cbaffe3688b1885cdaf96cb20c509000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7944c02148565b4ee2b5db4eb49c483076d06f866fbcfcd52d90d86596aabc4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c7e356d3a3f31dc1cb53dd34081bf6d79d01731453ec43403bdd39bb022e580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b6e694508a8ff5ec15976e612cd6b98f899b8cee02d117f00892e48956db8478000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ed01d6027ca680f131e88f388b6623210dc52a7a3a88f1e052164ebf9097d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8c946790ffff811f99b6c735f7e5a91b78884419a787d99d5781137c182b980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f6df88a8490b24711eae0b4a74df104fab8d1e93b39f91daf3a18a3fcdce9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002408680277ba46e9f1d8ac18f61a93864894d58108edc462615ceea2a38483000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006613a4bf530a56970f770768ce79b1b3ebdc3f171457d2cb395b6326214a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047a89b2eae367674cc03e95902252a9a182caacbafaceba35606c990feda4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f44c79265cf2f04e589d516f93f267b94b5fc6ee94fc10644c3c0a3f39c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c9408cfbf5078832c1aba434462164379fc9cf56550d315bff0ffc06d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b81eb1c4892ff67e5e516e42b9747a4fa003be6e91c5b383b20591f1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f12ee066ee086667d88c208abf511d3b955c622798f419671cce8c91c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025e257ada5186bb381da6460bbeb69fa65f71db7aa689d1e7efdb2f7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073fbe238c2fde761fe17a8b758cb4ebd110f3e4e7d721c8d391b7c8d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002851c737801bd016ffb80f6956cf59999adb1bcc153e595dc052de600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005313d0a9a9c09938c40a0ab23f97601572e01436b965a7029d2c3aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021642d54034855d66a45cffab4d8112f4eb5b34338f930be21cb30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ed9cfa3a2b33f09898568019a1c7bcfaae9e10676a768379af99c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001597ef312c4d4c01456576d7fe9c8e4bc61cc82e17d82b92ea0a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014cf6102121a76314d338600f11ebe713c0a6b4c2d83c0a8077e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae7de1acbc3d5bd716dcfbe75eb8d794f231af7054b7def39a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000743461334a64172a520b2d6c672823fe15bc61d76e69c8c1bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000449abdfce9375d92689711d34f6ae46805b54c0f0d0c73c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb2337f427ffdca109e4ff071b68c8761a94aecb1852c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014da68e2f8264af69852b73c971e17c5f5cd76bd11f0f9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b3099624d6c2e07fd8ad73acee5e2c57ee0cb8faf7e98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d8827111f3b7ff65dbf729eeb5f1fd08979c914d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001157ee6f879e3b358f530fa81293a3b76901ce32212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8c2b06eb2dcc8b34440cfd589af586801eaf792710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ce44722a5b82753ed24c299ad994fb34b48017c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bd2717871fa0930dea90821e45f853a896b3ccf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003083e3b048ff177268c026ec123df4e35ab33ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289e459c419461c5e7cfef70d7fa49adc63450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b2a7698b264930a74899c6ac80c8fb0b8a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002840f8cbc465bc555a03df8d660c52d978f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022b6f7a6b9499e403bedaa7f1ae8c20ee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001953ae26eae70b5a5dea41bd4cca8a3d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5ef1641fed35dfe276864dbe7150a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091da7e37a4fe229ce538140afb07f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d19743e977a9a12f4144f67e1840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c0ef7889e9814ffd4982e70b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e2007bae7d7a15931045f2b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012dfe0d0421543e4b57012a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000601f1e3b464fa3052916 0x190fe5c40e0d05f598840ece7e69ea144449307c4e021e019291d20b0604bcd6830ac46c18a55dad2f604c64f419198a22e26e440b7 0xba47f5df1104ca108845c325a89aba4d3c17bc527b20a1d2e4d1da5e594be3238cc8d29637f73874b7f08cf5f5530939ccc2d31bf0
]

private theorem c2_LHB_4_hne :
    (bsSlice 16 4 raw_sep_bpH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LHB_4_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice 16 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_4_r0) = true := by decide +kernel

private theorem c2_LHB_4_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (16 + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_4_r1) = true := by decide +kernel

private theorem c2_LHB_4_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (16 + 2) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_4_r2) = true := by decide +kernel

private theorem c2_LHB_4_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice ((16 + 2) + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_4_r3) = true := by decide +kernel

private theorem c2_LHB_4_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 16 4 raw_sep_bpH_cH_2a_uvs) c2_LHB_4_pms = true := by decide +kernel

private theorem c2_LHB_4_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LHB_4_pms ((c2_LHB_4_r0 ++ c2_LHB_4_r1) ++ (c2_LHB_4_r2 ++ c2_LHB_4_r3)) st_LHB_ccc4.1 906552689534317947 = true := by decide +kernel

private theorem c2_LHB_4_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LHB_4_pms ((c2_LHB_4_r0 ++ c2_LHB_4_r1) ++ (c2_LHB_4_r2 ++ c2_LHB_4_r3)) st_LHB_ccc4.1 56025551954800727 = true := by decide +kernel

private theorem c2_LHB_4_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LHB_4_pms ((c2_LHB_4_r0 ++ c2_LHB_4_r1) ++ (c2_LHB_4_r2 ++ c2_LHB_4_r3)) st_LHB_ccc4.1 49910283338183 = true := by decide +kernel

private theorem c2_LHB_4_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LHB_4_pms ((c2_LHB_4_r0 ++ c2_LHB_4_r1) ++ (c2_LHB_4_r2 ++ c2_LHB_4_r3)) st_LHB_ccc4.1 2405971675446 = true := by decide +kernel

private theorem c2_LHB_4_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LHB_4_pms ((c2_LHB_4_r0 ++ c2_LHB_4_r1) ++ (c2_LHB_4_r2 ++ c2_LHB_4_r3)) st_LHB_ccc4.1 533232099900 = true := by decide +kernel

private theorem c2_LHB_4_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LHB_4_pms ((c2_LHB_4_r0 ++ c2_LHB_4_r1) ++ (c2_LHB_4_r2 ++ c2_LHB_4_r3)) st_LHB_ccc4.1 264987314103 = true := by decide +kernel

private theorem c2_LHB_4_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LHB_4_pms ((c2_LHB_4_r0 ++ c2_LHB_4_r1) ++ (c2_LHB_4_r2 ++ c2_LHB_4_r3)) st_LHB_ccc4.1 60969729309 = true := by decide +kernel

private theorem c2_LHB_4_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LHB_4_pms ((c2_LHB_4_r0 ++ c2_LHB_4_r1) ++ (c2_LHB_4_r2 ++ c2_LHB_4_r3)) st_LHB_ccc4.1 792450116 = true := by decide +kernel

private theorem c2_LHB_4_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LHB_4_pms ((c2_LHB_4_r0 ++ c2_LHB_4_r1) ++ (c2_LHB_4_r2 ++ c2_LHB_4_r3)) st_LHB_ccc4.1 562053 = true := by decide +kernel

private theorem c2_LHB_4_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LHB_4_pms ((c2_LHB_4_r0 ++ c2_LHB_4_r1) ++ (c2_LHB_4_r2 ++ c2_LHB_4_r3)) st_LHB_ccc4.1 287 = true := by decide +kernel

private theorem c2_LHB_4_hj :
    bsCheckConv80JoinFast c2_LHB_4_pms ((c2_LHB_4_r0 ++ c2_LHB_4_r1) ++ (c2_LHB_4_r2 ++ c2_LHB_4_r3)) st_LHB_ccc4 (906552689534317947 + 56025551954800727) (49910283338183 + 2405971675446) (533232099900 + 264987314103) (60969729309 + 792450116) (562053 + 287) = true := by decide +kernel

theorem cert_LHB_ccc4 :
    bTube2DEq (fStageC2Chunk false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_ccc4 = true :=
  cert_fStageC2Chunk_v10 false 16 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a
    c2_LHB_4_r0 c2_LHB_4_r1 c2_LHB_4_r2 c2_LHB_4_r3 c2_LHB_4_pms st_LHB_ccc4 906552689534317947 56025551954800727 49910283338183 2405971675446 533232099900 264987314103 60969729309 792450116 562053 287
    eq_pURev_bpL_cH_2a c2_LHB_4_hne c2_LHB_4_hp0 c2_LHB_4_hp1 c2_LHB_4_hp2 c2_LHB_4_hp3 c2_LHB_4_hpm c2_LHB_4_hs0 c2_LHB_4_hs1 c2_LHB_4_hs2 c2_LHB_4_hs3 c2_LHB_4_hs4 c2_LHB_4_hs5 c2_LHB_4_hs6 c2_LHB_4_hs7 c2_LHB_4_hs8 c2_LHB_4_hs9 c2_LHB_4_hj

end TruthMines.UnconditionalPrimeGaps
