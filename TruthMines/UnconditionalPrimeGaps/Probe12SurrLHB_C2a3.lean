import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHB_ccc3_p0 : List (List Int) := [
  [
    Int.ofNat 3616161490354647, Int.negSucc 6232131746197233, Int.ofNat 3806922077782277, Int.negSucc 1242928222496217, Int.negSucc 382256392455278, Int.ofNat 810536426447421, Int.negSucc 498037517883059, Int.ofNat 64669812317009,
    Int.ofNat 149763528155639, Int.negSucc 144022682129965, Int.ofNat 59896859871380, Int.negSucc 200392892223, Int.negSucc 16236852551908, Int.ofNat 11402388586625, Int.negSucc 4577305284774, Int.ofNat 1303003041781,
    Int.negSucc 344055204982, Int.ofNat 99832539110, Int.negSucc 14972534917, Int.negSucc 8004242603, Int.ofNat 3798394927, Int.ofNat 1198501569, Int.negSucc 1619543427, Int.negSucc 149594319,
    Int.ofNat 756155379, Int.ofNat 2903768, Int.negSucc 166912197, Int.ofNat 348637589, Int.ofNat 91649135, Int.negSucc 127719185, Int.negSucc 13037580, Int.negSucc 174524673,
    Int.negSucc 146053212, Int.ofNat 24033319, Int.ofNat 1376419, Int.ofNat 98770958, Int.ofNat 199625124, Int.ofNat 22047307, Int.negSucc 142748709, Int.negSucc 92005065,
    Int.negSucc 3845936, Int.ofNat 24460235, Int.ofNat 37839582, Int.ofNat 31947811, Int.negSucc 2172071, Int.negSucc 22895689, Int.negSucc 13699359, Int.ofNat 893033,
    Int.ofNat 6002896, Int.ofNat 3901572, Int.ofNat 294485, Int.negSucc 956078, Int.negSucc 631432, Int.negSucc 271252, Int.ofNat 21193, Int.ofNat 94118,
    Int.ofNat 39915, Int.ofNat 15692, Int.negSucc 2666, Int.negSucc 4876, Int.negSucc 1606, Int.negSucc 772, Int.ofNat 144, Int.ofNat 96,
    Int.ofNat 79, Int.ofNat 29, Int.ofNat 9, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 844158522500753, Int.negSucc 1785988509163590, Int.ofNat 1936732607334799, Int.negSucc 1861090730638590, Int.ofNat 1426839215013073, Int.negSucc 777608784104940, Int.ofNat 198459242339901, Int.ofNat 116852018736756,
    Int.negSucc 172881026804462, Int.ofNat 100152255342463, Int.negSucc 22040805168015, Int.negSucc 13159790673438, Int.ofNat 15343116896803, Int.negSucc 7735632020557, Int.ofNat 2405710091555, Int.negSucc 533258768414,
    Int.ofNat 137357637837, Int.negSucc 44285545468, Int.ofNat 168564030, Int.ofNat 8087959155, Int.negSucc 2529365098, Int.negSucc 2102516624, Int.ofNat 1325830308, Int.ofNat 5413653,
    Int.negSucc 329011967, Int.ofNat 372145476, Int.ofNat 330003181, Int.ofNat 372804337, Int.negSucc 10986379, Int.negSucc 60869458, Int.negSucc 7544857, Int.negSucc 455363702,
    Int.negSucc 260746732, Int.ofNat 104073911, Int.negSucc 31894925, Int.ofNat 176773396, Int.ofNat 426060982, Int.ofNat 44459620, Int.negSucc 300812716, Int.negSucc 180807515,
    Int.negSucc 3271748, Int.ofNat 49633568, Int.ofNat 75999307, Int.ofNat 61182694, Int.negSucc 4003124, Int.negSucc 44443825, Int.negSucc 28829858, Int.ofNat 2217165,
    Int.ofNat 12831896, Int.ofNat 7061145, Int.ofNat 665190, Int.negSucc 1713985, Int.negSucc 1463986, Int.negSucc 456506, Int.ofNat 58079, Int.ofNat 152535,
    Int.ofNat 103055, Int.ofNat 22698, Int.negSucc 5342, Int.negSucc 7897, Int.negSucc 4604, Int.negSucc 835, Int.ofNat 38, Int.ofNat 267,
    Int.ofNat 141, Int.ofNat 59, Int.ofNat 19, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6710286067921326, Int.ofNat 11571315326554528, Int.negSucc 7068002497718573, Int.ofNat 2259658055068724, Int.ofNat 850956527434584, Int.negSucc 1730958223656835, Int.ofNat 1170065327979354, Int.negSucc 310064192230189,
    Int.negSucc 177464126990919, Int.ofNat 240461119073408, Int.negSucc 119845239391243, Int.ofNat 14544781972995, Int.ofNat 21968830457391, Int.negSucc 18463218144615, Int.ofNat 8007660562807, Int.negSucc 2352437774755,
    Int.ofNat 595080031686, Int.negSucc 168680573905, Int.ofNat 32011307249, Int.ofNat 8816810066, Int.negSucc 7076270878, Int.negSucc 1628086587, Int.ofNat 2561793197, Int.negSucc 438454731,
    Int.negSucc 641483808, Int.ofNat 614596622, Int.ofNat 407288532, Int.ofNat 255892039, Int.negSucc 28977100, Int.negSucc 14008204, Int.negSucc 27933900, Int.negSucc 480233501,
    Int.negSucc 235702505, Int.ofNat 116632838, Int.negSucc 39827457, Int.ofNat 184404816, Int.ofNat 429290785, Int.ofNat 29265479, Int.negSucc 307817529, Int.negSucc 174202441,
    Int.ofNat 1599835, Int.ofNat 50971936, Int.ofNat 76089802, Int.ofNat 59417548, Int.negSucc 5485965, Int.negSucc 44673553, Int.negSucc 28400849, Int.ofNat 2998227,
    Int.ofNat 13010848, Int.ofNat 6733012, Int.ofNat 583767, Int.negSucc 1718430, Int.negSucc 1484687, Int.negSucc 415277, Int.ofNat 65250, Int.ofNat 147438,
    Int.ofNat 105964, Int.ofNat 19318, Int.negSucc 5447, Int.negSucc 7630, Int.negSucc 4765, Int.negSucc 644, Int.negSucc 0, Int.ofNat 283,
    Int.ofNat 135, Int.ofNat 58, Int.ofNat 18, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2227506763398363, Int.ofNat 4708357397614839, Int.negSucc 5095904066683930, Int.ofNat 4886179319572373, Int.negSucc 3734017841997992, Int.ofNat 2018260611639786, Int.negSucc 489706005341740, Int.negSucc 340238312870914,
    Int.ofNat 482591947784352, Int.negSucc 282287832612794, Int.ofNat 67511465478162, Int.ofNat 31570243561521, Int.negSucc 40210860119443, Int.ofNat 20743649195495, Int.negSucc 6488026649968, Int.ofNat 1383510396418,
    Int.negSucc 328064329105, Int.ofNat 111656652114, Int.negSucc 7155973521, Int.negSucc 20152750078, Int.ofNat 6699898531, Int.ofNat 3104332841, Int.negSucc 3076740772, Int.negSucc 513249916,
    Int.ofNat 1559849695, Int.ofNat 75660283, Int.negSucc 336911850, Int.ofNat 663372187, Int.ofNat 149919679, Int.negSucc 253275332, Int.negSucc 57312422, Int.negSucc 365918364,
    Int.negSucc 250768661, Int.ofNat 62808878, Int.ofNat 7245571, Int.ofNat 226588168, Int.ofNat 389421579, Int.negSucc 224456, Int.negSucc 297351116, Int.negSucc 166182876,
    Int.ofNat 4790107, Int.ofNat 53018676, Int.ofNat 76271845, Int.ofNat 59455547, Int.negSucc 9689884, Int.negSucc 46768051, Int.negSucc 25141647, Int.ofNat 3732453,
    Int.ofNat 12240915, Int.ofNat 7194468, Int.ofNat 207505, Int.negSucc 1983587, Int.negSucc 1220341, Int.negSucc 472521, Int.ofNat 67368, Int.ofNat 186926,
    Int.ofNat 76555, Int.ofNat 26320, Int.negSucc 6342, Int.negSucc 9569, Int.negSucc 3083, Int.negSucc 1297, Int.ofNat 290, Int.ofNat 209,
    Int.ofNat 146, Int.ofNat 54, Int.ofNat 17, Int.ofNat 4, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5447599241012578, Int.negSucc 9428276185091196, Int.ofNat 5799153675666468, Int.negSucc 1785209386127892, Int.negSucc 995760574917343, Int.ofNat 1959943476538898, Int.negSucc 1578387757266695, Int.ofNat 743458884047580,
    Int.negSucc 111137535308047, Int.negSucc 136336421278238, Int.ofNat 130924447283850, Int.negSucc 56144918937339, Int.ofNat 6933334683585, Int.ofNat 6863055117059, Int.negSucc 5054610363748, Int.ofNat 1749390331306,
    Int.negSucc 374149614423, Int.ofNat 85220045322, Int.negSucc 35188141526, Int.ofNat 7066749392, Int.ofNat 3374635835, Int.negSucc 2995819057, Int.negSucc 41273662, Int.ofNat 667493061,
    Int.ofNat 82673302, Int.ofNat 42417373, Int.ofNat 294446031, Int.ofNat 488810353, Int.negSucc 96665433, Int.negSucc 118391214, Int.negSucc 27610337, Int.negSucc 461844066,
    Int.negSucc 214116187, Int.ofNat 124130312, Int.negSucc 8549804, Int.ofNat 222212894, Int.ofNat 398265664, Int.negSucc 26307200, Int.negSucc 315055240, Int.negSucc 151940218,
    Int.ofNat 16825275, Int.ofNat 56072894, Int.ofNat 76458110, Int.ofNat 54261876, Int.negSucc 13178737, Int.negSucc 46165150, Int.negSucc 24378232, Int.ofNat 5209997,
    Int.ofNat 12913510, Int.ofNat 6289566, Int.negSucc 40373, Int.negSucc 1873635, Int.negSucc 1307613, Int.negSucc 382869, Int.ofNat 100511, Int.ofNat 162113,
    Int.ofNat 86418, Int.ofNat 19362, Int.negSucc 7776, Int.negSucc 8147, Int.negSucc 3712, Int.negSucc 823, Int.ofNat 209, Int.ofNat 232,
    Int.ofNat 139, Int.ofNat 50, Int.ofNat 16, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2806067458267417, Int.negSucc 5930363401683189, Int.ofNat 6423564774610651, Int.negSucc 6179089301180176, Int.ofNat 4750884250256709, Int.negSucc 2590733759535727, Int.ofNat 633440545787395, Int.ofNat 458341416821362,
    Int.negSucc 668013707279147, Int.ofNat 415666225104966, Int.negSucc 124425639299300, Int.negSucc 22801148907287, Int.ofNat 46757108713009, Int.negSucc 26309250528764, Int.ofNat 8461730934523, Int.negSucc 1657135865255,
    Int.ofNat 303799582886, Int.negSucc 123135234460, Int.ofNat 23566351147, Int.ofNat 17574675146, Int.negSucc 10617744059, Int.negSucc 2102624575, Int.ofNat 3634907205, Int.negSucc 567086597,
    Int.negSucc 818488489, Int.ofNat 724769760, Int.ofNat 500351308, Int.ofNat 156186360, Int.negSucc 137602993, Int.ofNat 6705824, Int.negSucc 93418758, Int.negSucc 515503955,
    Int.negSucc 136237890, Int.ofNat 149972637, Int.negSucc 27316822, Int.ofNat 246405522, Int.ofNat 395576633, Int.negSucc 72486708, Int.negSucc 326542191, Int.negSucc 129684094,
    Int.ofNat 28914255, Int.ofNat 58800304, Int.ofNat 76222349, Int.ofNat 48447979, Int.negSucc 17519043, Int.negSucc 46015217, Int.negSucc 22702659, Int.ofNat 7214976,
    Int.ofNat 13232227, Int.ofNat 5301906, Int.negSucc 269872, Int.negSucc 1840331, Int.negSucc 1354761, Int.negSucc 267124, Int.ofNat 119558, Int.ofNat 143363,
    Int.ofNat 95179, Int.ofNat 9516, Int.negSucc 7861, Int.negSucc 7123, Int.negSucc 4291, Int.negSucc 209, Int.ofNat 50, Int.ofNat 292,
    Int.ofNat 116, Int.ofNat 49, Int.ofNat 14, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3958693723512819, Int.ofNat 6897876307517336, Int.negSucc 4307927411197500, Int.ofNat 1279547986275788, Int.ofNat 1030631419324705, Int.negSucc 2026589563945757, Int.ofNat 1848660247943252, Int.negSucc 1096567867077118,
    Int.ofNat 370064775731860, Int.ofNat 35385104723886, Int.negSucc 138172636419516, Int.ofNat 94928460841726, Int.negSucc 34694505253865, Int.ofNat 4232791686644, Int.ofNat 2420413696228, Int.negSucc 1296180360757,
    Int.ofNat 170626324693, Int.ofNat 20553322690, Int.ofNat 23310230666, Int.negSucc 22661713457, Int.ofNat 1774232457, Int.ofNat 4686557072, Int.negSucc 2119848412, Int.negSucc 993267022,
    Int.ofNat 1485083228, Int.ofNat 248484745, Int.negSucc 255789080, Int.ofNat 516675078, Int.ofNat 16345673, Int.negSucc 217825441, Int.negSucc 140408126, Int.negSucc 403922493,
    Int.negSucc 120085106, Int.ofNat 104936252, Int.ofNat 24508945, Int.ofNat 298236907, Int.ofNat 336893531, Int.negSucc 127577082, Int.negSucc 313155951, Int.negSucc 106639253,
    Int.ofNat 37984342, Int.ofNat 61599367, Int.ofNat 75159941, Int.ofNat 44414345, Int.negSucc 24324427, Int.negSucc 47392304, Int.negSucc 17752564, Int.ofNat 8920533,
    Int.ofNat 12287566, Int.ofNat 5227216, Int.negSucc 788886, Int.negSucc 2082080, Int.negSucc 1060432, Int.negSucc 275330, Int.ofNat 128124, Int.ofNat 176892,
    Int.ofNat 64463, Int.ofNat 13125, Int.negSucc 8726, Int.negSucc 8784, Int.negSucc 2545, Int.negSucc 712, Int.ofNat 319, Int.ofNat 224,
    Int.ofNat 119, Int.ofNat 44, Int.ofNat 12, Int.ofNat 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2593607947541492, Int.ofNat 5507398307538191, Int.negSucc 6027771641743968, Int.ofNat 5867266138697239, Int.negSucc 4568266407156388, Int.ofNat 2525205978745406, Int.negSucc 622623371745626, Int.negSucc 475495081651581,
    Int.ofNat 710976223311963, Int.negSucc 467223495857600, Int.ofNat 162149460407266, Int.ofNat 5452483328162, Int.negSucc 42591957784555, Int.ofNat 26358251537814, Int.negSucc 8528602274913, Int.ofNat 1343306794777,
    Int.negSucc 78667273578, Int.ofNat 83576046080, Int.negSucc 47894655551, Int.negSucc 5196050203, Int.ofNat 11118779393, Int.negSucc 1923877858, Int.negSucc 2194705563, Int.ofNat 1021754279,
    Int.ofNat 884807877, Int.negSucc 275476079, Int.ofNat 142995712, Int.ofNat 546713790, Int.negSucc 203949811, Int.negSucc 188372465, Int.negSucc 120710010, Int.negSucc 434344128,
    Int.negSucc 72737095, Int.ofNat 140702868, Int.ofNat 38219879, Int.ofNat 312469335, Int.ofNat 301077049, Int.negSucc 178654313, Int.negSucc 311415682, Int.negSucc 77413580,
    Int.ofNat 51524377, Int.ofNat 63947307, Int.ofNat 73583638, Int.ofNat 36308055, Int.negSucc 30847948, Int.negSucc 46132243, Int.negSucc 13939645, Int.ofNat 10745469,
    Int.ofNat 12126664, Int.ofNat 4278540, Int.negSucc 1272493, Int.negSucc 2022892, Int.negSucc 970853, Int.negSucc 208285, Int.ofNat 164388, Int.ofNat 164948,
    Int.ofNat 56619, Int.ofNat 9976, Int.negSucc 10809, Int.negSucc 7896, Int.negSucc 2248, Int.negSucc 578, Int.ofNat 394, Int.ofNat 193,
    Int.ofNat 119, Int.ofNat 36, Int.ofNat 11, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc3_p1 : List (List Int) := [
  [
    Int.ofNat 2695933986662357, Int.negSucc 4769671247498727, Int.ofNat 3114521514673623, Int.negSucc 1001821040042494, Int.negSucc 832241042082039, Int.ofNat 1819971372807546, Int.negSucc 1841034253804329, Int.ofNat 1231631734017623,
    Int.negSucc 506477329794723, Int.ofNat 25868559940602, Int.ofNat 140911751677228, Int.negSucc 118446672973874, Int.ofNat 51637099355233, Int.negSucc 10606412740654, Int.negSucc 1167238254205, Int.ofNat 1078103304445,
    Int.ofNat 45915598551, Int.negSucc 157010337673, Int.negSucc 446670760, Int.ofNat 35387585292, Int.negSucc 8982844817, Int.negSucc 6129106028, Int.ofNat 4338163147, Int.ofNat 476722933,
    Int.negSucc 1115536488, Int.ofNat 434443766, Int.ofNat 756395605, Int.ofNat 56702525, Int.negSucc 392624453, Int.ofNat 26533215, Int.negSucc 170054436, Int.negSucc 510757969,
    Int.ofNat 35116049, Int.ofNat 189818348, Int.ofNat 20966065, Int.ofNat 321873722, Int.ofNat 271010534, Int.negSucc 236033813, Int.negSucc 308522598, Int.negSucc 40287379,
    Int.ofNat 65545034, Int.ofNat 65436555, Int.ofNat 70720545, Int.ofNat 24943399, Int.negSucc 36298754, Int.negSucc 43036000, Int.negSucc 10916298, Int.ofNat 12973980,
    Int.ofNat 12178673, Int.ofNat 2583864, Int.negSucc 1535381, Int.negSucc 1808793, Int.negSucc 1036853, Int.negSucc 44467, Int.ofNat 191022, Int.ofNat 124401,
    Int.ofNat 69985, Int.negSucc 3322, Int.negSucc 10955, Int.negSucc 5743, Int.negSucc 3168, Int.ofNat 280, Int.ofNat 161, Int.ofNat 259,
    Int.ofNat 90, Int.ofNat 33, Int.ofNat 9, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1946233296995318, Int.negSucc 4185520776015166, Int.ofNat 4705948255182936, Int.negSucc 4718246481255753, Int.ofNat 3795248151839584, Int.negSucc 2193016448650477, Int.ofNat 610707273651786, Int.ofNat 367985464220608,
    Int.negSucc 628595328912895, Int.ofNat 447998796809009, Int.negSucc 178642878617002, Int.ofNat 14140612891608, Int.ofNat 31842651037516, Int.negSucc 22152167635149, Int.ofNat 6732847462371, Int.negSucc 373003084482,
    Int.negSucc 316913343275, Int.negSucc 44111616647, Int.ofNat 97459710771, Int.negSucc 19075654414, Int.negSucc 13220547818, Int.ofNat 7355028193, Int.ofNat 844654988, Int.negSucc 2282275307,
    Int.ofNat 1108059617, Int.ofNat 741719843, Int.negSucc 176888014, Int.ofNat 108612500, Int.negSucc 108118348, Int.negSucc 123565615, Int.negSucc 306636022, Int.negSucc 362629550,
    Int.ofNat 117104099, Int.ofNat 120586613, Int.ofNat 66555414, Int.ofNat 378114836, Int.ofNat 174284581, Int.negSucc 306803975, Int.negSucc 266784027, Int.ofNat 105930,
    Int.ofNat 71227816, Int.ofNat 64708673, Int.ofNat 65840616, Int.ofNat 16451208, Int.negSucc 42948319, Int.negSucc 41649237, Int.negSucc 4236929, Int.ofNat 14736679,
    Int.ofNat 10308539, Int.ofNat 2009095, Int.negSucc 1908737, Int.negSucc 1959670, Int.negSucc 710177, Int.negSucc 7267, Int.ofNat 179919, Int.ofNat 147377,
    Int.ofNat 41307, Int.negSucc 3665, Int.negSucc 10106, Int.negSucc 6954, Int.negSucc 1609, Int.ofNat 10, Int.ofNat 304, Int.ofNat 221,
    Int.ofNat 78, Int.ofNat 30, Int.ofNat 6, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1862740034276183, Int.ofNat 3413365241100637, Int.negSucc 2495302773080658, Int.ofNat 1118921590547521, Int.ofNat 325428191173709, Int.negSucc 1326836952696742, Int.ofNat 1578461418258385, Int.negSucc 1188941689873513,
    Int.ofNat 563129161960308, Int.negSucc 81637811551769, Int.negSucc 118192959205041, Int.ofNat 117350829088327, Int.negSucc 55209805811466, Int.ofNat 12279443569603, Int.ofNat 856217613978, Int.negSucc 829155046462,
    Int.negSucc 383046844635, Int.ofNat 352161028874, Int.negSucc 36628142322, Int.negSucc 54199347682, Int.ofNat 21622516586, Int.ofNat 4357463970, Int.negSucc 6139450176, Int.ofNat 1008093754,
    Int.ofNat 2224092355, Int.negSucc 767208258, Int.negSucc 143966825, Int.ofNat 540580540, Int.negSucc 309137269, Int.negSucc 270712150, Int.negSucc 234750665, Int.negSucc 274344452,
    Int.ofNat 126174768, Int.ofNat 123971917, Int.ofNat 133226501, Int.ofNat 367063623, Int.ofNat 67555488, Int.negSucc 343343704, Int.negSucc 219640886, Int.ofNat 34481310,
    Int.ofNat 76265948, Int.ofNat 64165229, Int.ofNat 60222225, Int.ofNat 4456526, Int.negSucc 49177553, Int.negSucc 36609796, Int.ofNat 1913360, Int.ofNat 15360239,
    Int.ofNat 8955180, Int.ofNat 1098872, Int.negSucc 2399828, Int.negSucc 1801017, Int.negSucc 473904, Int.ofNat 12071, Int.ofNat 207125, Int.ofNat 139398,
    Int.ofNat 19161, Int.negSucc 1535, Int.negSucc 11997, Int.negSucc 6357, Int.negSucc 554, Int.negSucc 235, Int.ofNat 491, Int.ofNat 137,
    Int.ofNat 84, Int.ofNat 20, Int.ofNat 5, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1164141076924661, Int.ofNat 2563273554110799, Int.negSucc 3034281885121872, Int.ofNat 3236084190226815, Int.negSucc 2810275735048764, Int.ofNat 1826834770891066, Int.negSucc 708926252029271, Int.negSucc 98215432656448,
    Int.ofNat 414785224684779, Int.negSucc 360409950769821, Int.ofNat 177032245905444, Int.negSucc 38242404241793, Int.negSucc 13381940277587, Int.ofNat 13580812685879, Int.negSucc 3471775269397, Int.negSucc 857091424418,
    Int.ofNat 674682648165, Int.ofNat 64532035809, Int.negSucc 183080899751, Int.ofNat 53866378806, Int.ofNat 14134714128, Int.negSucc 15405093891, Int.ofNat 3383232327, Int.ofNat 2976175823,
    Int.negSucc 1677294751, Int.negSucc 185528431, Int.ofNat 1124128236, Int.negSucc 192799291, Int.negSucc 647119698, Int.ofNat 82657200, Int.negSucc 258667170, Int.negSucc 350021525,
    Int.ofNat 255378182, Int.ofNat 179987433, Int.ofNat 108393592, Int.ofNat 329985785, Int.ofNat 1680610, Int.negSucc 374525880, Int.negSucc 179208050, Int.ofNat 75363026,
    Int.ofNat 81054743, Int.ofNat 61006689, Int.ofNat 51684354, Int.negSucc 10796584, Int.negSucc 51373508, Int.negSucc 28926052, Int.ofNat 5679591, Int.ofNat 16254810,
    Int.ofNat 7982035, Int.negSucc 808669, Int.negSucc 2414073, Int.negSucc 1399976, Int.negSucc 518715, Int.ofNat 169262, Int.ofNat 219547, Int.ofNat 84501,
    Int.ofNat 32695, Int.negSucc 13528, Int.negSucc 11662, Int.negSucc 3433, Int.negSucc 1578, Int.ofNat 584, Int.ofNat 241, Int.ofNat 179,
    Int.ofNat 60, Int.ofNat 16, Int.ofNat 4, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1313970257563162, Int.negSucc 2521829312759276, Int.ofNat 2119447270054757, Int.negSucc 1320242800937367, Int.ofNat 262505738231115, Int.ofNat 661388100279045, Int.negSucc 1085819285573687, Int.ofNat 955790996946655,
    Int.negSucc 529845576302050, Int.ofNat 135455802366341, Int.ofNat 60474907743821, Int.negSucc 84946790424004, Int.ofNat 43573074089994, Int.negSucc 9813486057654, Int.negSucc 854363285191, Int.ofNat 455717147174,
    Int.ofNat 683236659372, Int.negSucc 484615662305, Int.ofNat 44575015437, Int.ofNat 79229471332, Int.negSucc 37790559800, Int.ofNat 741678705, Int.ofNat 7375696751, Int.negSucc 3328524002,
    Int.ofNat 35426038, Int.ofNat 1309793827, Int.negSucc 104284752, Int.negSucc 490301444, Int.negSucc 139260606, Int.negSucc 26341309, Int.negSucc 443205802, Int.negSucc 114017853,
    Int.ofNat 338940111, Int.ofNat 76818194, Int.ofNat 162406506, Int.ofNat 333678492, Int.negSucc 137561223, Int.negSucc 397268382, Int.negSucc 92203393, Int.ofNat 108431170,
    Int.ofNat 71993788, Int.ofNat 56385278, Int.ofNat 41552527, Int.negSucc 22792708, Int.negSucc 52941872, Int.negSucc 22068005, Int.ofNat 11852750, Int.ofNat 16044356,
    Int.ofNat 5331347, Int.negSucc 1560195, Int.negSucc 2400595, Int.negSucc 1318803, Int.negSucc 249695, Int.ofNat 218899, Int.ofNat 184893, Int.ofNat 85992,
    Int.ofNat 14234, Int.negSucc 16496, Int.negSucc 8834, Int.negSucc 3772, Int.negSucc 661, Int.ofNat 585, Int.ofNat 202, Int.ofNat 180,
    Int.ofNat 34, Int.ofNat 16, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 498571599950333, Int.negSucc 1153203143037067, Int.ofNat 1512905865621823, Int.negSucc 1813718436134397, Int.ofNat 1800684798477951, Int.negSucc 1397388974705638, Int.ofNat 762162870466849, Int.negSucc 173933638749371,
    Int.negSucc 162518312929802, Int.ofNat 228767598729388, Int.negSucc 147001063997163, Int.ofNat 51573647639607, Int.negSucc 3519130264358, Int.negSucc 4719069367893, Int.ofNat 500129051696, Int.ofNat 1533239064072,
    Int.negSucc 724627718702, Int.negSucc 138466554113, Int.ofNat 230855522430, Int.negSucc 60168045466, Int.negSucc 21430421860, Int.ofNat 21062589292, Int.negSucc 5979552600, Int.negSucc 1479502256,
    Int.ofNat 3341387836, Int.negSucc 854114651, Int.negSucc 573248702, Int.ofNat 256101186, Int.negSucc 230580925, Int.negSucc 293517941, Int.negSucc 301602050, Int.ofNat 74888068,
    Int.ofNat 284340355, Int.ofNat 58366225, Int.ofNat 241473031, Int.ofNat 247501725, Int.negSucc 272085062, Int.negSucc 360218319, Int.negSucc 4376756, Int.ofNat 122070057,
    Int.ofNat 61871720, Int.ofNat 52239424, Int.ofNat 28699887, Int.negSucc 34692466, Int.negSucc 51933842, Int.negSucc 13198626, Int.ofNat 17335055, Int.ofNat 14288052,
    Int.ofNat 2707098, Int.negSucc 1936525, Int.negSucc 2471187, Int.negSucc 1123459, Int.ofNat 60076, Int.ofNat 180859, Int.ofNat 174458, Int.ofNat 86942,
    Int.negSucc 15073, Int.negSucc 9502, Int.negSucc 8996, Int.negSucc 3859, Int.ofNat 843, Int.ofNat 7, Int.ofNat 430, Int.ofNat 73,
    Int.ofNat 44, Int.ofNat 8, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 890749861429424, Int.ofNat 1784500894659979, Int.negSucc 1686349970035248, Int.ofNat 1302891701639350, Int.negSucc 625606024919307, Int.negSucc 100735105030903, Int.ofNat 563106713498740, Int.negSucc 629453782907708,
    Int.ofNat 418262611550895, Int.negSucc 156645866184926, Int.negSucc 2351688069275, Int.ofNat 42930148836666, Int.negSucc 25994670029659, Int.ofNat 5938226575111, Int.ofNat 736869797466, Int.negSucc 120425426217,
    Int.negSucc 732963630010, Int.ofNat 434048228625, Int.negSucc 5373819550, Int.negSucc 88652333648, Int.ofNat 33542337934, Int.ofNat 1983189357, Int.negSucc 6433746480, Int.ofNat 4640166587,
    Int.negSucc 752351732, Int.negSucc 1265960852, Int.ofNat 1057230014, Int.negSucc 318153459, Int.negSucc 619884446, Int.ofNat 17984623, Int.negSucc 215516983, Int.ofNat 68898453,
    Int.ofNat 321163092, Int.ofNat 100246064, Int.ofNat 223698595, Int.ofNat 119394896, Int.negSucc 342509562, Int.negSucc 292471218, Int.ofNat 64795045, Int.ofNat 127726176,
    Int.ofNat 51115855, Int.ofNat 46280580, Int.ofNat 14697505, Int.negSucc 47868742, Int.negSucc 46241914, Int.negSucc 1330011, Int.ofNat 18979124, Int.ofNat 11816563,
    Int.ofNat 1298115, Int.negSucc 3081629, Int.negSucc 2215535, Int.negSucc 575497, Int.ofNat 18012, Int.ofNat 248499, Int.ofNat 178551, Int.ofNat 28512,
    Int.negSucc 3785, Int.negSucc 14536, Int.negSucc 8915, Int.negSucc 791, Int.negSucc 104, Int.ofNat 519, Int.ofNat 248, Int.ofNat 75,
    Int.ofNat 33, Int.ofNat 3, Int.ofNat 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 70272842749776, Int.ofNat 217678261913308, Int.negSucc 436752792323252, Int.ofNat 730818178195794, Int.negSucc 954416074365933, Int.ofNat 956440756081979, Int.negSucc 706898407337529, Int.ofNat 336145396765408,
    Int.negSucc 31070098146052, Int.negSucc 106652173637797, Int.ofNat 104755412774894, Int.negSucc 52381197641977, Int.ofNat 13798719876650, Int.negSucc 1415883261866, Int.ofNat 1169928543990, Int.negSucc 1525302751628,
    Int.ofNat 560351899236, Int.ofNat 163237242934, Int.negSucc 192347439323, Int.ofNat 30082564488, Int.ofNat 26080925438, Int.negSucc 13640706314, Int.ofNat 2954368999, Int.ofNat 1277188234,
    Int.negSucc 2233072386, Int.ofNat 1127876694, Int.ofNat 435614399, Int.negSucc 1092906066, Int.negSucc 128357623, Int.ofNat 102600910, Int.negSucc 305573348, Int.ofNat 236052290,
    Int.ofNat 337674192, Int.ofNat 49415829, Int.ofNat 211977524, Int.ofNat 8922793, Int.negSucc 405133629, Int.negSucc 203343617, Int.ofNat 138129032, Int.ofNat 117629907,
    Int.ofNat 35612153, Int.ofNat 40202086, Int.negSucc 2667724, Int.negSucc 56203481, Int.negSucc 35898003, Int.ofNat 8160128, Int.ofNat 19698965, Int.ofNat 9276227,
    Int.negSucc 975536, Int.negSucc 3528630, Int.negSucc 1610055, Int.negSucc 353384, Int.ofNat 92520, Int.ofNat 304429, Int.ofNat 120496, Int.ofNat 10237,
    Int.negSucc 2787, Int.negSucc 19728, Int.negSucc 4745, Int.negSucc 279, Int.negSucc 215, Int.ofNat 806, Int.ofNat 42, Int.ofNat 117,
    Int.ofNat 5, Int.ofNat 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc3_p2 : List (List Int) := [
  [
    Int.ofNat 544309569163075, Int.negSucc 1126761977559127, Int.ofNat 1163750286471682, Int.negSucc 1047104547886303, Int.ofNat 709394224672993, Int.negSucc 250805278292287, Int.negSucc 133424852798810, Int.ofNat 305214479636927,
    Int.negSucc 272151225694720, Int.ofNat 147035604101052, Int.negSucc 41014056226924, Int.negSucc 4628276791077, Int.ofNat 8440351690290, Int.negSucc 1740939675411, Int.negSucc 882936936249, Int.ofNat 105074237155,
    Int.ofNat 520188870119, Int.negSucc 288113369935, Int.negSucc 14663716510, Int.ofNat 58777981983, Int.negSucc 11400115445, Int.negSucc 2710936850, Int.ofNat 724058043, Int.negSucc 1416228943,
    Int.ofNat 1685398031, Int.ofNat 436761496, Int.negSucc 1282386250, Int.negSucc 342613376, Int.ofNat 351482483, Int.negSucc 292086304, Int.negSucc 209089749, Int.ofNat 502683939,
    Int.ofNat 214267406, Int.negSucc 23770195, Int.ofNat 237190213, Int.negSucc 113930242, Int.negSucc 454786667, Int.negSucc 79239472, Int.ofNat 203567247, Int.ofNat 86672880,
    Int.ofNat 19278598, Int.ofNat 32077890, Int.negSucc 20136183, Int.negSucc 56888305, Int.negSucc 24860566, Int.ofNat 15457489, Int.ofNat 20797336, Int.ofNat 5130038,
    Int.negSucc 3505574, Int.negSucc 2622722, Int.negSucc 1320896, Int.negSucc 305374, Int.ofNat 397603, Int.ofNat 195447, Int.ofNat 75060, Int.ofNat 30900,
    Int.negSucc 32194, Int.negSucc 9323, Int.negSucc 2972, Int.negSucc 1626, Int.ofNat 1409, Int.ofNat 53, Int.ofNat 245, Int.ofNat 32,
    Int.ofNat 10, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 133554482543401, Int.ofNat 246604926647111, Int.negSucc 149125436489104, Int.negSucc 67697863943986, Int.ofNat 347563578711633, Int.negSucc 541960257648657, Int.ofNat 536981955411669, Int.negSucc 357243908325631,
    Int.ofNat 134609981315671, Int.ofNat 11696461037131, Int.negSucc 54254588925889, Int.ofNat 37931492428589, Int.negSucc 14164329896862, Int.ofNat 3278853980823, Int.negSucc 1402256073217, Int.ofNat 1143051742008,
    Int.negSucc 409384007713, Int.negSucc 88607879096, Int.ofNat 105986911736, Int.negSucc 9493602429, Int.negSucc 6934310476, Int.negSucc 2677745547, Int.negSucc 841978887, Int.ofNat 4270997109,
    Int.negSucc 455709689, Int.negSucc 1948877116, Int.ofNat 169543995, Int.ofNat 249866607, Int.negSucc 289306415, Int.negSucc 276720150, Int.ofNat 217254744, Int.ofNat 438341994,
    Int.ofNat 31254948, Int.ofNat 86206914, Int.ofNat 180737240, Int.negSucc 324737191, Int.negSucc 386141259, Int.ofNat 90582583, Int.ofNat 203020218, Int.ofNat 38524114,
    Int.ofNat 15626809, Int.ofNat 25192852, Int.negSucc 36594920, Int.negSucc 57597004, Int.negSucc 9840578, Int.ofNat 24389492, Int.ofNat 16202864, Int.ofNat 739191,
    Int.negSucc 3484093, Int.negSucc 2654344, Int.negSucc 986155, Int.ofNat 196625, Int.ofNat 285923, Int.ofNat 166975, Int.ofNat 86125, Int.negSucc 17200,
    Int.negSucc 21888, Int.negSucc 6417, Int.negSucc 4364, Int.ofNat 878, Int.ofNat 673, Int.ofNat 154, Int.ofNat 212, Int.negSucc 11,
    Int.ofNat 20, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 284511682640941, Int.ofNat 603882481426891, Int.negSucc 673097141643523, Int.ofNat 694095093654641, Int.negSucc 596600318289410, Int.ofNat 381234422721434, Int.negSucc 128084855273027, Int.negSucc 59687059935312,
    Int.ofNat 130013493484579, Int.negSucc 107312402136336, Int.ofNat 54098400528363, Int.negSucc 16304817733242, Int.ofNat 2667704781312, Int.negSucc 1124850293495, Int.ofNat 1106351885572, Int.negSucc 282267420001,
    Int.negSucc 244375761506, Int.ofNat 176914627686, Int.negSucc 18287577358, Int.negSucc 5705728264, Int.negSucc 2823639701, Int.negSucc 8849143830, Int.ofNat 11879798866, Int.ofNat 16928277,
    Int.negSucc 5754567252, Int.ofNat 1520829458, Int.ofNat 1180457599, Int.negSucc 1177726423, Int.negSucc 206753127, Int.ofNat 289617508, Int.ofNat 196210872, Int.ofNat 270044371,
    Int.ofNat 77196294, Int.ofNat 105122916, Int.negSucc 18452236, Int.negSucc 402648959, Int.negSucc 222243244, Int.ofNat 190066089, Int.ofNat 162659901, Int.ofNat 8173793,
    Int.ofNat 17515784, Int.ofNat 10115723, Int.negSucc 53508545, Int.negSucc 48020580, Int.ofNat 7871637, Int.ofNat 26437198, Int.ofNat 10266326, Int.negSucc 1687641,
    Int.negSucc 3877406, Int.negSucc 2437452, Int.negSucc 221142, Int.ofNat 318752, Int.ofNat 173860, Int.ofNat 215277, Int.ofNat 28367, Int.negSucc 38939,
    Int.negSucc 3671, Int.negSucc 13040, Int.negSucc 551, Int.ofNat 1734, Int.negSucc 320, Int.ofNat 677, Int.negSucc 81, Int.ofNat 63,
    Int.negSucc 5, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 198221418762433, Int.negSucc 408880962642447, Int.ofNat 394779867817463, Int.negSucc 267402916659259, Int.ofNat 25206457154768, Int.ofNat 219458266102094, Int.negSucc 336881264154305, Int.ofNat 292392254988583,
    Int.negSucc 159818405131026, Int.ofNat 40592107206496, Int.ofNat 15646414843611, Int.negSucc 21330599545366, Int.ofNat 10387906990820, Int.negSucc 2947401830497, Int.ofNat 1035036223761, Int.negSucc 755886347246,
    Int.ofNat 340230645894, Int.negSucc 14818995851, Int.negSucc 40807967210, Int.ofNat 21393814501, Int.negSucc 24386702612, Int.ofNat 15924240419, Int.ofNat 7284587292, Int.negSucc 13299878289,
    Int.ofNat 2247202574, Int.ofNat 4085318623, Int.negSucc 2692033609, Int.negSucc 752790997, Int.ofNat 1047643086, Int.negSucc 133333090, Int.ofNat 90577407, Int.ofNat 461886123,
    Int.negSucc 48812203, Int.negSucc 27436964, Int.negSucc 72045430, Int.negSucc 393733096, Int.negSucc 105721356, Int.ofNat 263711269, Int.ofNat 124968181, Int.negSucc 25946730,
    Int.ofNat 14415815, Int.negSucc 6739385, Int.negSucc 61486044, Int.negSucc 30148969, Int.ofNat 20266526, Int.ofNat 23982311, Int.ofNat 6000642, Int.negSucc 4478426,
    Int.negSucc 4267785, Int.negSucc 1000190, Int.ofNat 30008, Int.ofNat 177810, Int.ofNat 348004, Int.ofNat 101844, Int.negSucc 20620, Int.negSucc 6088,
    Int.negSucc 22543, Int.negSucc 4547, Int.ofNat 1757, Int.negSucc 356, Int.ofNat 940, Int.ofNat 57, Int.ofNat 53, Int.ofNat 22,
    Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 91147913538195, Int.negSucc 195292089007570, Int.ofNat 243090331826045, Int.negSucc 324798837531395, Int.ofNat 394133281817560, Int.negSucc 383418313062849, Int.ofNat 271330003149321, Int.negSucc 111682957462399,
    Int.negSucc 13731650880492, Int.ofNat 63399755682600, Int.negSucc 54604948502462, Int.ofNat 28289810613342, Int.negSucc 10262383965598, Int.ofNat 3385078115896, Int.negSucc 1432113696411, Int.ofNat 489724373375,
    Int.ofNat 36363151896, Int.negSucc 127735924778, Int.ofNat 69013882189, Int.negSucc 30759710529, Int.negSucc 978984172, Int.ofNat 27855780721, Int.negSucc 21319696312, Int.negSucc 2907058349,
    Int.ofNat 10877684340, Int.negSucc 3820499450, Int.negSucc 2942850123, Int.ofNat 2193065891, Int.ofNat 215234977, Int.negSucc 588411227, Int.ofNat 646499456, Int.ofNat 248914335,
    Int.negSucc 269503673, Int.ofNat 78229888, Int.negSucc 187830429, Int.negSucc 416430721, Int.ofNat 106917077, Int.ofNat 307779718, Int.ofNat 23711020, Int.negSucc 46718692,
    Int.ofNat 25886651, Int.negSucc 25422329, Int.negSucc 63878018, Int.negSucc 10176166, Int.ofNat 30153088, Int.ofNat 19374286, Int.negSucc 263456, Int.negSucc 6069879,
    Int.negSucc 2949065, Int.negSucc 261527, Int.ofNat 64523, Int.ofNat 316897, Int.ofNat 301334, Int.ofNat 7935, Int.negSucc 7362, Int.negSucc 14975,
    Int.negSucc 22937, Int.ofNat 3457, Int.negSucc 407, Int.ofNat 301, Int.ofNat 979, Int.negSucc 247, Int.ofNat 175, Int.negSucc 41,
    Int.ofNat 12, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 164362976744513, Int.ofNat 347130631974877, Int.negSucc 370634758696221, Int.ofNat 336106797282755, Int.negSucc 214011580550286, Int.ofNat 43282688169652, Int.ofNat 97397100090242, Int.negSucc 152715396803656,
    Int.ofNat 127717240194739, Int.negSucc 69851270865548, Int.ofNat 23473861776359, Int.negSucc 2863978808735, Int.negSucc 1008105563484, Int.ofNat 355228384251, Int.negSucc 174681335160, Int.ofNat 345044610784,
    Int.negSucc 260795861903, Int.ofNat 79067867540, Int.ofNat 10826388398, Int.negSucc 41001979505, Int.ofNat 46322690204, Int.negSucc 17301815944, Int.negSucc 17314211031, Int.ofNat 19774245271,
    Int.negSucc 2380159778, Int.negSucc 7677000241, Int.ofNat 3725682313, Int.ofNat 1278566047, Int.negSucc 1496208642, Int.ofNat 463733377, Int.ofNat 742352433, Int.negSucc 296981623,
    Int.negSucc 127952915, Int.ofNat 102016218, Int.negSucc 404371708, Int.negSucc 254220600, Int.ofNat 328468557, Int.ofNat 221984841, Int.negSucc 78160951, Int.negSucc 21707251,
    Int.ofNat 28579027, Int.negSucc 50762448, Int.negSucc 53186717, Int.ofNat 11142594, Int.ofNat 34097450, Int.ofNat 12233041, Int.negSucc 6813458, Int.negSucc 5513390,
    Int.negSucc 833415, Int.negSucc 506891, Int.ofNat 309275, Int.ofNat 540954, Int.ofNat 4162, Int.ofNat 53426, Int.negSucc 1791, Int.negSucc 53869,
    Int.ofNat 8081, Int.negSucc 3209, Int.negSucc 487, Int.ofNat 2444, Int.negSucc 712, Int.ofNat 416, Int.negSucc 74, Int.ofNat 12,
    Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 16332212305113, Int.negSucc 37119220202279, Int.ofNat 24370273749808, Int.ofNat 44856017057159, Int.negSucc 157787147975218, Int.ofNat 245112329606453, Int.negSucc 245903611612815, Int.ofNat 165336854051522,
    Int.negSucc 63159907702250, Int.negSucc 4726771518021, Int.ofNat 25261193296323, Int.negSucc 18828215391502, Int.ofNat 8391455735560, Int.negSucc 2913997633653, Int.ofNat 1148466808330, Int.negSucc 464820318749,
    Int.ofNat 55321849671, Int.ofNat 93332978506, Int.negSucc 84919266964, Int.ofNat 39893064899, Int.ofNat 9597853251, Int.negSucc 37282034097, Int.ofNat 22156596332, Int.ofNat 6415124131,
    Int.negSucc 14798623683, Int.ofNat 3863671760, Int.ofNat 3988520824, Int.negSucc 2682473065, Int.negSucc 6902651, Int.ofNat 1149615282, Int.negSucc 77703211, Int.negSucc 290415350,
    Int.ofNat 56169733, Int.negSucc 158344275, Int.negSucc 412106978, Int.ofNat 64905175, Int.ofNat 371199972, Int.ofNat 56792644, Int.negSucc 100486467, Int.ofNat 16258013,
    Int.ofNat 6916034, Int.negSucc 67796645, Int.negSucc 32531723, Int.ofNat 33082804, Int.ofNat 30658205, Int.negSucc 696628, Int.negSucc 7988809, Int.negSucc 2924262,
    Int.negSucc 1151501, Int.ofNat 254903, Int.ofNat 645564, Int.ofNat 76050, Int.ofNat 124846, Int.ofNat 35250, Int.negSucc 76385, Int.negSucc 1396,
    Int.negSucc 2156, Int.negSucc 3876, Int.ofNat 4096, Int.negSucc 499, Int.ofNat 199, Int.ofNat 188, Int.negSucc 105, Int.ofNat 50,
    Int.negSucc 17, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 99400977677402, Int.negSucc 209635243479412, Int.ofNat 233665045802661, Int.negSucc 247398440381378, Int.ofNat 223543521248324, Int.negSucc 152841949784658, Int.ofNat 57832100318700, Int.ofNat 20862336640661,
    Int.negSucc 55930344319100, Int.ofNat 51054162675972, Int.negSucc 29725870982166, Int.ofNat 12065482685386, Int.negSucc 3738846306217, Int.ofNat 1161373329838, Int.negSucc 340552298425, Int.negSucc 67420143354,
    Int.ofNat 166206046822, Int.negSucc 86050695493, Int.negSucc 143349217, Int.ofNat 44210767048, Int.negSucc 46083707531, Int.ofNat 11358664272, Int.ofNat 20503794579, Int.negSucc 20037524918,
    Int.ofNat 100678397, Int.ofNat 8858942892, Int.negSucc 3733263567, Int.negSucc 1332453298, Int.ofNat 1961737315, Int.ofNat 32243942, Int.negSucc 321289317, Int.negSucc 55540629,
    Int.negSucc 105412272, Int.negSucc 251298801, Int.negSucc 197609421, Int.ofNat 242698975, Int.ofNat 284206306, Int.negSucc 53844670, Int.negSucc 85373072, Int.ofNat 34780351,
    Int.negSucc 21054930, Int.negSucc 71292804, Int.ofNat 264462, Int.ofNat 44991118, Int.ofNat 15624131, Int.negSucc 7642153, Int.negSucc 6128326, Int.negSucc 2679126,
    Int.negSucc 42549, Int.ofNat 946385, Int.ofNat 54294, Int.ofNat 153788, Int.ofNat 184644, Int.negSucc 118789, Int.negSucc 19151, Int.ofNat 8364,
    Int.negSucc 17505, Int.ofNat 8853, Int.negSucc 136, Int.negSucc 684, Int.ofNat 1030, Int.negSucc 477, Int.ofNat 188, Int.negSucc 54,
    Int.ofNat 12, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc3_p3 : List (List Int) := [
  [
    Int.negSucc 57157541110829, Int.ofNat 125101284165844, Int.negSucc 132476955165713, Int.ofNat 92724515533380, Int.ofNat 251649583849, Int.negSucc 99731202846330, Int.ofNat 148368951544660, Int.negSucc 128993879845401,
    Int.ofNat 71939999439573, Int.negSucc 20234709106297, Int.negSucc 4917448671555, Int.ofNat 8575634173300, Int.negSucc 4747720789604, Int.ofNat 1757770089514, Int.negSucc 696993707368, Int.ofNat 329216812785,
    Int.negSucc 73033823968, Int.negSucc 58879626213, Int.ofNat 70539693522, Int.negSucc 32696026217, Int.negSucc 12222847976, Int.ofNat 32073020803, Int.negSucc 17055900782, Int.negSucc 8236208821,
    Int.ofNat 13251827517, Int.negSucc 2430577294, Int.negSucc 4089664726, Int.ofNat 2847115247, Int.ofNat 526567519, Int.negSucc 647384705, Int.ofNat 46788152, Int.negSucc 243259203,
    Int.negSucc 105149998, Int.negSucc 138191086, Int.negSucc 99500130, Int.ofNat 336632972, Int.ofNat 202494356, Int.negSucc 157811341, Int.negSucc 57499598, Int.ofNat 51599388,
    Int.negSucc 51809513, Int.negSucc 54036778, Int.ofNat 31766011, Int.ofNat 38454571, Int.ofNat 3439540, Int.negSucc 10009616, Int.negSucc 6714290, Int.negSucc 62520,
    Int.ofNat 1329405, Int.negSucc 190185, Int.ofNat 275033, Int.ofNat 345810, Int.negSucc 147748, Int.negSucc 17665, Int.ofNat 4322, Int.negSucc 31586,
    Int.ofNat 13227, Int.ofNat 147, Int.negSucc 1270, Int.ofNat 1769, Int.negSucc 698, Int.ofNat 231, Int.negSucc 40, Int.negSucc 1,
    Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 43533466091507, Int.ofNat 90387837913718, Int.negSucc 105695147207796, Int.ofNat 135711136554987, Int.negSucc 162455121155731, Int.ofNat 156783409077732, Int.negSucc 108794579510347, Int.ofNat 41248804739866,
    Int.ofNat 10973101964290, Int.negSucc 30602484270136, Int.ofNat 25575619124017, Int.negSucc 13476569152848, Int.ofNat 5115522179348, Int.negSucc 1645686110527, Int.ofNat 519746148644, Int.negSucc 73993303468,
    Int.negSucc 88153253209, Int.ofNat 70378465607, Int.negSucc 5253098390, Int.negSucc 35133809484, Int.ofNat 34629219326, Int.negSucc 6983230609, Int.negSucc 17208122723, Int.ofNat 14556708896,
    Int.ofNat 1493201126, Int.negSucc 7262960434, Int.ofNat 2712010448, Int.ofNat 2026142711, Int.negSucc 1299417361, Int.negSucc 49850118, Int.negSucc 52499750, Int.negSucc 233469297,
    Int.ofNat 38966333, Int.negSucc 256206187, Int.ofNat 107560131, Int.ofNat 461220104, Int.negSucc 38378517, Int.negSucc 227618464, Int.ofNat 46660263, Int.ofNat 39435690,
    Int.negSucc 84267332, Int.negSucc 21636038, Int.ofNat 52463666, Int.ofNat 28214346, Int.negSucc 10080321, Int.negSucc 12777880, Int.negSucc 1469204, Int.ofNat 1723499,
    Int.ofNat 1542, Int.ofNat 147120, Int.ofNat 456120, Int.negSucc 18149, Int.negSucc 67778, Int.ofNat 6489, Int.negSucc 36777, Int.ofNat 1172,
    Int.ofNat 8720, Int.negSucc 3963, Int.ofNat 2231, Int.negSucc 32, Int.negSucc 312, Int.ofNat 252, Int.negSucc 117, Int.ofNat 40,
    Int.negSucc 10, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 69361190559008, Int.negSucc 153544911143267, Int.ofNat 174309758911369, Int.negSucc 155951024268819, Int.ofNat 81785335142423, Int.ofNat 16216685191310, Int.negSucc 85828130269600, Int.ofNat 99218733284753,
    Int.negSucc 69510783020908, Int.ofNat 30133671504393, Int.negSucc 4850317136101, Int.negSucc 3309647269969, Int.ofNat 2830824660787, Int.negSucc 1127663355995, Int.ofNat 414077198960, Int.negSucc 221289021502,
    Int.ofNat 76515946831, Int.ofNat 28448323375, Int.negSucc 51978829328, Int.ofNat 25241698752, Int.ofNat 8474484829, Int.negSucc 23493584144, Int.ofNat 11770444906, Int.ofNat 6390073460,
    Int.negSucc 8997416105, Int.ofNat 1234414607, Int.ofNat 3692148568, Int.negSucc 1379494037, Int.negSucc 741722332, Int.ofNat 353453516, Int.negSucc 247909510, Int.negSucc 50125226,
    Int.negSucc 138598239, Int.negSucc 143965959, Int.ofNat 465901312, Int.ofNat 246128547, Int.negSucc 302479810, Int.negSucc 98196367, Int.ofNat 130064208, Int.negSucc 35920138,
    Int.negSucc 91756337, Int.ofNat 30069538, Int.ofNat 60355004, Int.ofNat 3565753, Int.negSucc 20129834, Int.negSucc 6521061, Int.ofNat 2543173, Int.ofNat 684627,
    Int.negSucc 310192, Int.ofNat 615690, Int.ofNat 159835, Int.negSucc 134980, Int.ofNat 48063, Int.negSucc 58735, Int.negSucc 19639, Int.ofNat 24102,
    Int.negSucc 9745, Int.ofNat 3367, Int.ofNat 1088, Int.negSucc 1227, Int.ofNat 715, Int.negSucc 272, Int.ofNat 74, Int.negSucc 12,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 14307502540827, Int.ofNat 39775321876671, Int.negSucc 45195705035135, Int.negSucc 24872721270, Int.ofNat 91535520553025, Int.negSucc 168752479042161, Int.ofNat 175381304484794, Int.negSucc 113536816175969,
    Int.ofNat 33681070757857, Int.ofNat 17282312248416, Int.negSucc 29316221945626, Int.ofNat 20152578333150, Int.negSucc 8950720632186, Int.ofNat 2941741072781, Int.negSucc 870983171271, Int.ofNat 234400817001,
    Int.ofNat 5238507913, Int.negSucc 54466720346, Int.ofNat 14992464134, Int.ofNat 22370854642, Int.negSucc 27266520064, Int.ofNat 7154212588, Int.ofNat 11707887231, Int.negSucc 10521320062,
    Int.negSucc 251062452, Int.ofNat 5044808556, Int.negSucc 1136633968, Int.negSucc 1490815573, Int.ofNat 453045876, Int.ofNat 129231313, Int.negSucc 319257393, Int.negSucc 117966648,
    Int.negSucc 91090225, Int.ofNat 256006311, Int.ofNat 414819979, Int.negSucc 142845928, Int.negSucc 280275628, Int.ofNat 94124007, Int.ofNat 82430805, Int.negSucc 114150728,
    Int.negSucc 37797874, Int.ofNat 75603286, Int.ofNat 35225763, Int.negSucc 20787307, Int.negSucc 16330918, Int.ofNat 1084263, Int.ofNat 2693940, Int.negSucc 436170,
    Int.ofNat 211464, Int.ofNat 515641, Int.negSucc 119500, Int.ofNat 4429, Int.negSucc 13480, Int.negSucc 66793, Int.ofNat 26978, Int.ofNat 1281,
    Int.negSucc 4917, Int.ofNat 5164, Int.negSucc 1815, Int.ofNat 227, Int.ofNat 245, Int.negSucc 212, Int.ofNat 102, Int.negSucc 36,
    Int.ofNat 9, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 34993779540785, Int.ofNat 72610469121860, Int.negSucc 86347952332560, Int.ofNat 114090834575656, Int.negSucc 136558720258829, Int.ofNat 124298411402354, Int.negSucc 70733180785866, Int.ofNat 3402638049582,
    Int.ofNat 41528644673918, Int.negSucc 50358529642160, Int.ofNat 35804653214245, Int.negSucc 17719268423245, Int.ofNat 6447712330566, Int.negSucc 1850653609186, Int.ofNat 448328688327, Int.negSucc 54008715214,
    Int.negSucc 28343102057, Int.ofNat 1490859072, Int.ofNat 25346945860, Int.negSucc 21119059472, Int.negSucc 328589104, Int.ofNat 15567526420, Int.negSucc 11019109930, Int.negSucc 1436669073,
    Int.ofNat 6480171922, Int.negSucc 1841369479, Int.negSucc 1437116684, Int.ofNat 440381750, Int.ofNat 128429896, Int.negSucc 150573852, Int.negSucc 322976116, Int.negSucc 28321713,
    Int.ofNat 216448292, Int.ofNat 356809058, Int.ofNat 73782942, Int.negSucc 321666376, Int.negSucc 66260302, Int.ofNat 169899593, Int.negSucc 46642596, Int.negSucc 114180483,
    Int.ofNat 44110608, Int.ofNat 76711520, Int.negSucc 2748327, Int.negSucc 31337279, Int.negSucc 4733570, Int.ofNat 6812328, Int.negSucc 913745, Int.negSucc 393806,
    Int.ofNat 1367941, Int.negSucc 522329, Int.ofNat 44603, Int.ofNat 211434, Int.negSucc 268156, Int.ofNat 64509, Int.ofNat 33811, Int.negSucc 39754,
    Int.ofNat 22906, Int.negSucc 5181, Int.negSucc 1472, Int.ofNat 2247, Int.negSucc 1301, Int.ofNat 510, Int.negSucc 144, Int.ofNat 26,
    Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 26215392278414, Int.negSucc 63387172774507, Int.ofNat 80923607486396, Int.negSucc 74796481373147, Int.ofNat 31258831217084, Int.ofNat 31409893123448, Int.negSucc 78288094511787, Int.ofNat 87540164371387,
    Int.negSucc 65088545337304, Int.ofNat 33462314356053, Int.negSucc 10835666945947, Int.ofNat 1158005450036, Int.ofNat 795441660603, Int.negSucc 529498107203, Int.ofNat 241632656010, Int.negSucc 108129394690,
    Int.ofNat 14997306835, Int.ofNat 23405364757, Int.negSucc 11648029372, Int.negSucc 10018453863, Int.ofNat 17478464923, Int.negSucc 7539058624, Int.negSucc 5212542299, Int.ofNat 8697480026,
    Int.negSucc 2520280947, Int.negSucc 1944751269, Int.ofNat 1307466804, Int.negSucc 631245835, Int.ofNat 275374421, Int.negSucc 240985164, Int.negSucc 457531151, Int.ofNat 521479108,
    Int.ofNat 325081647, Int.negSucc 28052441, Int.negSucc 138320684, Int.negSucc 145962439, Int.ofNat 70086078, Int.ofNat 60623934, Int.negSucc 102217831, Int.negSucc 35807807,
    Int.ofNat 88282784, Int.ofNat 39122634, Int.negSucc 37712541, Int.negSucc 16911429, Int.ofNat 7801021, Int.negSucc 350976, Int.ofNat 596999, Int.ofNat 1577770,
    Int.negSucc 1490202, Int.ofNat 577712, Int.ofNat 435700, Int.negSucc 609203, Int.ofNat 173876, Int.ofNat 56756, Int.negSucc 89576, Int.ofNat 52431,
    Int.negSucc 11337, Int.negSucc 4345, Int.ofNat 5614, Int.negSucc 2929, Int.ofNat 936, Int.negSucc 140, Int.negSucc 41, Int.ofNat 41,
    Int.negSucc 18, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10793751038944, Int.negSucc 14923424292136, Int.ofNat 9702283740782, Int.negSucc 29669348039650, Int.ofNat 72865067580782, Int.negSucc 107920594522171, Int.ofNat 105824664692362, Int.negSucc 68366692564407,
    Int.ofNat 22639780722102, Int.ofNat 6547504195090, Int.negSucc 14222959430175, Int.ofNat 10128244247357, Int.negSucc 4597076261992, Int.ofNat 1555461771207, Int.negSucc 465289284955, Int.ofNat 118693974461,
    Int.negSucc 4164447057, Int.negSucc 8018039336, Int.negSucc 8429581412, Int.ofNat 12856459060, Int.negSucc 1661744296, Int.negSucc 9025447676, Int.ofNat 9610216003, Int.negSucc 1363876457,
    Int.negSucc 4334512209, Int.ofNat 3273016040, Int.negSucc 1150656027, Int.negSucc 360048987, Int.ofNat 770548915, Int.negSucc 1159843487, Int.ofNat 551477902, Int.ofNat 772627565,
    Int.negSucc 451760304, Int.negSucc 15897994, Int.ofNat 76071071, Int.negSucc 200880040, Int.ofNat 61515459, Int.ofNat 67742570, Int.negSucc 112550193, Int.ofNat 16891308,
    Int.ofNat 96404552, Int.negSucc 11840410, Int.negSucc 38150484, Int.negSucc 974056, Int.ofNat 3637672, Int.ofNat 3817779, Int.ofNat 778180, Int.negSucc 2915999,
    Int.ofNat 1324379, Int.ofNat 838433, Int.negSucc 1040315, Int.ofNat 240310, Int.ofNat 137750, Int.negSucc 169893, Int.ofNat 82904, Int.negSucc 5433,
    Int.negSucc 17485, Int.ofNat 13434, Int.negSucc 5057, Int.ofNat 564, Int.ofNat 606, Int.negSucc 509, Int.ofNat 243, Int.negSucc 86,
    Int.ofNat 25, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 22730335956917, Int.ofNat 47487711475618, Int.negSucc 54199040528713, Int.ofNat 63347146680840, Int.negSucc 65691512251193, Int.ofNat 51644085476220, Int.negSucc 22844032502159, Int.negSucc 6825640664786,
    Int.ofNat 23335777848985, Int.negSucc 23815067612730, Int.ofNat 15623333720431, Int.negSucc 7329611999199, Int.ofNat 2568004189531, Int.negSucc 710849607690, Int.ofNat 155327652417, Int.negSucc 11089010278,
    Int.negSucc 6775026712, Int.negSucc 3148275527, Int.ofNat 4124165737, Int.ofNat 4253896351, Int.negSucc 8754618128, Int.ofNat 5530861700, Int.ofNat 2459619347, Int.negSucc 6624996543,
    Int.ofNat 3737276770, Int.ofNat 98793276, Int.negSucc 2257484369, Int.ofNat 1982354000, Int.negSucc 1146721498, Int.negSucc 288597355, Int.ofNat 1653320449, Int.negSucc 718010088,
    Int.negSucc 367459894, Int.ofNat 609572990, Int.negSucc 395994377, Int.negSucc 211716965, Int.ofNat 358738015, Int.negSucc 75662100, Int.negSucc 167208360, Int.ofNat 128078914,
    Int.ofNat 70079164, Int.negSucc 57526060, Int.negSucc 29947242, Int.ofNat 8339048, Int.ofNat 13484315, Int.negSucc 651929, Int.negSucc 6509493, Int.ofNat 2717702,
    Int.ofNat 1796182, Int.negSucc 1894436, Int.ofNat 365458, Int.ofNat 313423, Int.negSucc 346561, Int.ofNat 151195, Int.ofNat 6915, Int.negSucc 47693,
    Int.ofNat 31842, Int.negSucc 10138, Int.negSucc 306, Int.ofNat 2355, Int.negSucc 1575, Int.ofNat 680, Int.negSucc 221, Int.ofNat 55,
    Int.negSucc 10, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc3_p4 : List (List Int) := [
  [
    Int.ofNat 69106715175, Int.negSucc 3345665347547, Int.ofNat 8292672917544, Int.negSucc 6025456113463, Int.negSucc 6831122190270, Int.ofNat 23781518738558, Int.negSucc 34130580611239, Int.ofNat 32413598210754,
    Int.negSucc 22027689779531, Int.ofNat 10595384648562, Int.negSucc 3243181981487, Int.ofNat 322308005564, Int.ofNat 256967499377, Int.negSucc 207038366443, Int.ofNat 116883717660, Int.negSucc 45012016196,
    Int.ofNat 2168116495, Int.ofNat 5101670880, Int.ofNat 3431877870, Int.negSucc 5540308239, Int.ofNat 291731131, Int.ofNat 5704322811, Int.negSucc 6394987521, Int.ofNat 1193515260,
    Int.ofNat 2980083794, Int.negSucc 3871381958, Int.ofNat 1684233047, Int.ofNat 357817172, Int.negSucc 1595565809, Int.ofNat 2057125033, Int.negSucc 223052896, Int.negSucc 1164060705,
    Int.ofNat 1023102118, Int.negSucc 211032532, Int.negSucc 703917844, Int.ofNat 584213126, Int.ofNat 147252041, Int.negSucc 417975241, Int.ofNat 79838039, Int.ofNat 214114511,
    Int.negSucc 54699982, Int.negSucc 90274272, Int.ofNat 10317455, Int.ofNat 34887402, Int.negSucc 3810538, Int.negSucc 13058580, Int.ofNat 5426865, Int.ofNat 2871998,
    Int.negSucc 2998539, Int.ofNat 665137, Int.ofNat 397398, Int.negSucc 528937, Int.ofNat 255431, Int.ofNat 331, Int.negSucc 75876, Int.ofNat 52387,
    Int.negSucc 15766, Int.negSucc 1694, Int.ofNat 4468, Int.negSucc 2632, Int.ofNat 963, Int.negSucc 226, Int.ofNat 18, Int.ofNat 12,
    Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 23079057573908, Int.negSucc 49919507327704, Int.ofNat 55391299271879, Int.negSucc 51601844869605, Int.ofNat 34487414602873, Int.negSucc 11384008606463, Int.negSucc 5974851702386, Int.ofNat 11497625468739,
    Int.negSucc 7920878677129, Int.ofNat 2069644963440, Int.ofNat 1344421116885, Int.negSucc 1792341607073, Int.ofNat 975690329460, Int.negSucc 298607759004, Int.ofNat 66566424021, Int.negSucc 35099935163,
    Int.ofNat 20457512761, Int.negSucc 638084858, Int.negSucc 4332460241, Int.negSucc 1132334717, Int.ofNat 5206959406, Int.negSucc 3532308334, Int.negSucc 2278105204, Int.ofNat 4841232255,
    Int.negSucc 3328660630, Int.negSucc 443925010, Int.ofNat 2470465134, Int.negSucc 2126776649, Int.ofNat 1189606836, Int.ofNat 965857515, Int.negSucc 1810223706, Int.ofNat 797049101,
    Int.ofNat 425193616, Int.negSucc 1111271173, Int.ofNat 492784907, Int.ofNat 520222620, Int.negSucc 592689000, Int.negSucc 89930264, Int.ofNat 379846589, Int.negSucc 1401078,
    Int.negSucc 177682779, Int.negSucc 420125, Int.ofNat 68767768, Int.negSucc 5503581, Int.negSucc 22980739, Int.ofNat 8035402, Int.ofNat 4558862, Int.negSucc 3887268,
    Int.ofNat 740969, Int.ofNat 432741, Int.negSucc 618654, Int.ofNat 320651, Int.ofNat 450, Int.negSucc 101207, Int.ofNat 66944, Int.negSucc 15071,
    Int.negSucc 7088, Int.ofNat 7900, Int.negSucc 3524, Int.ofNat 732, Int.ofNat 146, Int.negSucc 206, Int.ofNat 108, Int.negSucc 40,
    Int.ofNat 11, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 19192596571086, Int.ofNat 46445089114215, Int.negSucc 54572528100263, Int.ofNat 35792372811020, Int.ofNat 11421309758315, Int.negSucc 57197750112069, Int.ofNat 70593301776839, Int.negSucc 48807772682492,
    Int.ofNat 14597986927307, Int.ofNat 8660695522729, Int.negSucc 14439514934256, Int.ofNat 10084636906455, Int.negSucc 4538614473880, Int.ofNat 1474741227431, Int.negSucc 420796777368, Int.ofNat 129419980143,
    Int.negSucc 23574567361, Int.negSucc 9994825060, Int.ofNat 5483944665, Int.ofNat 2495941054, Int.negSucc 2419954179, Int.negSucc 2888042128, Int.ofNat 4331518296, Int.negSucc 1315099436,
    Int.negSucc 2713193664, Int.ofNat 3556679607, Int.negSucc 1159346224, Int.negSucc 670704070, Int.ofNat 1986846944, Int.negSucc 1591526957, Int.negSucc 148423620, Int.ofNat 1141154328,
    Int.negSucc 1057845600, Int.ofNat 2154529, Int.ofNat 858166357, Int.negSucc 525543771, Int.negSucc 364040882, Int.ofNat 481209000, Int.ofNat 127647293, Int.negSucc 268728265,
    Int.negSucc 40924754, Int.ofNat 113012895, Int.ofNat 496995, Int.negSucc 37323201, Int.ofNat 8968968, Int.ofNat 7357747, Int.negSucc 4158208, Int.ofNat 444827,
    Int.ofNat 240300, Int.negSucc 487016, Int.ofNat 374056, Int.negSucc 69195, Int.negSucc 82208, Int.ofNat 74298, Int.negSucc 21796, Int.negSucc 5330,
    Int.ofNat 8014, Int.negSucc 3723, Int.ofNat 772, Int.ofNat 159, Int.negSucc 221, Int.ofNat 118, Int.negSucc 47, Int.ofNat 16,
    Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3288248063386, Int.ofNat 4668646746944, Int.negSucc 7905941597777, Int.ofNat 28214154299594, Int.negSucc 57552923338744, Int.ofNat 71024410868435, Int.negSucc 53596210539589, Int.ofNat 16470276281849,
    Int.ofNat 15476454852416, Int.negSucc 27269265009185, Int.ofNat 22223722960049, Int.negSucc 12047309143738, Int.ofNat 4704480304687, Int.negSucc 1421600634641, Int.ofNat 380527825512, Int.negSucc 85214097501,
    Int.negSucc 2452515627, Int.ofNat 11563543624, Int.negSucc 1250781169, Int.negSucc 3121931290, Int.negSucc 79686607, Int.ofNat 1877934823, Int.ofNat 66434233, Int.negSucc 2836896482,
    Int.ofNat 2788147665, Int.ofNat 414763443, Int.negSucc 2103854600, Int.ofNat 2008344775, Int.negSucc 529184493, Int.negSucc 1230702278, Int.ofNat 1410651887, Int.negSucc 461772531,
    Int.negSucc 671366344, Int.ofNat 948461841, Int.negSucc 162719539, Int.negSucc 659984720, Int.ofNat 434693366, Int.ofNat 335802491, Int.negSucc 326984536, Int.negSucc 128121646,
    Int.ofNat 159368374, Int.ofNat 23769304, Int.negSucc 55314572, Int.ofNat 3853687, Int.ofNat 12020804, Int.negSucc 1900467, Int.negSucc 1391906, Int.negSucc 500507,
    Int.ofNat 581592, Int.ofNat 99653, Int.negSucc 288217, Int.ofNat 161546, Int.negSucc 27627, Int.negSucc 23980, Int.ofNat 28494, Int.negSucc 17446,
    Int.ofNat 6213, Int.negSucc 85, Int.negSucc 1568, Int.ofNat 1217, Int.negSucc 571, Int.ofNat 184, Int.negSucc 36, Int.negSucc 0,
    Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 17366101609712, Int.negSucc 44066118378531, Int.ofNat 60584550518840, Int.negSucc 61202805401957, Int.ofNat 34113299791282, Int.ofNat 9302338148200, Int.negSucc 44533301904523, Int.ofNat 54873880853388,
    Int.negSucc 42655539940883, Int.ofNat 22588194565434, Int.negSucc 7479346348960, Int.ofNat 794735496805, Int.ofNat 577507163003, Int.negSucc 358261761118, Int.ofNat 144571928739, Int.negSucc 73820521668,
    Int.ofNat 26974230685, Int.ofNat 2833682250, Int.negSucc 7652869121, Int.ofNat 1418406539, Int.ofNat 1718615210, Int.negSucc 187503775, Int.negSucc 1764202588, Int.ofNat 1411641423,
    Int.ofNat 1461274109, Int.negSucc 2318503842, Int.ofNat 1007834717, Int.ofNat 732643238, Int.negSucc 1700919671, Int.ofNat 944407198, Int.ofNat 384138226, Int.negSucc 1091050480,
    Int.ofNat 655611853, Int.ofNat 343782548, Int.negSucc 814065379, Int.ofNat 219177504, Int.ofNat 561912721, Int.negSucc 313940925, Int.negSucc 259206236, Int.ofNat 193194203,
    Int.ofNat 72490986, Int.negSucc 76308608, Int.negSucc 11629625, Int.ofNat 20889359, Int.ofNat 3487138, Int.negSucc 6107679, Int.negSucc 1239780, Int.ofNat 2763913,
    Int.negSucc 829402, Int.negSucc 502010, Int.ofNat 646751, Int.negSucc 304636, Int.ofNat 14554, Int.ofNat 92393, Int.negSucc 77277, Int.ofNat 31548,
    Int.negSucc 2443, Int.negSucc 6008, Int.ofNat 4807, Int.negSucc 2138, Int.ofNat 595, Int.negSucc 58, Int.negSucc 41, Int.ofNat 31,
    Int.negSucc 13, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 10790997964745, Int.ofNat 34599217635323, Int.negSucc 49762589794497, Int.ofNat 26639363951163, Int.ofNat 37932430310733, Int.negSucc 100644019068679, Int.ofNat 116155953365734, Int.negSucc 80366559561329,
    Int.ofNat 26888278664920, Int.ofNat 9703361209621, Int.negSucc 19780159567517, Int.ofNat 14285073712066, Int.negSucc 6560652418614, Int.ofNat 2182991412141, Int.negSucc 629699859113, Int.ofNat 180992143909,
    Int.negSucc 26533423604, Int.negSucc 16057966313, Int.ofNat 8039547281, Int.ofNat 3315647758, Int.negSucc 3733592311, Int.ofNat 61363836, Int.ofNat 1542399202, Int.ofNat 632214486,
    Int.negSucc 1739859054, Int.ofNat 293426702, Int.ofNat 1314645248, Int.negSucc 1513780652, Int.ofNat 160766929, Int.ofNat 1036824417, Int.negSucc 1068410884, Int.ofNat 92232847,
    Int.ofNat 786951309, Int.negSucc 732170560, Int.negSucc 125884388, Int.ofNat 733059890, Int.negSucc 202473067, Int.negSucc 418952225, Int.ofNat 194929086, Int.ofNat 151637040,
    Int.negSucc 94520026, Int.negSucc 42439305, Int.ofNat 32983294, Int.ofNat 14808363, Int.negSucc 14018431, Int.negSucc 3422313, Int.ofNat 6898953, Int.negSucc 2124078,
    Int.negSucc 1302153, Int.ofNat 1647046, Int.negSucc 695740, Int.negSucc 70811, Int.ofNat 292398, Int.negSucc 192574, Int.ofNat 50441, Int.ofNat 18352,
    Int.negSucc 25898, Int.ofNat 13506, Int.negSucc 3571, Int.negSucc 282, Int.ofNat 842, Int.negSucc 512, Int.ofNat 210, Int.negSucc 66,
    Int.ofNat 17, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4003013636307, Int.ofNat 3986588039267, Int.negSucc 6085485509949, Int.ofNat 33984470567838, Int.negSucc 77499004944699, Int.ofNat 99948116042880, Int.negSucc 77687595892282, Int.ofNat 25462844376557,
    Int.ofNat 20851158532721, Int.negSucc 38754368188024, Int.ofNat 32164220961616, Int.negSucc 17684392994085, Int.ofNat 6982254336408, Int.negSucc 2103757828433, Int.ofNat 544696605692, Int.negSucc 121509069656,
    Int.ofNat 3932980846, Int.ofNat 11842873821, Int.negSucc 254214355, Int.negSucc 4729950557, Int.ofNat 2203298395, Int.ofNat 1271929294, Int.negSucc 1016995240, Int.negSucc 486004539,
    Int.ofNat 209905544, Int.ofNat 780149184, Int.negSucc 845774244, Int.negSucc 295549758, Int.ofNat 1062122344, Int.negSucc 688025341, Int.negSucc 372098233, Int.ofNat 922725932,
    Int.negSucc 471387013, Int.negSucc 415760819, Int.ofNat 779057912, Int.negSucc 52598008, Int.negSucc 555248329, Int.ofNat 169807914, Int.ofNat 246692829, Int.negSucc 107130934,
    Int.negSucc 91194407, Int.ofNat 50008066, Int.ofNat 36044122, Int.negSucc 29513151, Int.negSucc 7350377, Int.ofNat 15875412, Int.negSucc 5432271, Int.negSucc 3052798,
    Int.ofNat 4182908, Int.negSucc 1754188, Int.negSucc 316006, Int.ofNat 874863, Int.negSucc 527415, Int.ofNat 95125, Int.ofNat 92048, Int.negSucc 91974,
    Int.ofNat 40993, Int.negSucc 6865, Int.negSucc 4141, Int.ofNat 4234, Int.negSucc 2163, Int.ofNat 783, Int.negSucc 211, Int.ofNat 39,
    Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9696881528360, Int.negSucc 28329225735176, Int.ofNat 46781044688142, Int.negSucc 55840931654561, Int.ofNat 40920077613315, Int.negSucc 4715507813168, Int.negSucc 33686551561783, Int.ofNat 54132912589389,
    Int.negSucc 50828952363151, Int.ofNat 33507299526718, Int.negSucc 15943793860261, Int.ofNat 5339713273894, Int.negSucc 1170834135522, Int.ofNat 125646883224, Int.ofNat 39725507225, Int.negSucc 46702820203,
    Int.ofNat 19011675718, Int.ofNat 3305168759, Int.negSucc 5664063184, Int.ofNat 763298168, Int.ofNat 2088438739, Int.negSucc 1382329566, Int.negSucc 357645353, Int.ofNat 487711070,
    Int.ofNat 254295458, Int.negSucc 362813311, Int.negSucc 415505539, Int.ofNat 721797514, Int.negSucc 200037755, Int.negSucc 591129610, Int.ofNat 739350808, Int.negSucc 114129063,
    Int.negSucc 539795363, Int.ofNat 636608457, Int.ofNat 91560511, Int.negSucc 588046801, Int.ofNat 108152756, Int.ofNat 320239585, Int.negSucc 99051993, Int.negSucc 149072087,
    Int.ofNat 66435379, Int.ofNat 65689527, Int.negSucc 51833674, Int.negSucc 11788083, Int.ofNat 29041437, Int.negSucc 11374498, Int.negSucc 4952554, Int.ofNat 8068751,
    Int.negSucc 3749478, Int.negSucc 466727, Int.ofNat 1782810, Int.negSucc 1130535, Int.ofNat 207931, Int.ofNat 208985, Int.negSucc 208017, Int.ofNat 89478,
    Int.negSucc 11045, Int.negSucc 12412, Int.ofNat 10675, Int.negSucc 4882, Int.ofNat 1466, Int.negSucc 237, Int.negSucc 34, Int.ofNat 43,
    Int.negSucc 19, Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc3_p5 : List (List Int) := [
  [
    Int.negSucc 3187823193328, Int.ofNat 19358437791422, Int.negSucc 36922529546956, Int.ofNat 21892176809924, Int.ofNat 31410352926088, Int.negSucc 87130751316650, Int.ofNat 104723714833875, Int.negSucc 77406332941835,
    Int.ofNat 31913535656822, Int.ofNat 1676767132626, Int.negSucc 13245065980618, Int.ofNat 10709812895585, Int.negSucc 5177917289640, Int.ofNat 1797328107469, Int.negSucc 539945245830, Int.ofNat 157377303493,
    Int.negSucc 22112764579, Int.negSucc 12964700015, Int.ofNat 5337704671, Int.ofNat 3660468023, Int.negSucc 3430687238, Int.negSucc 345751931, Int.ofNat 1686499929, Int.negSucc 482654413,
    Int.negSucc 549905080, Int.ofNat 59788347, Int.ofNat 405397187, Int.negSucc 76347282, Int.negSucc 513269595, Int.ofNat 518773025, Int.ofNat 104130349, Int.negSucc 516548925,
    Int.ofNat 435964981, Int.ofNat 167908142, Int.negSucc 530804919, Int.ofNat 43679953, Int.ofNat 352679500, Int.negSucc 71712409, Int.negSucc 206159343, Int.ofNat 74426234,
    Int.ofNat 106371836, Int.negSucc 77603350, Int.negSucc 22309947, Int.ofNat 48297711, Int.negSucc 17601772, Int.negSucc 9695225, Int.ofNat 13876246, Int.negSucc 5772280,
    Int.negSucc 1429277, Int.ofNat 3296218, Int.negSucc 1840664, Int.ofNat 148662, Int.ofNat 499737, Int.negSucc 390667, Int.ofNat 126739, Int.ofNat 15185,
    Int.negSucc 40254, Int.ofNat 23402, Int.negSucc 7334, Int.ofNat 480, Int.ofNat 927, Int.negSucc 670, Int.ofNat 294, Int.negSucc 99,
    Int.ofNat 27, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5090683069683, Int.ofNat 5442743936119, Int.negSucc 4598820889627, Int.ofNat 27013208625666, Int.negSucc 65316017093834, Int.ofNat 87173907796208, Int.negSucc 70251152986379, Int.ofNat 25869062148733,
    Int.ofNat 14964617040128, Int.negSucc 31831342449747, Int.ofNat 27223886271044, Int.negSucc 15219520854804, Int.ofNat 6091092100762, Int.negSucc 1858886390619, Int.ofNat 486966234497, Int.negSucc 110625056418,
    Int.ofNat 5593767243, Int.ofNat 9477229455, Int.negSucc 612052301, Int.negSucc 3540281073, Int.ofNat 1110002170, Int.ofNat 1466522497, Int.negSucc 1267211172, Int.negSucc 285729010,
    Int.ofNat 571148677, Int.negSucc 58628528, Int.negSucc 76333727, Int.negSucc 205496909, Int.ofNat 298114763, Int.ofNat 118399430, Int.negSucc 366295657, Int.ofNat 272199389,
    Int.ofNat 108210997, Int.negSucc 382864452, Int.ofNat 38523373, Int.ofNat 287159768, Int.negSucc 35962643, Int.negSucc 223093191, Int.ofNat 63205070, Int.ofNat 149012584,
    Int.negSucc 102908312, Int.negSucc 39152079, Int.ofNat 76605866, Int.negSucc 26364791, Int.negSucc 18829619, Int.ofNat 24452347, Int.negSucc 8937358, Int.negSucc 3924431,
    Int.ofNat 6487788, Int.negSucc 3120383, Int.negSucc 196088, Int.ofNat 1230956, Int.negSucc 793439, Int.ofNat 173329, Int.ofNat 105411, Int.negSucc 117678,
    Int.ofNat 54799, Int.negSucc 10949, Int.negSucc 3906, Int.ofNat 4752, Int.negSucc 2544, Int.ofNat 962, Int.negSucc 279, Int.ofNat 61,
    Int.negSucc 9, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 5530415331485, Int.negSucc 17772971974945, Int.ofNat 32439010216304, Int.negSucc 41792031253912, Int.ofNat 33794429591994, Int.negSucc 7925759726338, Int.negSucc 22725979971563, Int.ofNat 41583708691987,
    Int.negSucc 41731030669355, Int.ofNat 29186234781827, Int.negSucc 14878970254791, Int.ofNat 5501889313905, Int.negSucc 1433847204010, Int.ofNat 242831225877, Int.negSucc 531435213, Int.negSucc 28483847544,
    Int.ofNat 12496384723, Int.ofNat 1871815511, Int.negSucc 3310818287, Int.negSucc 66202871, Int.ofNat 1504240444, Int.negSucc 837868417, Int.negSucc 478794921, Int.ofNat 693581984,
    Int.negSucc 134370129, Int.negSucc 66636043, Int.negSucc 84541118, Int.ofNat 172134585, Int.ofNat 130943027, Int.negSucc 294881920, Int.ofNat 184057933, Int.ofNat 34358333,
    Int.negSucc 237149425, Int.ofNat 74829936, Int.ofNat 148933924, Int.ofNat 10516407, Int.negSucc 186608855, Int.ofNat 15424085, Int.ofNat 186792211, Int.negSucc 112130219,
    Int.negSucc 65010738, Int.ofNat 107613449, Int.negSucc 34102831, Int.negSucc 31053783, Int.ofNat 37842073, Int.negSucc 13021642, Int.negSucc 7194910, Int.ofNat 10877090,
    Int.negSucc 5014948, Int.negSucc 618446, Int.ofNat 2290293, Int.negSucc 1404976, Int.ofNat 247464, Int.ofNat 246474, Int.negSucc 237805, Int.ofNat 100214,
    Int.negSucc 12654, Int.negSucc 12928, Int.ofNat 11169, Int.negSucc 5133, Int.ofNat 1582, Int.negSucc 290, Int.negSucc 11, Int.ofNat 34,
    Int.negSucc 16, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 284781088846, Int.ofNat 9504568568875, Int.negSucc 23977669084138, Int.ofNat 15144140494947, Int.ofNat 22157041390644, Int.negSucc 62594838719024, Int.ofNat 76489246030767, Int.negSucc 57925948738447,
    Int.ofNat 25441263220089, Int.negSucc 731257327193, Int.negSucc 8408162698632, Int.ofNat 7229391318093, Int.negSucc 3590413645685, Int.ofNat 1277301561435, Int.negSucc 393370324005, Int.ofNat 114544191483,
    Int.negSucc 15389519290, Int.negSucc 9287068516, Int.ofNat 3276425172, Int.ofNat 2621388360, Int.negSucc 1976372500, Int.negSucc 674294395, Int.ofNat 1447754600, Int.negSucc 368745031,
    Int.negSucc 363790983, Int.ofNat 209486564, Int.ofNat 116786072, Int.ofNat 69064670, Int.negSucc 311304658, Int.ofNat 213317309, Int.ofNat 7919261, Int.negSucc 219395338,
    Int.ofNat 181068533, Int.ofNat 15077390, Int.negSucc 2628486, Int.negSucc 86288925, Int.negSucc 44974398, Int.ofNat 197761475, Int.negSucc 96443466, Int.negSucc 100971309,
    Int.ofNat 137790805, Int.negSucc 33746120, Int.negSucc 51718376, Int.ofNat 53493268, Int.negSucc 13971873, Int.negSucc 13999741, Int.ofNat 16381322, Int.negSucc 6151082,
    Int.negSucc 2096732, Int.ofNat 3839951, Int.negSucc 1958932, Int.ofNat 78152, Int.ofNat 555498, Int.negSucc 399119, Int.ofNat 119520, Int.ofNat 19092,
    Int.negSucc 39943, Int.ofNat 22204, Int.negSucc 6706, Int.ofNat 357, Int.ofNat 880, Int.negSucc 617, Int.ofNat 269, Int.negSucc 90,
    Int.ofNat 24, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 4640208507783, Int.ofNat 5738277857368, Int.negSucc 4499040277619, Int.ofNat 19226331293606, Int.negSucc 44999024592923, Int.ofNat 59514501101257, Int.negSucc 47403770023694, Int.ofNat 16611002292189,
    Int.ofNat 11405271077167, Int.negSucc 22681585502719, Int.ofNat 19149432068864, Int.negSucc 10647482815118, Int.ofNat 4254169605355, Int.negSucc 1301398370039, Int.ofNat 341820046295, Int.negSucc 76881327522,
    Int.ofNat 3304662396, Int.ofNat 6711319371, Int.negSucc 577519679, Int.negSucc 2020167633, Int.ofNat 416718846, Int.ofNat 1193338668, Int.negSucc 750738613, Int.negSucc 315020584,
    Int.ofNat 593677577, Int.negSucc 212480219, Int.ofNat 66325531, Int.negSucc 197765950, Int.ofNat 137875997, Int.ofNat 65408232, Int.negSucc 264705843, Int.ofNat 275606022,
    Int.negSucc 70379803, Int.negSucc 75824441, Int.ofNat 76500010, Int.negSucc 112182801, Int.ofNat 154701533, Int.negSucc 36215876, Int.negSucc 139118981, Int.ofNat 153044376,
    Int.negSucc 22257625, Int.negSucc 79055085, Int.ofNat 71809069, Int.negSucc 12357706, Int.negSucc 25784917, Int.ofNat 24853756, Int.negSucc 6967037, Int.negSucc 5390520,
    Int.ofNat 6694924, Int.negSucc 2723796, Int.negSucc 480052, Int.ofNat 1247486, Int.negSucc 708225, Int.ofNat 118892, Int.ofNat 112587, Int.negSucc 106914,
    Int.ofNat 46074, Int.negSucc 7837, Int.negSucc 4059, Int.ofNat 4245, Int.negSucc 2188, Int.ofNat 813, Int.negSucc 234, Int.ofNat 52,
    Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3442408957832, Int.negSucc 11779700044962, Int.ofNat 22070997649744, Int.negSucc 27612889758228, Int.ofNat 20188679855584, Int.negSucc 774591031159, Int.negSucc 20352793544235, Int.ofNat 31804615412335,
    Int.negSucc 29944476415725, Int.ofNat 19990033182321, Int.negSucc 9726466024023, Int.ofNat 3384729455955, Int.negSucc 794325064943, Int.ofNat 99450406466, Int.ofNat 19734452086, Int.negSucc 24644691282,
    Int.ofNat 9110983795, Int.ofNat 1441050724, Int.negSucc 2003321333, Int.negSucc 203948671, Int.ofNat 945706584, Int.negSucc 196631145, Int.negSucc 635362707, Int.ofNat 702586663,
    Int.negSucc 253914791, Int.ofNat 5458432, Int.negSucc 46030633, Int.negSucc 47533402, Int.ofNat 235546657, Int.negSucc 325798645, Int.ofNat 243315103, Int.negSucc 8533230,
    Int.negSucc 190355187, Int.ofNat 207294814, Int.negSucc 137671753, Int.ofNat 68646284, Int.ofNat 53334906, Int.negSucc 171937176, Int.ofNat 142044628, Int.ofNat 7838710,
    Int.negSucc 108278227, Int.ofNat 83644705, Int.negSucc 4871759, Int.negSucc 39931999, Int.ofNat 33172012, Int.negSucc 6734517, Int.negSucc 9661043, Int.ofNat 10063626,
    Int.negSucc 3511944, Int.negSucc 1273981, Int.ofNat 2154947, Int.negSucc 1090225, Int.ofNat 90017, Int.ofNat 252337, Int.negSucc 197225, Int.ofNat 72121,
    Int.negSucc 3890, Int.negSucc 12545, Int.ofNat 9169, Int.negSucc 3899, Int.ofNat 1111, Int.negSucc 170, Int.negSucc 25, Int.ofNat 30,
    Int.negSucc 13, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 825879528539, Int.ofNat 5186352958929, Int.negSucc 14813642292149, Int.ofNat 8252102224132, Int.ofNat 17580635907496, Int.negSucc 44759768333725, Int.ofNat 52962080616071, Int.negSucc 38848129321179,
    Int.ofNat 15869523420961, Int.ofNat 956875694749, Int.negSucc 6691739440340, Int.ofNat 5390121559548, Int.negSucc 2617377333360, Int.ofNat 921298776246, Int.negSucc 280186482951, Int.ofNat 79241750322,
    Int.negSucc 9683556532, Int.negSucc 6554096631, Int.ofNat 2329697854, Int.ofNat 1491902462, Int.negSucc 865315714, Int.negSucc 783234382, Int.ofNat 1043284743, Int.negSucc 188450875,
    Int.negSucc 420620494, Int.ofNat 327782558, Int.negSucc 174436585, Int.ofNat 240019778, Int.negSucc 271732881, Int.ofNat 112828564, Int.ofNat 144762247, Int.negSucc 312611296,
    Int.ofNat 263263405, Int.negSucc 76675492, Int.negSucc 69479305, Int.ofNat 143479296, Int.negSucc 166850880, Int.ofNat 93658887, Int.ofNat 51069260, Int.negSucc 131953251,
    Int.ofNat 83751855, Int.ofNat 12770579, Int.negSucc 57963280, Int.ofNat 38829399, Int.negSucc 1716274, Int.negSucc 16558041, Int.ofNat 13200393, Int.negSucc 2907723,
    Int.negSucc 3069391, Int.ofNat 3273546, Int.negSucc 1234505, Int.negSucc 211149, Int.ofNat 520169, Int.negSucc 292549, Int.ofNat 59316, Int.ofNat 32178,
    Int.negSucc 34888, Int.ofNat 16255, Int.negSucc 3855, Int.negSucc 429, Int.ofNat 931, Int.negSucc 541, Int.ofNat 218, Int.negSucc 69,
    Int.ofNat 18, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3071586150667, Int.ofNat 4352400917091, Int.negSucc 4390779105164, Int.ofNat 13800324127854, Int.negSucc 28828064155889, Int.ofNat 35850928776725, Int.negSucc 26400842235110, Int.ofNat 6472668856444,
    Int.ofNat 10395776390886, Int.negSucc 16172955788020, Int.ofNat 12857616338629, Int.negSucc 6930488565797, Int.ofNat 2711929940176, Int.negSucc 815859766173, Int.ofNat 209693793434, Int.negSucc 44705678979,
    Int.ofNat 787821137, Int.ofNat 4275217528, Int.negSucc 354975347, Int.negSucc 1107572200, Int.ofNat 186357051, Int.ofNat 537355213, Int.negSucc 138926038, Int.negSucc 547299714,
    Int.ofNat 600954105, Int.negSucc 271978380, Int.ofNat 71874297, Int.negSucc 2883795, Int.negSucc 111650441, Int.ofNat 260054320, Int.negSucc 314317415, Int.ofNat 194996404,
    Int.ofNat 36962522, Int.negSucc 200024227, Int.ofNat 207292450, Int.negSucc 122119248, Int.ofNat 6148250, Int.ofNat 103516426, Int.negSucc 137199795, Int.ofNat 64752911,
    Int.ofNat 37241921, Int.negSucc 75107719, Int.ofNat 41375360, Int.ofNat 6829346, Int.negSucc 26054056, Int.ofNat 16885937, Int.negSucc 1200466, Int.negSucc 6218961,
    Int.ofNat 5023446, Int.negSucc 1273982, Int.negSucc 874796, Int.ofNat 1037127, Int.negSucc 448891, Int.ofNat 8123, Int.ofNat 116785, Int.negSucc 82601,
    Int.ofNat 29302, Int.negSucc 2038, Int.negSucc 4568, Int.ofNat 3535, Int.negSucc 1644, Int.ofNat 570, Int.negSucc 153, Int.ofNat 31,
    Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc3_p6 : List (List Int) := [
  [
    Int.ofNat 1793012538070, Int.negSucc 7317212828146, Int.ofNat 14558045547224, Int.negSucc 16927909925485, Int.ofNat 9147612203484, Int.ofNat 5959773010034, Int.negSucc 19672104122943, Int.ofNat 24699406269324,
    Int.negSucc 20534092919940, Int.ofNat 12238766291577, Int.negSucc 5177401299798, Int.ofNat 1421847378689, Int.negSucc 165598793744, Int.negSucc 52718847473, Int.ofNat 45981456654, Int.negSucc 24067435961,
    Int.ofNat 6460455512, Int.ofNat 1722563387, Int.negSucc 1676209089, Int.ofNat 5359091, Int.ofNat 307883914, Int.ofNat 225970720, Int.negSucc 638789504, Int.ofNat 451922178,
    Int.negSucc 10268203, Int.negSucc 202383583, Int.ofNat 217348600, Int.negSucc 244310819, Int.ofNat 269759314, Int.negSucc 192301071, Int.ofNat 17115604, Int.ofNat 174910646,
    Int.negSucc 261391117, Int.ofNat 185224274, Int.negSucc 33178910, Int.negSucc 86130979, Int.ofNat 139459214, Int.negSucc 117306842, Int.ofNat 26269120, Int.ofNat 65737064,
    Int.negSucc 84329245, Int.ofNat 34736901, Int.ofNat 19147068, Int.negSucc 34453908, Int.ofNat 18202011, Int.ofNat 1864173, Int.negSucc 9556440, Int.ofNat 6462580,
    Int.negSucc 994918, Int.negSucc 1703489, Int.ofNat 1577231, Int.negSucc 556963, Int.negSucc 95284, Int.ofNat 226382, Int.negSucc 131274, Int.ofNat 34420,
    Int.ofNat 6364, Int.negSucc 11516, Int.ofNat 6522, Int.negSucc 2330, Int.ofNat 505, Int.negSucc 2, Int.negSucc 56, Int.ofNat 31,
    Int.negSucc 11, Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 456486182136, Int.ofNat 3312228168663, Int.negSucc 8767580563512, Int.ofNat 3163031156323, Int.ofNat 14700707804071, Int.negSucc 32123451934980, Int.ofNat 35751457861378, Int.negSucc 24458453727745,
    Int.ofNat 8240323308243, Int.ofNat 2741934649178, Int.negSucc 5779264893666, Int.ofNat 4199347982501, Int.negSucc 1951939362503, Int.ofNat 666419314216, Int.negSucc 195357916202, Int.ofNat 52503473467,
    Int.negSucc 5687858362, Int.negSucc 4568064343, Int.ofNat 1624377713, Int.ofNat 846558314, Int.negSucc 533237483, Int.negSucc 374431755, Int.ofNat 405461654, Int.ofNat 191325782,
    Int.negSucc 515290255, Int.ofNat 366906412, Int.negSucc 152576829, Int.ofNat 70264803, Int.ofNat 3748739, Int.negSucc 131337652, Int.ofNat 237437785, Int.negSucc 232448283,
    Int.ofNat 95389949, Int.ofNat 78280990, Int.negSucc 162407812, Int.ofNat 137766898, Int.negSucc 61239936, Int.negSucc 26296832, Int.ofNat 86695219, Int.negSucc 79574047,
    Int.ofNat 18124900, Int.ofNat 35328781, Int.negSucc 41506045, Int.ofNat 15429379, Int.ofNat 8347638, Int.negSucc 13772309, Int.ofNat 6884601, Int.ofNat 573129,
    Int.negSucc 3142744, Int.ofNat 2065008, Int.negSucc 370675, Int.negSucc 419063, Int.ofNat 405627, Int.negSucc 158670, Int.negSucc 621, Int.ofNat 40294,
    Int.negSucc 27222, Int.ofNat 9658, Int.negSucc 1007, Int.negSucc 1144, Int.ofNat 953, Int.negSucc 459, Int.ofNat 167, Int.negSucc 50,
    Int.ofNat 12, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1347575576346, Int.ofNat 2261537074496, Int.negSucc 3595429295655, Int.ofNat 9909140247830, Int.negSucc 18078285256578, Int.ofNat 20279981198350, Int.negSucc 12709916308266, Int.ofNat 71949522313,
    Int.ofNat 9398669685773, Int.negSucc 11608527088697, Int.ofNat 8543552351150, Int.negSucc 4402074865234, Int.ofNat 1663340638317, Int.negSucc 482746468418, Int.ofNat 117783451685, Int.negSucc 22935204692,
    Int.negSucc 191371444, Int.ofNat 2066096863, Int.ofNat 146559420, Int.negSucc 833154642, Int.ofNat 332282508, Int.ofNat 39294845, Int.ofNat 150000437, Int.negSucc 400679864,
    Int.ofNat 285980596, Int.negSucc 1550765, Int.negSucc 154431164, Int.ofNat 188956552, Int.negSucc 195832367, Int.ofNat 177487215, Int.negSucc 103358137, Int.negSucc 26053282,
    Int.ofNat 149902474, Int.negSucc 178293894, Int.ofNat 99057174, Int.ofNat 8394590, Int.negSucc 77827892, Int.ofNat 93206147, Int.negSucc 56657386, Int.negSucc 6948180,
    Int.ofNat 49116076, Int.negSucc 43086569, Int.ofNat 9208286, Int.ofNat 16074437, Int.negSucc 18070469, Int.ofNat 6742419, Int.ofNat 2961066, Int.negSucc 5182247,
    Int.ofNat 2697120, Int.negSucc 7512, Int.negSucc 967974, Int.ofNat 700367, Int.negSucc 193420, Int.negSucc 70357, Int.ofNat 103347, Int.negSucc 54837,
    Int.ofNat 13907, Int.ofNat 2377, Int.negSucc 4518, Int.ofNat 2715, Int.negSucc 1113, Int.ofNat 346, Int.negSucc 81, Int.ofNat 12,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 768456438310, Int.negSucc 4382090740132, Int.ofNat 9477031957266, Int.negSucc 9990969931187, Int.ofNat 2631457837183, Int.ofNat 8966082235033, Int.negSucc 17578330069544, Int.ofNat 18720364299780,
    Int.negSucc 13648256749073, Int.ofNat 6948213606117, Int.negSucc 2230602783591, Int.ofNat 212450511113, Int.ofNat 200078620631, Int.negSucc 134302993945, Int.ofNat 57124264650, Int.negSucc 21730133125,
    Int.ofNat 4309745057, Int.ofNat 1865627662, Int.negSucc 1336696028, Int.negSucc 20906021, Int.ofNat 226888652, Int.ofNat 112885425, Int.negSucc 267488423, Int.ofNat 46465750,
    Int.ofNat 232700217, Int.negSucc 282386765, Int.ofNat 190066957, Int.negSucc 114598903, Int.ofNat 52634823, Int.ofNat 33241964, Int.negSucc 120579262, Int.ofNat 165262518,
    Int.negSucc 129305042, Int.ofNat 24173753, Int.ofNat 72397787, Int.negSucc 102030509, Int.ofNat 74728313, Int.negSucc 21114371, Int.negSucc 32514840, Int.ofNat 55611178,
    Int.negSucc 35841987, Int.negSucc 1923866, Int.ofNat 23404302, Int.negSucc 19301163, Int.ofNat 4152156, Int.ofNat 5964570, Int.negSucc 6688027, Int.ofNat 2663703,
    Int.ofNat 690875, Int.negSucc 1548548, Int.ofNat 898661, Int.negSucc 133345, Int.negSucc 186469, Int.ofNat 171778, Int.negSucc 70738, Int.ofNat 6536,
    Int.ofNat 11729, Int.negSucc 9401, Int.ofNat 4095, Int.negSucc 1084, Int.ofNat 65, Int.ofNat 107, Int.negSucc 72, Int.ofNat 30,
    Int.negSucc 9, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 358412458017, Int.ofNat 1693903507799, Int.negSucc 4388010706433, Int.negSucc 122095613791, Int.ofNat 11911670760023, Int.negSucc 22344551715801, Int.ofNat 23126197541756, Int.negSucc 14426774902374,
    Int.ofNat 3401836695735, Int.ofNat 3390416308514, Int.negSucc 4700423487928, Int.ofNat 3137595493782, Int.negSucc 1398760848090, Int.ofNat 462771746266, Int.negSucc 130512069614, Int.ofNat 33277861830,
    Int.negSucc 3283557035, Int.negSucc 2731195429, Int.ofNat 775788545, Int.ofNat 726247712, Int.negSucc 520448670, Int.negSucc 30805307, Int.ofNat 71894126, Int.ofNat 214600809,
    Int.negSucc 301772283, Int.ofNat 121498582, Int.ofNat 52100824, Int.negSucc 106597261, Int.ofNat 115426047, Int.negSucc 121938391, Int.ofNat 106273775, Int.negSucc 47257011,
    Int.negSucc 43652610, Int.ofNat 108464189, Int.negSucc 98319138, Int.ofNat 36617847, Int.ofNat 21905864, Int.negSucc 51900838, Int.ofNat 49873216, Int.negSucc 20339864,
    Int.negSucc 14863916, Int.ofNat 29004938, Int.negSucc 17751893, Int.negSucc 950270, Int.ofNat 10181371, Int.negSucc 7863378, Int.ofNat 1544780, Int.ofNat 2246337,
    Int.negSucc 2364083, Int.ofNat 903581, Int.ofNat 198443, Int.negSucc 456602, Int.ofNat 266553, Int.negSucc 53819, Int.negSucc 36456, Int.ofNat 39916,
    Int.negSucc 19328, Int.ofNat 4590, Int.ofNat 831, Int.negSucc 1477, Int.ofNat 885, Int.negSucc 373, Int.ofNat 125, Int.negSucc 34,
    Int.ofNat 8, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 260547889799, Int.ofNat 906367066554, Int.negSucc 2894370244610, Int.ofNat 6944648793057, Int.negSucc 10509262982812, Int.ofNat 9693733866370, Int.negSucc 3698193334901, Int.negSucc 3827444175245,
    Int.ofNat 8303803172562, Int.negSucc 8233756752471, Int.ofNat 5482129089195, Int.negSucc 2639561244781, Int.ofNat 940412342189, Int.negSucc 255294650622, Int.ofNat 56195806882, Int.negSucc 9029853102,
    Int.negSucc 463832933, Int.ofNat 574019650, Int.ofNat 373336351, Int.negSucc 490161545, Int.ofNat 188580904, Int.ofNat 8935534, Int.ofNat 40328712, Int.negSucc 95308622,
    Int.negSucc 8805055, Int.ofNat 135848609, Int.negSucc 160986056, Int.ofNat 117742099, Int.negSucc 62580089, Int.ofNat 9698765, Int.ofNat 39445552, Int.negSucc 81362978,
    Int.ofNat 95961688, Int.negSucc 60136586, Int.negSucc 5976502, Int.ofNat 52696994, Int.negSucc 57997518, Int.ofNat 33940285, Int.ofNat 388988, Int.negSucc 26295798,
    Int.ofNat 29385874, Int.negSucc 12401287, Int.negSucc 6678245, Int.ofNat 13392404, Int.negSucc 8079882, Int.negSucc 33605, Int.ofNat 3938198, Int.negSucc 3151739,
    Int.ofNat 789020, Int.ofNat 661695, Int.negSucc 800751, Int.ofNat 367023, Int.negSucc 9051, Int.negSucc 105572, Int.ofNat 79746, Int.negSucc 30232,
    Int.ofNat 2516, Int.ofNat 4936, Int.negSucc 4035, Int.ofNat 1933, Int.negSucc 671, Int.ofNat 171, Int.negSucc 27, Int.negSucc 0,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 64115491535, Int.negSucc 1768193064237, Int.ofNat 4728382691617, Int.negSucc 3726795852280, Int.negSucc 2736184780922, Int.ofNat 10743455339622, Int.negSucc 14818674670929, Int.ofNat 12940533191373,
    Int.negSucc 7563368625709, Int.ofNat 2543990386437, Int.ofNat 91696929922, Int.negSucc 681388940385, Int.ofNat 445500006114, Int.negSucc 179147814697, Int.ofNat 58979072385, Int.negSucc 18207353261,
    Int.ofNat 2848819508, Int.ofNat 1458742523, Int.negSucc 759822606, Int.negSucc 243619702, Int.ofNat 324626260, Int.negSucc 46105292, Int.negSucc 59984665, Int.negSucc 70763016,
    Int.ofNat 180607084, Int.negSucc 127518083, Int.ofNat 19863113, Int.ofNat 37667836, Int.negSucc 57743854, Int.ofNat 69790173, Int.negSucc 72071631, Int.ofNat 53701938,
    Int.negSucc 8617914, Int.negSucc 43597833, Int.ofNat 64209078, Int.negSucc 43390902, Int.ofNat 7395793, Int.ofNat 20111382, Int.negSucc 30998792, Int.ofNat 23145076,
    Int.negSucc 3206201, Int.negSucc 12908773, Int.ofNat 14608339, Int.negSucc 5783873, Int.negSucc 2891351, Int.ofNat 5403318, Int.negSucc 3080365, Int.ofNat 48011,
    Int.ofNat 1268270, Int.negSucc 998529, Int.ofNat 285176, Int.ofNat 133432, Int.negSucc 189740, Int.ofNat 97611, Int.negSucc 17468, Int.negSucc 12527,
    Int.ofNat 12873, Int.negSucc 6201, Int.ofNat 1685, Int.negSucc 10, Int.negSucc 272, Int.ofNat 179, Int.negSucc 77, Int.ofNat 26,
    Int.negSucc 7, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 205929484093, Int.ofNat 1159244712435, Int.negSucc 1389456789963, Int.negSucc 1879966404538, Int.ofNat 7736229618065, Int.negSucc 11492530145482, Int.ofNat 9722239131855, Int.negSucc 3810970200994,
    Int.negSucc 1885795323751, Int.ofNat 4357022191426, Int.negSucc 3808860161833, Int.ofNat 2161317035397, Int.negSucc 874649763779, Int.ofNat 267379562657, Int.negSucc 69061416526, Int.ofNat 15881313187,
    Int.negSucc 1334964219, Int.negSucc 1143279406, Int.ofNat 170302675, Int.ofNat 459558280, Int.negSucc 295755099, Int.negSucc 8998902, Int.ofNat 47947142, Int.ofNat 61098006,
    Int.negSucc 63152365, Int.negSucc 35733598, Int.ofNat 96963650, Int.negSucc 85312664, Int.ofNat 48903713, Int.negSucc 19514931, Int.negSucc 3393685, Int.ofNat 28590870,
    Int.negSucc 51361473, Int.ofNat 50186178, Int.negSucc 18600770, Int.negSucc 17761020, Int.ofNat 33296015, Int.negSucc 27189114, Int.ofNat 10374282, Int.ofNat 7359666,
    Int.negSucc 16727458, Int.ofNat 13068841, Int.negSucc 2009574, Int.negSucc 6140823, Int.ofNat 6637787, Int.negSucc 2478239, Int.negSucc 1188073, Int.ofNat 2093144,
    Int.negSucc 1143856, Int.ofNat 47895, Int.ofNat 390014, Int.negSucc 307993, Int.ofNat 100980, Int.ofNat 18942, Int.negSucc 41897, Int.ofNat 25168,
    Int.negSucc 7897, Int.ofNat 12, Int.ofNat 1612, Int.negSucc 1135, Int.ofNat 514, Int.negSucc 177, Int.ofNat 48, Int.negSucc 10,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHB_ccc3_p7 : List (List Int) := [
  [
    Int.negSucc 230839550722, Int.ofNat 1019691277380, Int.negSucc 2072856358143, Int.ofNat 2298789685066, Int.negSucc 867349107893, Int.negSucc 1730094728129, Int.ofNat 4016554126377, Int.negSucc 4755707368981,
    Int.ofNat 3881857341386, Int.negSucc 2303554058780, Int.ofNat 979477843355, Int.negSucc 275854850958, Int.ofNat 38459836028, Int.ofNat 4904893012, Int.negSucc 5861970134, Int.ofNat 3488625055,
    Int.negSucc 1094893284, Int.negSucc 281547597, Int.ofNat 368170767, Int.negSucc 58044085, Int.negSucc 92576085, Int.ofNat 60838303, Int.ofNat 3204676, Int.ofNat 14279532,
    Int.negSucc 71974046, Int.ofNat 79953964, Int.negSucc 39224284, Int.negSucc 1067013, Int.ofNat 23105201, Int.negSucc 33980782, Int.ofNat 38706500, Int.negSucc 35746871,
    Int.ofNat 19051687, Int.ofNat 9398894, Int.negSucc 30911586, Int.ofNat 30436874, Int.negSucc 14196364, Int.negSucc 3427831, Int.ofNat 14491440, Int.negSucc 15838545,
    Int.ofNat 7932567, Int.ofNat 2733258, Int.negSucc 8107132, Int.ofNat 6102501, Int.negSucc 992380, Int.negSucc 2321148, Int.ofNat 2453392, Int.negSucc 970996,
    Int.negSucc 256544, Int.ofNat 583551, Int.negSucc 355043, Int.ofNat 70241, Int.ofNat 59187, Int.negSucc 63616, Int.ofNat 30074, Int.negSucc 5782,
    Int.negSucc 2715, Int.ofNat 3075, Int.negSucc 1592, Int.ofNat 548, Int.negSucc 119, Int.ofNat 3, Int.ofNat 10, Int.negSucc 6,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10533077933, Int.negSucc 384082720144, Int.ofNat 702109752761, Int.ofNat 257069588651, Int.negSucc 2390639650121, Int.ofNat 4115531195247, Int.negSucc 4028889227116, Int.ofNat 2298723945241,
    Int.negSucc 287697323809, Int.negSucc 852755328058, Int.ofNat 978149645042, Int.negSucc 616789090198, Int.ofNat 265478574727, Int.negSucc 84986033529, Int.ofNat 23221275796, Int.negSucc 5884439561,
    Int.ofNat 634933309, Int.ofNat 459096304, Int.negSucc 118312856, Int.negSucc 173167426, Int.ofNat 141320048, Int.negSucc 19917552, Int.negSucc 9727013, Int.negSucc 31333032,
    Int.ofNat 38729712, Int.ofNat 2668232, Int.negSucc 38462739, Int.ofNat 42825089, Int.negSucc 31079162, Int.ofNat 18684994, Int.negSucc 6919884, Int.negSucc 7329144,
    Int.ofNat 22392280, Int.negSucc 28191552, Int.ofNat 17598942, Int.ofNat 988285, Int.negSucc 13554578, Int.ofNat 15635572, Int.negSucc 10248938, Int.ofNat 1256710,
    Int.ofNat 6458212, Int.negSucc 8254597, Int.ofNat 4226219, Int.ofNat 977066, Int.negSucc 3275196, Int.ofNat 2382177, Int.negSucc 463067, Int.negSucc 672933,
    Int.ofNat 732024, Int.negSucc 318408, Int.negSucc 13824, Int.ofNat 114171, Int.negSucc 79980, Int.ofNat 26281, Int.ofNat 1632, Int.negSucc 7251,
    Int.ofNat 4626, Int.negSucc 1712, Int.ofNat 320, Int.ofNat 62, Int.negSucc 82, Int.ofNat 41, Int.negSucc 14, Int.ofNat 4,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 248215506625, Int.negSucc 497674749251, Int.ofNat 525191142295, Int.negSucc 577626364562, Int.ofNat 548418827408, Int.negSucc 318064377852, Int.negSucc 74920010245, Int.ofNat 427400268019,
    Int.negSucc 558058385630, Int.ofNat 462292231394, Int.negSucc 273991033942, Int.ofNat 120278311787, Int.negSucc 40417608915, Int.ofNat 11338766888, Int.negSucc 2833087213, Int.ofNat 354451237,
    Int.ofNat 155173142, Int.negSucc 14716448, Int.negSucc 99439339, Int.ofNat 66866693, Int.negSucc 864318, Int.negSucc 20401200, Int.ofNat 8032018, Int.negSucc 7422254,
    Int.ofNat 25575234, Int.negSucc 35836834, Int.ofNat 26514477, Int.negSucc 9285826, Int.negSucc 4464132, Int.ofNat 13219169, Int.negSucc 18430717, Int.ofNat 19516765,
    Int.negSucc 14025249, Int.ofNat 1726837, Int.ofNat 10767135, Int.negSucc 15260069, Int.ofNat 11001833, Int.negSucc 3067242, Int.negSucc 4087898, Int.ofNat 7694420,
    Int.negSucc 6349100, Int.ofNat 1650823, Int.ofNat 2487973, Int.negSucc 3461394, Int.ofNat 1865796, Int.ofNat 88422, Int.negSucc 955452, Int.ofNat 765187,
    Int.negSucc 240505, Int.negSucc 93639, Int.ofNat 155521, Int.negSucc 88400, Int.ofNat 20293, Int.ofNat 8944, Int.negSucc 11391, Int.ofNat 5972,
    Int.negSucc 1762, Int.ofNat 68, Int.ofNat 255, Int.negSucc 175, Int.ofNat 75, Int.negSucc 24, Int.ofNat 6, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 65137692184, Int.negSucc 133136163090, Int.ofNat 141626349701, Int.negSucc 157391878537, Int.ofNat 182404052914, Int.negSucc 209579309076, Int.ofNat 219648608626, Int.negSucc 195995751610,
    Int.ofNat 142676700714, Int.negSucc 82514981383, Int.ofNat 37293113287, Int.negSucc 13213926885, Int.ofNat 3853901739, Int.negSucc 965813755, Int.ofNat 133998488, Int.ofNat 37939084,
    Int.negSucc 2747683, Int.negSucc 24693577, Int.ofNat 5011082, Int.ofNat 20297561, Int.negSucc 27397721, Int.ofNat 21369485, Int.negSucc 16803682, Int.ofNat 17104435,
    Int.negSucc 12933507, Int.ofNat 1964918, Int.ofNat 9604297, Int.negSucc 15896151, Int.ofNat 16572520, Int.negSucc 13409227, Int.ofNat 7422615, Int.ofNat 374527,
    Int.negSucc 8140605, Int.ofNat 12476007, Int.negSucc 10595262, Int.ofNat 4009986, Int.ofNat 2751603, Int.negSucc 6512487, Int.ofNat 6511232, Int.negSucc 3425469,
    Int.negSucc 695654, Int.ofNat 3219549, Int.negSucc 2992523, Int.ofNat 1103395, Int.ofNat 571621, Int.negSucc 1078982, Int.ofNat 693142, Int.negSucc 134568,
    Int.negSucc 161150, Int.ofNat 179565, Int.negSucc 87794, Int.ofNat 12289, Int.ofNat 15634, Int.negSucc 14744, Int.ofNat 6940, Int.negSucc 1705,
    Int.negSucc 197, Int.ofNat 446, Int.negSucc 266, Int.ofNat 108, Int.negSucc 33, Int.ofNat 8, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 43263319848, Int.ofNat 85820603605, Int.negSucc 83603458876, Int.ofNat 79602066219, Int.negSucc 73234575392, Int.ofNat 63564554593, Int.negSucc 50167908206, Int.ofNat 34513578681,
    Int.negSucc 19889196351, Int.ofNat 9299855668, Int.negSucc 3472934552, Int.ofNat 1051884237, Int.negSucc 257143770, Int.ofNat 27520202, Int.ofNat 21947217, Int.negSucc 15213734,
    Int.ofNat 9600227, Int.negSucc 14614313, Int.ofNat 18961808, Int.negSucc 16650874, Int.ofNat 9892656, Int.negSucc 3586637, Int.negSucc 1159100, Int.ofNat 5891209,
    Int.negSucc 10994428, Int.ofNat 13779664, Int.negSucc 12551296, Int.ofNat 8095001, Int.negSucc 2247319, Int.negSucc 3441584, Int.ofNat 7756081, Int.negSucc 9567313,
    Int.ofNat 8144494, Int.negSucc 3691738, Int.negSucc 1805306, Int.ofNat 5507230, Int.negSucc 6012732, Int.ofNat 3885744, Int.negSucc 587995, Int.negSucc 2195891,
    Int.ofNat 3129824, Int.negSucc 2107659, Int.ofNat 313019, Int.ofNat 898041, Int.negSucc 1046128, Int.ofNat 543466, Int.negSucc 19786, Int.negSucc 209087,
    Int.ofNat 185071, Int.negSucc 78666, Int.ofNat 2956, Int.ofNat 21186, Int.negSucc 17018, Int.ofNat 7415, Int.negSucc 1522, Int.negSucc 465,
    Int.ofNat 621, Int.negSucc 349, Int.ofNat 138, Int.negSucc 42, Int.ofNat 10, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 9947915333, Int.negSucc 19456940855, Int.ofNat 18159794971, Int.negSucc 16072282279, Int.ofNat 13320770779, Int.negSucc 10128355874, Int.ofNat 6862642070, Int.negSucc 4003265621,
    Int.ofNat 1940594919, Int.negSucc 758166650, Int.ofNat 232267984, Int.negSucc 48657514, Int.negSucc 4244161, Int.ofNat 14576483, Int.negSucc 11316479, Int.ofNat 7842950,
    Int.negSucc 5922361, Int.ofNat 3799456, Int.ofNat 175455, Int.negSucc 4392448, Int.ofNat 7716656, Int.negSucc 9421083, Int.ofNat 9789750, Int.negSucc 9051382,
    Int.ofNat 6630451, Int.negSucc 2769576, Int.negSucc 1659310, Int.ofNat 5309895, Int.negSucc 7337216, Int.ofNat 7363517, Int.negSucc 5417431, Int.ofNat 2056724,
    Int.ofNat 1704321, Int.negSucc 4512955, Int.ofNat 5210138, Int.negSucc 3715756, Int.ofNat 1078892, Int.ofNat 1371566, Int.negSucc 2659273, Int.ofNat 2422653,
    Int.negSucc 1096936, Int.negSucc 325759, Int.ofNat 1025886, Int.negSucc 887216, Int.ofNat 354123, Int.ofNat 83835, Int.negSucc 232822, Int.ofNat 173441,
    Int.negSucc 62926, Int.negSucc 6646, Int.ofNat 25163, Int.negSucc 18053, Int.ofNat 7352, Int.negSucc 1214, Int.negSucc 720, Int.ofNat 768,
    Int.negSucc 416, Int.ofNat 163, Int.negSucc 49, Int.ofNat 11, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1476334367, Int.ofNat 2856166780, Int.negSucc 2579523241, Int.ofNat 2159296205, Int.negSucc 1653827737, Int.ofNat 1135420913, Int.negSucc 679905396, Int.ofNat 342791098,
    Int.negSucc 140183913, Int.ofNat 43691830, Int.negSucc 8937305, Int.negSucc 666036, Int.ofNat 849029, Int.ofNat 1000889, Int.negSucc 3446316, Int.ofNat 4816237,
    Int.negSucc 6242374, Int.ofNat 7209162, Int.negSucc 7688192, Int.ofNat 7222336, Int.negSucc 5729958, Int.ofNat 3633041, Int.negSucc 1013801, Int.negSucc 1624211,
    Int.ofNat 4090049, Int.negSucc 5692924, Int.ofNat 6049696, Int.negSucc 5045905, Int.ofNat 2943718, Int.negSucc 299549, Int.negSucc 2210285, Int.ofNat 3870580,
    Int.negSucc 4195073, Int.ofNat 3099336, Int.negSucc 1081353, Int.negSucc 942538, Int.ofNat 2168425, Int.negSucc 2272178, Int.ofNat 1433771, Int.negSucc 215970,
    Int.negSucc 711039, Int.ofNat 966212, Int.negSucc 652154, Int.ofNat 164299, Int.ofNat 160443, Int.negSucc 231620, Int.ofNat 148389, Int.negSucc 43422,
    Int.negSucc 15331, Int.ofNat 27283, Int.negSucc 17845, Int.ofNat 6784, Int.negSucc 807, Int.negSucc 945, Int.ofNat 877, Int.negSucc 463,
    Int.ofNat 180, Int.negSucc 55, Int.ofNat 12, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 166223535, Int.negSucc 318550437, Int.ofNat 279957439, Int.negSucc 223709876, Int.ofNat 160853785, Int.negSucc 102036954, Int.ofNat 56446699, Int.negSucc 27059148,
    Int.ofNat 12445628, Int.negSucc 6667713, Int.ofNat 5448870, Int.negSucc 5310885, Int.ofNat 5734123, Int.negSucc 5656949, Int.ofNat 5410580, Int.negSucc 4651683,
    Int.ofNat 3678059, Int.negSucc 2344639, Int.ofNat 722724, Int.ofNat 961474, Int.negSucc 2618960, Int.ofNat 3849564, Int.negSucc 4616572, Int.ofNat 4654946,
    Int.negSucc 3961937, Int.ofNat 2573526, Int.negSucc 736639, Int.negSucc 1128847, Int.ofNat 2626657, Int.negSucc 3382857, Int.ofNat 3230282, Int.negSucc 2231777,
    Int.ofNat 716884, Int.ofNat 803364, Int.negSucc 1800697, Int.ofNat 1984368, Int.negSucc 1430699, Int.ofNat 493452, Int.ofNat 377297, Int.negSucc 828972,
    Int.ofNat 771881, Int.negSucc 397031, Int.ofNat 5795, Int.ofNat 201687, Int.negSucc 208832, Int.ofNat 115146, Int.negSucc 23294, Int.negSucc 22048,
    Int.ofNat 27476, Int.negSucc 16540, Int.ofNat 5816, Int.negSucc 346, Int.negSucc 1124, Int.ofNat 942, Int.negSucc 486, Int.ofNat 188,
    Int.negSucc 57, Int.ofNat 13, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHB_ccc3_p8 : List (List Int) := [
  [
    Int.negSucc 16917761, Int.ofNat 32364951, Int.negSucc 28166530, Int.ofNat 22400467, Int.negSucc 16202702, Int.ofNat 10918925, Int.negSucc 7051463, Int.ofNat 4805860,
    Int.negSucc 3538635, Int.ofNat 2872929, Int.negSucc 2234684, Int.ofNat 1637508, Int.negSucc 846438, Int.ofNat 31372, Int.ofNat 905596, Int.negSucc 1775224,
    Int.ofNat 2606021, Int.negSucc 3248013, Int.ofNat 3646643, Int.negSucc 3703223, Int.ofNat 3359322, Int.negSucc 2638228, Int.ofNat 1576668, Int.negSucc 328919,
    Int.negSucc 948316, Int.ofNat 2011412, Int.negSucc 2664423, Int.ofNat 2757768, Int.negSucc 2278520, Int.ofNat 1340913, Int.negSucc 188141, Int.negSucc 869956,
    Int.ofNat 1545361, Int.negSucc 1667799, Int.ofNat 1261442, Int.negSucc 544283, Int.negSucc 177376, Int.ofNat 643518, Int.negSucc 736258, Int.ofNat 515520,
    Int.negSucc 170238, Int.negSucc 102655, Int.ofNat 207640, Int.negSucc 170986, Int.ofNat 79389, Int.negSucc 5329, Int.negSucc 26119, Int.ofNat 25906,
    Int.negSucc 14400, Int.ofNat 4594, Int.ofNat 116, Int.negSucc 1245, Int.ofNat 961, Int.negSucc 486, Int.ofNat 188, Int.negSucc 57,
    Int.ofNat 13, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1085065, Int.negSucc 2075633, Int.ofNat 1574635, Int.negSucc 1036445, Int.ofNat 304582, Int.ofNat 216929, Int.negSucc 815759, Int.ofNat 1145231,
    Int.negSucc 1625827, Int.ofNat 1878713, Int.negSucc 2320455, Int.ofNat 2519953, Int.negSucc 2845650, Int.ofNat 2900063, Int.negSucc 2962696, Int.ofNat 2755442,
    Int.negSucc 2439522, Int.ofNat 1908669, Int.negSucc 1215836, Int.ofNat 433004, Int.ofNat 432335, Int.negSucc 1196108, Int.ofNat 1842297, Int.negSucc 2197968,
    Int.ofNat 2243053, Int.negSucc 1931608, Int.ofNat 1313730, Int.negSucc 513408, Int.negSucc 318306, Int.ofNat 989884, Int.negSucc 1360741, Int.ofNat 1355849,
    Int.negSucc 1010186, Int.ofNat 457583, Int.ofNat 107749, Int.negSucc 506054, Int.ofNat 640790, Int.negSucc 525622, Int.ofNat 265780, Int.negSucc 2655,
    Int.negSucc 156863, Int.ofNat 185343, Int.negSucc 126116, Int.ofNat 46150, Int.ofNat 8519, Int.negSucc 27353, Int.ofNat 22942, Int.negSucc 11757,
    Int.ofNat 3282, Int.ofNat 529, Int.negSucc 1300, Int.ofNat 935, Int.negSucc 464, Int.ofNat 178, Int.negSucc 54, Int.ofNat 12,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1046148, Int.negSucc 2110298, Int.ofNat 2133715, Int.negSucc 2173069, Int.ofNat 2201962, Int.negSucc 2207679, Int.ofNat 2197890, Int.negSucc 2131672,
    Int.ofNat 2056209, Int.negSucc 1892086, Int.ofNat 1718495, Int.negSucc 1429279, Int.ofNat 1126990, Int.negSucc 708314, Int.ofNat 282697, Int.ofNat 215680,
    Int.negSucc 690827, Int.ofNat 1148861, Int.negSucc 1523682, Int.ofNat 1769630, Int.negSucc 1862304, Int.ofNat 1750734, Int.negSucc 1460257, Int.ofNat 993607,
    Int.negSucc 424260, Int.negSucc 169258, Int.ofNat 691464, Int.negSucc 1042665, Int.ofNat 1169610, Int.negSucc 1049134, Int.ofNat 728611, Int.negSucc 297580,
    Int.negSucc 124182, Int.ofNat 426678, Int.negSucc 544349, Int.ofNat 478161, Int.negSucc 289381, Int.ofNat 70121, Int.ofNat 95587, Int.negSucc 164690,
    Int.ofNat 145785, Int.negSucc 81894, Int.ofNat 19012, Int.ofNat 17368, Int.negSucc 26035, Int.ofNat 19084, Int.negSucc 8953, Int.ofNat 2033,
    Int.ofNat 851, Int.negSucc 1288, Int.ofNat 873, Int.negSucc 426, Int.ofNat 163, Int.negSucc 49, Int.ofNat 11, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 304967, Int.ofNat 626674, Int.negSucc 555662, Int.ofNat 519690, Int.negSucc 388997, Int.ofNat 299389, Int.negSucc 106868, Int.negSucc 33379,
    Int.ofNat 279120, Int.negSucc 458245, Int.ofNat 731856, Int.negSucc 922835, Int.ofNat 1176043, Int.negSucc 1330581, Int.ofNat 1493395, Int.negSucc 1545542,
    Int.ofNat 1543701, Int.negSucc 1431668, Int.ofNat 1223218, Int.negSucc 930397, Int.ofNat 551238, Int.negSucc 149619, Int.negSucc 263593, Int.ofNat 609424,
    Int.negSucc 861230, Int.ofNat 969821, Int.negSucc 924296, Int.ofNat 737138, Int.negSucc 445874, Int.ofNat 116434, Int.ofNat 182039, Int.negSucc 386271,
    Int.ofNat 461365, Int.negSucc 408914, Int.ofNat 266631, Int.negSucc 93630, Int.negSucc 51726, Int.ofNat 131996, Int.negSucc 141044, Int.ofNat 100484,
    Int.negSucc 44127, Int.negSucc 270, Int.ofNat 21353, Int.negSucc 22805, Int.ofNat 14872, Int.negSucc 6287, Int.ofNat 961, Int.ofNat 1059,
    Int.negSucc 1217, Int.ofNat 782, Int.negSucc 375, Int.ofNat 142, Int.negSucc 43, Int.ofNat 9, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 503863, Int.ofNat 1010579, Int.negSucc 1030020, Int.ofNat 1049045, Int.negSucc 1090354, Int.ofNat 1113610, Int.negSucc 1167972, Int.ofNat 1177858,
    Int.negSucc 1226417, Int.ofNat 1200838, Int.negSucc 1215250, Int.ofNat 1131224, Int.negSucc 1079195, Int.ofNat 920583, Int.negSucc 779002, Int.ofNat 548562,
    Int.negSucc 322803, Int.ofNat 54648, Int.ofNat 205190, Int.negSucc 442161, Int.ofNat 644894, Int.negSucc 765160, Int.ofNat 816606, Int.negSucc 762881,
    Int.ofNat 630408, Int.negSucc 426669, Int.ofNat 186050, Int.ofNat 48080, Int.negSucc 242381, Int.ofNat 359182, Int.negSucc 388158, Int.ofNat 332879,
    Int.negSucc 219621, Int.ofNat 85530, Int.ofNat 31362, Int.negSucc 104243, Int.ofNat 124631, Int.negSucc 102362, Int.ofNat 58735, Int.negSucc 15998,
    Int.negSucc 11671, Int.ofNat 21371, Int.negSucc 18475, Int.ofNat 10792, Int.negSucc 3980, Int.ofNat 134, Int.ofNat 1150, Int.negSucc 1099,
    Int.ofNat 673, Int.negSucc 317, Int.ofNat 120, Int.negSucc 36, Int.ofNat 8, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 407142, Int.negSucc 821129, Int.ofNat 793528, Int.negSucc 778212, Int.ofNat 728388, Int.negSucc 686940, Int.ofNat 611506, Int.negSucc 539074,
    Int.ofNat 435054, Int.negSucc 329185, Int.ofNat 197784, Int.negSucc 63142, Int.negSucc 85545, Int.ofNat 232267, Int.negSucc 375429, Int.ofNat 503360,
    Int.negSucc 606069, Int.ofNat 675192, Int.negSucc 699736, Int.ofNat 676388, Int.negSucc 601674, Int.ofNat 481650, Int.negSucc 325568, Int.ofNat 151338,
    Int.ofNat 21854, Int.negSucc 170094, Int.ofNat 276123, Int.negSucc 325035, Int.ofNat 315792, Int.negSucc 255221, Int.ofNat 162088, Int.negSucc 59580,
    Int.negSucc 28883, Int.ofNat 86399, Int.negSucc 106571, Int.ofNat 94226, Int.negSucc 62280, Int.ofNat 26165, Int.ofNat 1902, Int.negSucc 16445,
    Int.ofNat 18715, Int.negSucc 13839, Int.ofNat 7210, Int.negSucc 2156, Int.negSucc 425, Int.ofNat 1136, Int.negSucc 950, Int.ofNat 558,
    Int.negSucc 258, Int.ofNat 97, Int.negSucc 29, Int.ofNat 6, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 38915, Int.negSucc 80535, Int.ofNat 99409, Int.negSucc 120778, Int.ofNat 162186, Int.negSucc 197645, Int.ofNat 259370, Int.negSucc 302208,
    Int.ofNat 377028, Int.negSucc 417649, Int.ofNat 491815, Int.negSucc 517571, Int.ofNat 571209, Int.negSucc 567904, Int.ofNat 579225, Int.negSucc 535267,
    Int.ofNat 489366, Int.negSucc 402454, Int.ofNat 302414, Int.negSucc 186381, Int.ofNat 60110, Int.ofNat 53320, Int.negSucc 159066, Int.ofNat 229739,
    Int.negSucc 271563, Int.ofNat 272527, Int.negSucc 238884, Int.ofNat 178846, Int.negSucc 102452, Int.ofNat 27026, Int.ofNat 36180, Int.negSucc 76400,
    Int.ofNat 90707, Int.negSucc 81948, Int.ofNat 58152, Int.negSucc 29413, Int.ofNat 4633, Int.ofNat 10941, Int.negSucc 16511, Int.ofNat 14713,
    Int.negSucc 9534, Int.ofNat 4336, Int.negSucc 846, Int.negSucc 739, Int.ofNat 1042, Int.negSucc 787, Int.ofNat 445, Int.negSucc 203,
    Int.ofNat 75, Int.negSucc 22, Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 225881, Int.ofNat 457350, Int.negSucc 452927, Int.ofNat 457343, Int.negSucc 454203, Int.ofNat 453234, Int.negSucc 449092, Int.ofNat 437240,
    Int.negSucc 427511, Int.ofNat 399149, Int.negSucc 377769, Int.ofNat 329093, Int.negSucc 290597, Int.ofNat 222278, Int.negSucc 165265, Int.ofNat 84943,
    Int.negSucc 15936, Int.negSucc 61129, Int.ofNat 126065, Int.negSucc 180185, Int.ofNat 219488, Int.negSucc 234277, Int.ofNat 231761, Int.negSucc 203961,
    Int.ofNat 161565, Int.negSucc 106793, Int.ofNat 48386, Int.ofNat 4050, Int.negSucc 45833, Int.ofNat 69979, Int.negSucc 77045, Int.ofNat 68494,
    Int.negSucc 49849, Int.ofNat 27436, Int.negSucc 7209, Int.negSucc 6872, Int.ofNat 13523, Int.negSucc 13875, Int.ofNat 10462, Int.negSucc 5960,
    Int.ofNat 2231, Int.negSucc 9, Int.negSucc 855, Int.ofNat 897, Int.negSucc 625, Int.ofNat 342, Int.negSucc 153, Int.ofNat 56,
    Int.negSucc 16, Int.ofNat 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LHB_ccc3_p9 : List (List Int) := [
  [
    Int.ofNat 131185, Int.negSucc 262089, Int.ofNat 252464, Int.negSucc 242582, Int.ofNat 222479, Int.negSucc 203080, Int.ofNat 172112, Int.negSucc 143574,
    Int.ofNat 102432, Int.negSucc 66297, Int.ofNat 17872, Int.ofNat 22210, Int.negSucc 71946, Int.ofNat 109691, Int.negSucc 151771, Int.ofNat 178818,
    Int.negSucc 203097, Int.ofNat 211222, Int.negSucc 210143, Int.ofNat 195006, Int.negSucc 168212, Int.ofNat 133199, Int.negSucc 90278, Int.ofNat 47629,
    Int.negSucc 5796, Int.negSucc 27638, Int.ofNat 51776, Int.negSucc 63696, Int.ofNat 64048, Int.negSucc 54980, Int.ofNat 39670, Int.negSucc 22366,
    Int.ofNat 6664, Int.ofNat 4785, Int.negSucc 10933, Int.ofNat 12236, Int.negSucc 10204, Int.ofNat 6699, Int.negSucc 3282, Int.ofNat 837,
    Int.ofNat 445, Int.negSucc 830, Int.ofNat 729, Int.negSucc 476, Int.ofNat 252, Int.negSucc 111, Int.ofNat 41, Int.negSucc 12,
    Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8627, Int.negSucc 21889, Int.ofNat 24231, Int.negSucc 34354, Int.ofNat 44374, Int.negSucc 57843, Int.ofNat 75075, Int.negSucc 89082,
    Int.ofNat 111356, Int.negSucc 122468, Int.ofNat 145516, Int.negSucc 150023, Int.ofNat 167764, Int.negSucc 162508, Int.ofNat 168499, Int.negSucc 152128,
    Int.ofNat 142262, Int.negSucc 116435, Int.ofNat 91914, Int.negSucc 61730, Int.ofNat 30286, Int.negSucc 3246, Int.negSucc 23394, Int.ofNat 40009,
    Int.negSucc 52211, Int.ofNat 54756, Int.negSucc 50883, Int.ofNat 41820, Int.negSucc 28942, Int.ofNat 16062, Int.negSucc 4245, Int.negSucc 4271,
    Int.ofNat 9134, Int.negSucc 10487, Int.ofNat 9251, Int.negSucc 6639, Int.ofNat 3787, Int.negSucc 1473, Int.ofNat 22, Int.ofNat 622,
    Int.negSucc 722, Int.ofNat 562, Int.negSucc 348, Int.ofNat 179, Int.negSucc 78, Int.ofNat 28, Int.negSucc 8, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 62824, Int.ofNat 128740, Int.negSucc 125909, Int.ofNat 128394, Int.negSucc 126126, Int.ofNat 126690, Int.negSucc 124659, Int.ofNat 121755,
    Int.negSucc 119014, Int.ofNat 111241, Int.negSucc 106394, Int.ofNat 93059, Int.negSucc 84714, Int.ofNat 66466, Int.negSucc 54024, Int.ofNat 33268,
    Int.negSucc 17821, Int.negSucc 1515, Int.ofNat 16757, Int.negSucc 30360, Int.ofNat 40880, Int.negSucc 45835, Int.ofNat 48076, Int.negSucc 44419,
    Int.ofNat 38366, Int.negSucc 29325, Int.ofNat 19161, Int.negSucc 9686, Int.ofNat 1199, Int.ofNat 4570, Int.negSucc 8001, Int.ofNat 8906,
    Int.negSucc 8010, Int.ofNat 6044, Int.negSucc 3776, Int.ofNat 1788, Int.negSucc 390, Int.negSucc 369, Int.ofNat 625, Int.negSucc 578,
    Int.ofNat 412, Int.negSucc 244, Int.ofNat 123, Int.negSucc 52, Int.ofNat 18, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 46573, Int.negSucc 92458, Int.ofNat 90139, Int.negSucc 86580, Int.ofNat 81091, Int.negSucc 74795, Int.ofNat 66065, Int.negSucc 57312,
    Int.ofNat 45599, Int.negSucc 35021, Int.ofNat 21191, Int.negSucc 9941, Int.negSucc 4354, Int.ofNat 14614, Int.negSucc 27042, Int.ofNat 34430,
    Int.negSucc 42507, Int.ofNat 45485, Int.negSucc 47504, Int.ofNat 45542, Int.negSucc 41521, Int.ofNat 35528, Int.negSucc 27571, Int.ofNat 19784,
    Int.negSucc 11338, Int.ofNat 4526, Int.ofNat 1305, Int.negSucc 5085, Int.ofNat 7107, Int.negSucc 7536, Int.ofNat 6693, Int.negSucc 5169,
    Int.ofNat 3399, Int.negSucc 1792, Int.ofNat 580, Int.ofNat 161, Int.negSucc 491, Int.ofNat 535, Int.negSucc 432, Int.ofNat 288,
    Int.negSucc 164, Int.ofNat 81, Int.negSucc 34, Int.ofNat 12, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14685, Int.ofNat 26770, Int.negSucc 26782, Int.ofNat 22152, Int.negSucc 19231, Int.ofNat 13315, Int.negSucc 7455, Int.ofNat 1199,
    Int.ofNat 7076, Int.negSucc 12541, Int.ofNat 22014, Int.negSucc 25513, Int.ofNat 34297, Int.negSucc 34912, Int.ofNat 40845, Int.negSucc 38295,
    Int.ofNat 39720, Int.negSucc 34607, Int.ofNat 31278, Int.negSucc 24962, Int.ofNat 18486, Int.negSucc 12575, Int.ofNat 5824, Int.negSucc 1564,
    Int.negSucc 2864, Int.ofNat 4929, Int.negSucc 6185, Int.ofNat 6250, Int.negSucc 5352, Int.ofNat 4235, Int.negSucc 2799, Int.ofNat 1578,
    Int.negSucc 597, Int.negSucc 41, Int.ofNat 370, Int.negSucc 463, Int.ofNat 413, Int.negSucc 304, Int.ofNat 192, Int.negSucc 106,
    Int.ofNat 51, Int.negSucc 21, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4107, Int.ofNat 10309, Int.negSucc 9193, Int.ofNat 11838, Int.negSucc 11956, Int.ofNat 14589, Int.negSucc 15968, Int.ofNat 17929,
    Int.negSucc 20295, Int.ofNat 20927, Int.negSucc 23661, Int.ofNat 22479, Int.negSucc 24688, Int.ofNat 21611, Int.negSucc 22378, Int.ofNat 17900,
    Int.negSucc 16701, Int.ofNat 11845, Int.negSucc 8948, Int.ofNat 4899, Int.negSucc 1424, Int.negSucc 1016, Int.ofNat 3620, Int.negSucc 4375,
    Int.ofNat 5225, Int.negSucc 4813, Int.ofNat 4160, Int.negSucc 3261, Int.ofNat 2123, Int.negSucc 1275, Int.ofNat 483, Int.ofNat 2,
    Int.negSucc 287, Int.ofNat 387, Int.negSucc 370, Int.ofNat 293, Int.negSucc 202, Int.ofNat 122, Int.negSucc 65, Int.ofNat 31,
    Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8596, Int.negSucc 17898, Int.ofNat 17041, Int.negSucc 17458, Int.ofNat 16535, Int.negSucc 16489, Int.ofNat 15531, Int.negSucc 14852,
    Int.ofNat 13839, Int.negSucc 12427, Int.ofNat 11310, Int.negSucc 9213, Int.ofNat 7950, Int.negSucc 5423, Int.ofNat 4029, Int.negSucc 1526,
    Int.ofNat 132, Int.ofNat 1817, Int.negSucc 2961, Int.ofNat 3971, Int.negSucc 4574, Int.ofNat 4597, Int.negSucc 4505, Int.ofNat 3861,
    Int.negSucc 3209, Int.ofNat 2379, Int.negSucc 1565, Int.ofNat 913, Int.negSucc 328, Int.negSucc 13, Int.ofNat 242, Int.negSucc 322,
    Int.ofNat 320, Int.negSucc 266, Int.ofNat 195, Int.negSucc 127, Int.ofNat 74, Int.negSucc 39, Int.ofNat 18, Int.negSucc 7,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6509, Int.ofNat 12732, Int.negSucc 12506, Int.ofNat 11754, Int.negSucc 10985, Int.ofNat 9843, Int.negSucc 8541, Int.ofNat 7125,
    Int.negSucc 5370, Int.ofNat 3854, Int.negSucc 1831, Int.ofNat 444, Int.ofNat 1550, Int.negSucc 2567, Int.ofNat 4177, Int.negSucc 4649,
    Int.ofNat 5560, Int.negSucc 5456, Int.ofNat 5536, Int.negSucc 4992, Int.ofNat 4384, Int.negSucc 3642, Int.ofNat 2721, Int.negSucc 2022,
    Int.ofNat 1205, Int.negSucc 697, Int.ofNat 221, Int.ofNat 48, Int.negSucc 205, Int.ofNat 277, Int.negSucc 267, Int.ofNat 231,
    Int.negSucc 176, Int.ofNat 121, Int.negSucc 76, Int.ofNat 43, Int.negSucc 22, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def st_LHB_ccc3_M : List (List Int) := st_LHB_ccc3_p0 ++ st_LHB_ccc3_p1 ++ st_LHB_ccc3_p2 ++ st_LHB_ccc3_p3 ++ st_LHB_ccc3_p4 ++ st_LHB_ccc3_p5 ++ st_LHB_ccc3_p6 ++ st_LHB_ccc3_p7 ++ st_LHB_ccc3_p8 ++ st_LHB_ccc3_p9
def st_LHB_ccc3 : List (List Int) × Nat := (st_LHB_ccc3_M, 1841900047849032958)
private def c2_LHB_3_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 24200171734406170934, Int.negSucc 39573382475169566368, Int.ofNat 18960748528495012624, Int.ofNat 776020021720435553, Int.negSucc 10172761967203408086, Int.ofNat 8773549268830082903, Int.negSucc 2708482410171293340, Int.negSucc 1852629806858204020,
    Int.ofNat 2826592404051911821, Int.negSucc 1606878849484864059, Int.ofNat 242664338924708717, Int.ofNat 355146211115720130, Int.negSucc 351060829369954998, Int.ofNat 178000705941735803, Int.negSucc 60329413301762145, Int.ofNat 15926177476265047,
    Int.negSucc 4252515242818791, Int.ofNat 1063186567892941, Int.ofNat 5401967880355, Int.negSucc 147994806718499, Int.ofNat 19192479587684, Int.ofNat 41058552274081, Int.negSucc 18496210517037, Int.negSucc 10510470821645,
    Int.ofNat 9571284625596, Int.ofNat 3625138846768, Int.negSucc 4850633409945, Int.ofNat 798836778602, Int.ofNat 3604921091913, Int.negSucc 1773869286292, Int.negSucc 665024805226, Int.ofNat 532660826741,
    Int.negSucc 1851328941869, Int.negSucc 582371860224, Int.ofNat 254131877197, Int.negSucc 127459990051, Int.ofNat 1592220127508, Int.ofNat 1473034359476, Int.negSucc 494575561331, Int.negSucc 576228025492,
    Int.negSucc 733326311097, Int.negSucc 1652185582215, Int.negSucc 121278513052, Int.ofNat 2264495118306, Int.ofNat 1451636418730, Int.negSucc 1051648460804, Int.negSucc 1531275436946, Int.negSucc 175594988503,
    Int.ofNat 718596721297, Int.ofNat 465210755511, Int.negSucc 73391356543, Int.negSucc 221383285191, Int.negSucc 86062987282, Int.ofNat 25876448121, Int.ofNat 40001301406, Int.ofNat 14239868007,
    Int.negSucc 3577888952, Int.negSucc 5446522295, Int.negSucc 2321252011, Int.negSucc 191858830, Int.ofNat 376640632, Int.ofNat 238391901, Int.ofNat 78733834, Int.ofNat 5941207,
    Int.negSucc 8333189, Int.negSucc 5908952, Int.negSucc 2545502, Int.negSucc 824596, Int.negSucc 224716, Int.negSucc 51215, Int.negSucc 10324, Int.negSucc 1790,
    Int.negSucc 279, Int.negSucc 38, Int.negSucc 4, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 21731201701922684532, Int.ofNat 31676730450813590822, Int.negSucc 5100143096167649783, Int.negSucc 17749499574320938390, Int.ofNat 24161170965920227291, Int.negSucc 15588984310460782763, Int.ofNat 2788629841129577840, Int.ofNat 4929772828844292404,
    Int.negSucc 5634341987325743011, Int.ofNat 2788989377605014109, Int.negSucc 187421669352539279, Int.negSucc 794967149523922908, Int.ofNat 681394687515400267, Int.negSucc 322504908900914899, Int.ofNat 103053366790265824, Int.negSucc 26100928655472205,
    Int.ofNat 7063057218050118, Int.negSucc 1742637303754339, Int.negSucc 112916740639059, Int.ofNat 290899498870564, Int.negSucc 21627346260474, Int.negSucc 89587982681676, Int.ofNat 32749219276170, Int.ofNat 25536731356024,
    Int.negSucc 21826349434063, Int.negSucc 1632322643673, Int.ofNat 10138364009545, Int.ofNat 202595313813, Int.negSucc 1187003783194, Int.negSucc 379450318413, Int.ofNat 1631373272137, Int.negSucc 1674333702135,
    Int.negSucc 4450810952353, Int.ofNat 869566694622, Int.ofNat 356642072771, Int.negSucc 1519230182847, Int.ofNat 3695239702639, Int.ofNat 3470036162779, Int.negSucc 1394699438678, Int.negSucc 1253704726460,
    Int.negSucc 1382465001793, Int.negSucc 3279352672837, Int.negSucc 156258461933, Int.ofNat 4471028745957, Int.ofNat 2859081861413, Int.negSucc 2063846993347, Int.negSucc 3097188498273, Int.negSucc 341748465860,
    Int.ofNat 1478474126367, Int.ofNat 904841381114, Int.negSucc 157089074265, Int.negSucc 432743927064, Int.negSucc 175949739435, Int.ofNat 53847040595, Int.ofNat 81351272843, Int.ofNat 26676776108,
    Int.negSucc 6690276235, Int.negSucc 10986047036, Int.negSucc 4676693155, Int.negSucc 278707117, Int.ofNat 713020335, Int.ofNat 490671145, Int.ofNat 151265091, Int.ofNat 11828674,
    Int.negSucc 16660418, Int.negSucc 11884657, Int.negSucc 5003225, Int.negSucc 1647907, Int.negSucc 439529, Int.negSucc 101853, Int.negSucc 20106, Int.negSucc 3544,
    Int.negSucc 541, Int.negSucc 75, Int.negSucc 9, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 28666405471055034941, Int.ofNat 56456945545650964316, Int.negSucc 51854135465034505885, Int.ofNat 40481923081965069632, Int.negSucc 23264030926031562033, Int.ofNat 6012370264931060129, Int.ofNat 4964680584655200682, Int.negSucc 7693272940195986901,
    Int.ofNat 5056551205950669079, Int.negSucc 1429124724947415487, Int.negSucc 623867639696486806, Int.ofNat 976209063170095399, Int.negSucc 593853701107077941, Int.ofNat 222297913915267407, Int.negSucc 55161896787679512, Int.ofNat 11576727268375554,
    Int.negSucc 3602370203126336, Int.ofNat 781209468799021, Int.ofNat 371328177675861, Int.negSucc 287831836313709, Int.negSucc 18569124879112, Int.ofNat 90885224133054, Int.negSucc 21838444931036, Int.negSucc 28207295021800,
    Int.ofNat 15700513945516, Int.ofNat 10961208211868, Int.negSucc 9342711433301, Int.ofNat 132420053901, Int.ofNat 7352032214732, Int.negSucc 3058888713793, Int.negSucc 1570143843569, Int.ofNat 749458422009,
    Int.negSucc 3473974566006, Int.negSucc 1000986617050, Int.ofNat 340986769239, Int.negSucc 140605158415, Int.ofNat 3372705365912, Int.ofNat 2783736640442, Int.negSucc 1129913149202, Int.negSucc 1139585015771,
    Int.negSucc 1514137141678, Int.negSucc 3274412201416, Int.negSucc 59999849043, Int.ofNat 4596079789710, Int.ofNat 2756966830179, Int.negSucc 2235446188453, Int.negSucc 3025766306275, Int.negSucc 252220169925,
    Int.ofNat 1462434446884, Int.ofNat 895989873358, Int.negSucc 172822363785, Int.negSucc 443009277614, Int.negSucc 162920927089, Int.ofNat 56705225436, Int.ofNat 79427281170, Int.ofNat 26862922971,
    Int.negSucc 7797793364, Int.negSucc 10866485077, Int.negSucc 4454480697, Int.negSucc 292469497, Int.ofNat 764585517, Int.ofNat 468133034, Int.ofNat 149519547, Int.ofNat 9315478,
    Int.negSucc 17037104, Int.negSucc 11637305, Int.negSucc 4934871, Int.negSucc 1582239, Int.negSucc 426706, Int.negSucc 96487, Int.negSucc 19251, Int.negSucc 3312,
    Int.negSucc 511, Int.negSucc 69, Int.negSucc 8, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 48915490109341144944, Int.negSucc 87490953613949814244, Int.ofNat 60712955730328039324, Int.negSucc 28089278073842193060, Int.ofNat 1227513344769466025, Int.ofNat 12882970868680380544, Int.negSucc 14445837166431733039, Int.ofNat 8957159278736214864,
    Int.negSucc 2688652804454374166, Int.negSucc 889116544966350482, Int.ofNat 1643374784628618228, Int.negSucc 1052698170847284721, Int.ofNat 384648942568861214, Int.negSucc 64487917628234139, Int.negSucc 7598103021341493, Int.ofNat 4486604345592970,
    Int.ofNat 136237348118272, Int.ofNat 303767253962321, Int.negSucc 651614533406330, Int.ofNat 221178989764909, Int.ofNat 92134296861023, Int.negSucc 98823147988272, Int.ofNat 1355354197469, Int.ofNat 37619470674954,
    Int.negSucc 13488231224179, Int.negSucc 8348440207463, Int.ofNat 8530333066269, Int.ofNat 3522820333565, Int.negSucc 1671119753495, Int.negSucc 1791283907373, Int.ofNat 2252302218835, Int.negSucc 1542712153477,
    Int.negSucc 4843598492497, Int.ofNat 1052624258065, Int.ofNat 599835068983, Int.negSucc 1373683410536, Int.ofNat 3750669741649, Int.ofNat 3267291064390, Int.negSucc 1563673332364, Int.negSucc 1296131453402,
    Int.negSucc 1495092521234, Int.negSucc 3202911346147, Int.ofNat 223362360371, Int.ofNat 4600471751877, Int.ofNat 2539602006548, Int.negSucc 2317213268932, Int.negSucc 3004632238595, Int.negSucc 154237373804,
    Int.ofNat 1524996249782, Int.ofNat 839155254861, Int.negSucc 211389372624, Int.negSucc 431918782378, Int.negSucc 156325104042, Int.ofNat 62612534512, Int.ofNat 80268688793, Int.ofNat 23535857814,
    Int.negSucc 8069479064, Int.negSucc 10836642725, Int.negSucc 4317784640, Int.negSucc 104579033, Int.ofNat 739746211, Int.ofNat 469072767, Int.ofNat 137012363, Int.ofNat 6464341,
    Int.negSucc 17271856, Int.negSucc 11506693, Int.negSucc 4702310, Int.negSucc 1513001, Int.negSucc 396706, Int.negSucc 90080, Int.negSucc 17509, Int.negSucc 3020,
    Int.negSucc 454, Int.negSucc 61, Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 21713580888964614414, Int.ofNat 32631207134072931113, Int.negSucc 6851394443157899969, Int.negSucc 18962186752924125478, Int.ofNat 32024487433383270462, Int.negSucc 29352523021033709887, Int.ofNat 17297665998065893269, Int.negSucc 4989143951630065948,
    Int.negSucc 2029257361865911011, Int.ofNat 3543169143255595070, Int.negSucc 2279563365218266920, Int.ofNat 778950136343491830, Int.negSucc 30530467525424359, Int.negSucc 114972644899060460, Int.ofNat 60145065970243277, Int.negSucc 13511013195196806,
    Int.ofNat 1604020531424314, Int.negSucc 1216825038640946, Int.ofNat 832281839226333, Int.negSucc 82053536759926, Int.negSucc 177395342528906, Int.ofNat 82673480358406, Int.ofNat 28949872670303, Int.negSucc 41239398810731,
    Int.ofNat 1333098223298, Int.ofNat 20198567046977, Int.negSucc 6324824566711, Int.negSucc 4080807470702, Int.ofNat 6963015123195, Int.negSucc 1413554716867, Int.negSucc 2030984985220, Int.negSucc 359177112704,
    Int.negSucc 2811471381889, Int.negSucc 408629162882, Int.negSucc 162348850965, Int.ofNat 160563991768, Int.ofNat 3914170874084, Int.ofNat 2290265770961, Int.negSucc 1544544827289, Int.negSucc 1099976256726,
    Int.negSucc 1645558291153, Int.negSucc 3147732630080, Int.ofNat 490951337775, Int.ofNat 4747611789928, Int.ofNat 2292304274558, Int.negSucc 2603405915468, Int.negSucc 2887124096409, Int.ofNat 41262667946,
    Int.ofNat 1522616085093, Int.ofNat 786557646544, Int.negSucc 246987971424, Int.negSucc 439321510319, Int.negSucc 134894797663, Int.ofNat 70368474530, Int.ofNat 77062661344, Int.ofNat 21993336793,
    Int.negSucc 9547508574, Int.negSucc 10693957978, Int.negSucc 3890936274, Int.negSucc 35255383, Int.ofNat 788779804, Int.ofNat 440124832, Int.ofNat 126526286, Int.ofNat 2240232,
    Int.negSucc 17876243, Int.negSucc 11055570, Int.negSucc 4477758, Int.negSucc 1392808, Int.negSucc 363978, Int.negSucc 80372, Int.negSucc 15542, Int.negSucc 2611,
    Int.negSucc 389, Int.negSucc 51, Int.negSucc 6, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 20155859167245448865, Int.ofNat 44977572494776362112, Int.negSucc 53871594468933586887, Int.ofNat 56491006631576570570, Int.negSucc 46562800878521060178, Int.ofNat 27251702514847293743, Int.negSucc 7784610551987444238, Int.negSucc 4192719434930320896,
    Int.ofNat 7268282491740102725, Int.negSucc 5037796506346671569, Int.ofNat 1884244681518159875, Int.negSucc 62010807262072172, Int.negSucc 386440407660680725, Int.ofNat 247312147055165480, Int.negSucc 76815265603051961, Int.ofNat 11091908378820312,
    Int.negSucc 1751074223962503, Int.ofNat 1982131336458813, Int.negSucc 806530362678454, Int.negSucc 172014480748951, Int.ofNat 260142055015083, Int.negSucc 50127204657959, Int.negSucc 65191106972925, Int.ofNat 43357181286568,
    Int.ofNat 9848101478193, Int.negSucc 17355898457339, Int.ofNat 1756509603280, Int.ofNat 9441095740022, Int.negSucc 1185386401698, Int.negSucc 4716726752487, Int.ofNat 2905444411440, Int.negSucc 1017761567343,
    Int.negSucc 5351620033733, Int.ofNat 1191554069884, Int.ofNat 1044151584365, Int.negSucc 912444904417, Int.ofNat 3762828062528, Int.ofNat 2735835862117, Int.negSucc 1835306264120, Int.negSucc 1345173691859,
    Int.negSucc 1714979913066, Int.negSucc 2985213895340, Int.ofNat 983922799650, Int.ofNat 4766131472037, Int.ofNat 1854481412882, Int.negSucc 2771155994031, Int.negSucc 2761768041779, Int.ofNat 214151232669,
    Int.ofNat 1583840864706, Int.ofNat 697142756626, Int.negSucc 310654642160, Int.negSucc 422457639753, Int.negSucc 116322145813, Int.ofNat 77873339771, Int.ofNat 76706844877, Int.ofNat 17319495169,
    Int.negSucc 10465861622, Int.negSucc 10381340871, Int.negSucc 3592404229, Int.ofNat 206234685, Int.ofNat 774288669, Int.ofNat 423036129, Int.ofNat 109769497, Int.negSucc 2818841,
    Int.negSucc 18033045, Int.negSucc 10671019, Int.negSucc 4124555, Int.negSucc 1266908, Int.negSucc 321081, Int.negSucc 69955, Int.negSucc 13177, Int.negSucc 2174,
    Int.negSucc 315, Int.negSucc 40, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 36486614209312342906, Int.negSucc 71469273776995393611, Int.ofNat 64883367336008766731, Int.negSucc 50049002400976665259, Int.ofNat 28163093280497693117, Int.negSucc 6023519136550710272, Int.negSucc 8626293031454188201, Int.ofNat 12780247359546451089,
    Int.negSucc 9420383051040528025, Int.ofNat 4019055230037168954, Int.negSucc 364227544730679901, Int.negSucc 836920121968494893, Int.ofNat 671739664552098333, Int.negSucc 262943674749169657, Int.ofNat 49866761627205170, Int.negSucc 1798849764552157,
    Int.ofNat 2380325991973751, Int.negSucc 2698009880483887, Int.ofNat 458277646409373, Int.ofNat 488561142222119, Int.negSucc 284127865287919, Int.negSucc 29496907082879, Int.ofNat 104094864666142, Int.negSucc 31003851710793,
    Int.negSucc 29501758682837, Int.ofNat 26345092512072, Int.ofNat 3831454343628, Int.negSucc 9176410912720, Int.ofNat 3729239746629, Int.ofNat 1427853112852, Int.negSucc 1838896380380, Int.negSucc 2557800145968,
    Int.negSucc 1893839288377, Int.ofNat 856137913217, Int.negSucc 927736377579, Int.ofNat 514800286910, Int.ofNat 4687534495894, Int.ofNat 1471316836369, Int.negSucc 2184932511504, Int.negSucc 1040192538403,
    Int.negSucc 1825258657845, Int.negSucc 2814138735445, Int.ofNat 1401679123837, Int.ofNat 4829101150925, Int.ofNat 1448407188392, Int.negSucc 3110258342389, Int.negSucc 2568122008214, Int.ofNat 509105422821,
    Int.ofNat 1570726346827, Int.ofNat 588247997621, Int.negSucc 355627498865, Int.negSucc 419326290212, Int.negSucc 87762066820, Int.ofNat 88957599859, Int.ofNat 71208792652, Int.ofNat 13975758552,
    Int.negSucc 11870177813, Int.negSucc 10128023670, Int.negSucc 2969738045, Int.ofNat 335953026, Int.ofNat 799686501, Int.ofNat 388229084, Int.ofNat 91369416, Int.negSucc 7524566,
    Int.negSucc 18474435, Int.negSucc 9988992, Int.negSucc 3761377, Int.negSucc 1114091, Int.negSucc 276088, Int.negSucc 58573, Int.negSucc 10732, Int.negSucc 1731,
    Int.negSucc 242, Int.negSucc 30, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 20898335454799143098, Int.ofNat 38209521289762496636, Int.negSucc 27608538158434287438, Int.ofNat 11642240937319974199, Int.ofNat 5103884870380661563, Int.negSucc 16559889945141446966, Int.ofNat 19114128089794249062, Int.negSucc 14154547597848865207,
    Int.ofNat 6570826531885922534, Int.negSucc 862911781652560400, Int.negSucc 1439959605739552078, Int.ofNat 1387407642710285935, Int.negSucc 650783294087851147, Int.ofNat 155697811348064131, Int.negSucc 3456045532375153, Int.negSucc 2763473980508476,
    Int.negSucc 5198206495822448, Int.ofNat 2894130121018550, Int.ofNat 327996824033562, Int.negSucc 791584365578728, Int.ofNat 209931715735544, Int.ofNat 129482538103631, Int.negSucc 123818420269550, Int.ofNat 5512089419743,
    Int.ofNat 47290887158681, Int.negSucc 15463778975009, Int.negSucc 13840636506447, Int.ofNat 14074362656154, Int.ofNat 2676908910903, Int.negSucc 8337914914500, Int.ofNat 2276565404227, Int.ofNat 103027332479,
    Int.negSucc 5246288722144, Int.ofNat 906962958873, Int.ofNat 1491734426234, Int.ofNat 167078858353, Int.ofNat 3580818299394, Int.ofNat 1649384624860, Int.negSucc 2087144996730, Int.negSucc 1328059400442,
    Int.negSucc 2009724151203, Int.negSucc 2504559611374, Int.ofNat 2085291696305, Int.ofNat 4773231201850, Int.ofNat 750090628196, Int.negSucc 3299430282552, Int.negSucc 2270405450338, Int.ofNat 732571756757,
    Int.ofNat 1587521522127, Int.ofNat 465606304583, Int.negSucc 432643546727, Int.negSucc 390445251827, Int.negSucc 56545046875, Int.ofNat 94848591405, Int.ofNat 68355375281, Int.ofNat 8423553059,
    Int.negSucc 13134796306, Int.negSucc 9371890828, Int.negSucc 2520531095, Int.ofNat 578293113, Int.ofNat 783934275, Int.ofNat 350074561, Int.ofNat 72769988, Int.negSucc 13373362,
    Int.negSucc 18195161, Int.negSucc 9297208, Int.negSucc 3329713, Int.negSucc 954417, Int.negSucc 229906, Int.negSucc 46984, Int.negSucc 8429, Int.negSucc 1295,
    Int.negSucc 178, Int.negSucc 21, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def c2_LHB_3_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 3080428936245055475, Int.ofNat 8354534024250866515, Int.negSucc 14098131944213801587, Int.ofNat 20832434610934672429, Int.negSucc 24876000152794427223, Int.ofNat 23415076162547889115, Int.negSucc 16648103130098138022, Int.ofNat 7839666585150950923,
    Int.negSucc 907036355933344361, Int.negSucc 2245330780151892912, Int.ofNat 2332244606014477198, Int.negSucc 1241497977429262218, Int.ofNat 354099516412506400, Int.negSucc 12155994902118913, Int.negSucc 20775755422435449, Int.negSucc 4701431797472398,
    Int.ofNat 8375272778368543, Int.negSucc 1574750733806791, Int.negSucc 1429186250260876, Int.ofNat 863049531006076, Int.ofNat 4994723138313, Int.negSucc 243815575476396, Int.ofNat 117299527389555, Int.ofNat 37314776794333,
    Int.negSucc 61988803781812, Int.ofNat 11557528062195, Int.ofNat 21686201065870, Int.negSucc 8934518926860, Int.negSucc 4642944867307, Int.ofNat 3978578216643, Int.ofNat 376625016223, Int.negSucc 5628832515177,
    Int.negSucc 1264758871619, Int.ofNat 2920568410320, Int.negSucc 1599606305792, Int.ofNat 714962962786, Int.ofNat 5331795061232, Int.ofNat 403550738328, Int.negSucc 2890385859850, Int.negSucc 995313598217,
    Int.negSucc 1987557736523, Int.negSucc 2102236539205, Int.ofNat 2596465606649, Int.ofNat 4579025415947, Int.ofNat 182841397128, Int.negSucc 3565242156341, Int.negSucc 1964857748775, Int.ofNat 1087656336073,
    Int.ofNat 1530795465585, Int.ofNat 293394862331, Int.negSucc 471364272108, Int.negSucc 366081518157, Int.negSucc 24005123523, Int.ofNat 105832493029, Int.ofNat 59813789781, Int.ofNat 3465951115,
    Int.negSucc 13895572810, Int.negSucc 8867011948, Int.negSucc 1767105059, Int.ofNat 731400457, Int.ofNat 763968093, Int.ofNat 309864427, Int.ofNat 49556802, Int.negSucc 17238941,
    Int.negSucc 17995334, Int.negSucc 8401436, Int.negSucc 2872630, Int.negSucc 796360, Int.negSucc 182894, Int.negSucc 36637, Int.negSucc 6197, Int.negSucc 940,
    Int.negSucc 120, Int.negSucc 14, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 13888227847009939548, Int.negSucc 27920956650012986676, Int.ofNat 27821672704537840183, Int.negSucc 26147954642703342392, Int.ofNat 21650725471110387698, Int.negSucc 14375978740090420794, Int.ofNat 6178166169635373353, Int.ofNat 273146265122804069,
    Int.negSucc 3319415337039731837, Int.ofNat 3300231098734006617, Int.negSucc 1882790579416633750, Int.ofNat 603962958488550388, Int.negSucc 26991574734012638, Int.negSucc 55852480436034356, Int.ofNat 4066711229435680, Int.ofNat 16932860587515242,
    Int.negSucc 7312793645832700, Int.negSucc 1469300280866117, Int.ofNat 2205789357577818, Int.negSucc 524007590636126, Int.negSucc 300960099503093, Int.ofNat 296574655174795, Int.negSucc 55825333977815, Int.negSucc 88325631953770,
    Int.ofNat 64874996884415, Int.ofNat 14775221540401, Int.negSucc 31972289886939, Int.ofNat 8726654340868, Int.ofNat 10397100984397, Int.negSucc 9413672159266, Int.negSucc 1132990762526, Int.ofNat 1241492613016,
    Int.negSucc 3320112198657, Int.negSucc 23694447842, Int.ofNat 1449199835889, Int.ofNat 2107405197968, Int.ofNat 3105755639026, Int.negSucc 201968414030, Int.negSucc 2183124363666, Int.negSucc 1152682489778,
    Int.negSucc 2272957765887, Int.negSucc 1610942169233, Int.ofNat 3361888605771, Int.ofNat 4331822650913, Int.negSucc 751033968199, Int.negSucc 3676719108252, Int.negSucc 1437406695264, Int.ofNat 1315902561889,
    Int.ofNat 1445157695520, Int.ofNat 145348663294, Int.negSucc 538338708742, Int.negSucc 320497409444, Int.ofNat 17370878290, Int.ofNat 106346769040, Int.ofNat 53086505795, Int.negSucc 2018008464,
    Int.negSucc 14998139360, Int.negSucc 7600590251, Int.negSucc 1204425886, Int.ofNat 904988911, Int.ofNat 733600423, Int.ofNat 253083688, Int.ofNat 31927476, Int.negSucc 21972640,
    Int.negSucc 17049349, Int.negSucc 7418655, Int.negSucc 2422969, Int.negSucc 633245, Int.negSucc 142480, Int.negSucc 26614, Int.negSucc 4457, Int.negSucc 618,
    Int.negSucc 78, Int.negSucc 8, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 10071333763829926359, Int.ofNat 19376263567140126224, Int.negSucc 16990680717244387088, Int.ofNat 12904446926178354252, Int.negSucc 7473278281668720164, Int.ofNat 1805102186321639135, Int.ofNat 2531755958453017902, Int.negSucc 4414934084620360682,
    Int.ofNat 3942688860366324840, Int.negSucc 2292783181664489731, Int.ofNat 781490401351944128, Int.negSucc 29782891424579803, Int.negSucc 102422245570985802, Int.ofNat 21429370481201900, Int.ofNat 27418298670612402, Int.negSucc 18380289788633174,
    Int.ofNat 356432350994149, Int.ofNat 4350715952413127, Int.negSucc 1833782741805690, Int.negSucc 195486599568882, Int.ofNat 538774874013547, Int.negSucc 256741917070824, Int.negSucc 36197668238114, Int.ofNat 129064889055794,
    Int.negSucc 44126755431847, Int.negSucc 33991385804408, Int.ofNat 31974392872565, Int.ofNat 5279481506245, Int.negSucc 15613550690687, Int.ofNat 2290062072287, Int.ofNat 5096173602980, Int.negSucc 7843455911076,
    Int.negSucc 1716124899173, Int.ofNat 5225443644499, Int.negSucc 1384372941172, Int.ofNat 634218554615, Int.ofNat 5104812674621, Int.negSucc 730070992361, Int.negSucc 3302279943264, Int.negSucc 1031678641160,
    Int.negSucc 2032600556375, Int.negSucc 838863076008, Int.ofNat 3848356361172, Int.ofNat 3671024776039, Int.negSucc 1431836065514, Int.negSucc 3674567137129, Int.negSucc 1004454196276, Int.ofNat 1638266305587,
    Int.ofNat 1313464098397, Int.negSucc 77165500592, Int.negSucc 551165017909, Int.negSucc 265664460336, Int.ofNat 47691256370, Int.ofNat 112143535549, Int.ofNat 41745370961, Int.negSucc 7852705354,
    Int.negSucc 14570739744, Int.negSucc 6728901841, Int.negSucc 458302017, Int.ofNat 1033480509, Int.ofNat 656471870, Int.ofNat 209845324, Int.ofNat 9104364, Int.negSucc 23919555,
    Int.negSucc 15900484, Int.negSucc 6401177, Int.negSucc 1944684, Int.negSucc 496143, Int.negSucc 102902, Int.negSucc 19079, Int.negSucc 2886, Int.negSucc 401,
    Int.negSucc 44, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2255495562987314883, Int.negSucc 3909095194188435788, Int.ofNat 2211237981517256979, Int.ofNat 221316016690547880, Int.negSucc 2731242629395442739, Int.ofNat 4488975682043629980, Int.negSucc 4872926075358482416, Int.ofNat 3890548344557763498,
    Int.negSucc 2224098228163875934, Int.ofNat 760996279338447533, Int.ofNat 249432313435257, Int.negSucc 141992771033519329, Int.ofNat 36597801380056296, Int.ofNat 39540021439503814, Int.negSucc 33814738205025673, Int.ofNat 4697280677479496,
    Int.ofNat 7132532794320345, Int.negSucc 4332631790233923, Int.ofNat 252281040791399, Int.ofNat 852641072431691, Int.negSucc 540197776680025, Int.ofNat 101709575789888, Int.ofNat 150611523939138, Int.negSucc 141885192573197,
    Int.ofNat 6645773721583, Int.ofNat 62817508894113, Int.negSucc 27506981585137, Int.negSucc 12321133211685, Int.ofNat 15010341601541, Int.negSucc 3050458316464, Int.negSucc 6726785337241, Int.ofNat 474430363343,
    Int.ofNat 1307391285910, Int.negSucc 1061788839161, Int.ofNat 250005329439, Int.ofNat 4606249268963, Int.ofNat 2402677639171, Int.negSucc 2711294218970, Int.negSucc 2058688089273, Int.negSucc 776630112528,
    Int.negSucc 2266542601508, Int.negSucc 197015703983, Int.ofNat 4423114159194, Int.ofNat 3123881493488, Int.negSucc 2428852985514, Int.negSucc 3584944822017, Int.negSucc 259068047088, Int.ofNat 1798433366156,
    Int.ofNat 1074276957359, Int.negSucc 226517331198, Int.negSucc 574543105722, Int.negSucc 204579257198, Int.ofNat 91263755754, Int.ofNat 104192712947, Int.ofNat 30657204800, Int.negSucc 11865795248,
    Int.negSucc 14899736992, Int.negSucc 5079287678, Int.ofNat 132130368, Int.ofNat 1073531288, Int.ofNat 603176165, Int.ofNat 144341706, Int.negSucc 4585639, Int.negSucc 25877230,
    Int.negSucc 14313979, Int.negSucc 5256993, Int.negSucc 1544269, Int.negSucc 358783, Int.negSucc 73931, Int.negSucc 12225, Int.negSucc 1864, Int.negSucc 223,
    Int.negSucc 25, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1847889793375626699, Int.negSucc 3864754328433707464, Int.ofNat 4279046386722124255, Int.negSucc 4682538870139334123, Int.ofNat 4738143150218747559, Int.negSucc 4190830873904578344, Int.ofNat 3055939122062140985, Int.negSucc 1677431837833171509,
    Int.ofNat 540463419486849806, Int.ofNat 51050059353103564, Int.negSucc 148436209608566179, Int.ofNat 32624347778679286, Int.ofNat 53930367217304684, Int.negSucc 49069714228690101, Int.ofNat 9842617278444650, Int.ofNat 10375987129108435,
    Int.negSucc 8075137710605417, Int.ofNat 1197873527807644, Int.ofNat 1303472874100133, Int.negSucc 948805118809541, Int.ofNat 299888760329524, Int.ofNat 86454530274322, Int.negSucc 217674342755861, Int.ofNat 104409198051122,
    Int.ofNat 55307715392064, Int.negSucc 71030582315756, Int.ofNat 6423473052544, Int.ofNat 29361209287350, Int.negSucc 17214529742223, Int.negSucc 6640669171286, Int.ofNat 9059868254608, Int.negSucc 5944153888550,
    Int.negSucc 3244082584674, Int.ofNat 5969511858375, Int.ofNat 599981314941, Int.ofNat 542081291019, Int.ofNat 3027637125088, Int.negSucc 1712643087484, Int.negSucc 2887203048234, Int.negSucc 1178683317510,
    Int.negSucc 1821747896032, Int.ofNat 996100541335, Int.ofNat 4702363118180, Int.ofNat 1861632501447, Int.negSucc 3086204389211, Int.negSucc 3102255732603, Int.ofNat 261034095602, Int.ofNat 1940020707819,
    Int.ofNat 856463698561, Int.negSucc 451575073523, Int.negSucc 543625295923, Int.negSucc 119241655595, Int.ofNat 110443294382, Int.ofNat 99565675036, Int.ofNat 18384518873, Int.negSucc 17159978531,
    Int.negSucc 13034279212, Int.negSucc 3857321119, Int.ofNat 682646360, Int.ofNat 1130794312, Int.ofNat 477512934, Int.ofNat 103514368, Int.negSucc 21261732, Int.negSucc 25440103,
    Int.negSucc 12306036, Int.negSucc 4273012, Int.negSucc 1127568, Int.negSucc 259858, Int.negSucc 47154, Int.negSucc 7888, Int.negSucc 1021, Int.negSucc 125,
    Int.negSucc 11, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1986124243610618341, Int.ofNat 3916859656432991144, Int.negSucc 3722032589140909313, Int.ofNat 3322785751784604842, Int.negSucc 2675463910137248929, Int.ofNat 1827811377136591013, Int.negSucc 948790223289334825, Int.ofNat 265488146123042826,
    Int.ofNat 74970214119151135, Int.negSucc 106416803175511973, Int.ofNat 3233567855227141, Int.ofNat 67804461527088091, Int.negSucc 56979384855365074, Int.ofNat 11787864222011189, Int.ofNat 14072851046509062, Int.negSucc 12289536564541492,
    Int.ofNat 2463190262542132, Int.ofNat 1944882402952895, Int.negSucc 1554646451745938, Int.ofNat 502202662528550, Int.negSucc 3858639412392, Int.negSucc 232926268408514, Int.ofNat 231972880159956, Int.negSucc 25529099231677,
    Int.negSucc 102525785856341, Int.ofNat 60775797266223, Int.ofNat 19340356303437, Int.negSucc 32036964861870, Int.ofNat 3207118117003, Int.ofNat 10162890326110, Int.negSucc 9213693806415, Int.negSucc 3992923100445,
    Int.ofNat 7195207180317, Int.negSucc 611948836966, Int.negSucc 2142472935332, Int.ofNat 6215136493394, Int.ofNat 1632996194264, Int.negSucc 5012683732973, Int.negSucc 1781972403407, Int.negSucc 327769747557,
    Int.negSucc 1625686905591, Int.ofNat 1668264844326, Int.ofNat 4627699960666, Int.ofNat 985109836842, Int.negSucc 3765821257219, Int.negSucc 2708101789058, Int.ofNat 1070734435102, Int.ofNat 1945062684837,
    Int.ofNat 461688771133, Int.negSucc 560053830903, Int.negSucc 491288524247, Int.negSucc 53728330787, Int.ofNat 142592775428, Int.ofNat 82754920796, Int.ofNat 4425120252, Int.negSucc 18267863764,
    Int.negSucc 12136204274, Int.negSucc 2185277066, Int.ofNat 1170038718, Int.ofNat 1010856865, Int.ofNat 404692850, Int.ofNat 44743338, Int.negSucc 28713051, Int.negSucc 24052864,
    Int.negSucc 10386949, Int.negSucc 3184893, Int.negSucc 828761, Int.negSucc 165982, Int.negSucc 30545, Int.negSucc 4279, Int.negSucc 572, Int.negSucc 55,
    Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 922509931532724189, Int.negSucc 1771751806250971819, Int.ofNat 1555984645460639803, Int.negSucc 1216666637062023850, Int.ofNat 802151109338083742, Int.negSucc 395829107767914346, Int.ofNat 94280630425626821, Int.ofNat 42258845657349232,
    Int.negSucc 32776075437519936, Int.negSucc 35115632326771569, Int.ofNat 72221142701415322, Int.negSucc 51440975042265544, Int.ofNat 7268633090047730, Int.ofNat 17895216319477719, Int.negSucc 15415035978515347, Int.ofNat 3387433980790238,
    Int.ofNat 2739368316836090, Int.negSucc 2319934639983405, Int.ofNat 676456951152480, Int.negSucc 36703334106772, Int.negSucc 181647821597929, Int.ofNat 307206904952421, Int.negSucc 158078348339384, Int.negSucc 84998142446961,
    Int.ofNat 134413898592278, Int.negSucc 22252897707779, Int.negSucc 47926517226767, Int.ofNat 31081360739294, Int.ofNat 1545026227554, Int.negSucc 15884120881540, Int.ofNat 5196119395059, Int.ofNat 1567752948856,
    Int.negSucc 3557399638303, Int.ofNat 2839586440322, Int.ofNat 4047678943952, Int.ofNat 1206359258757, Int.negSucc 1257999522579, Int.negSucc 2461869851155, Int.negSucc 1283330490270, Int.negSucc 1270928204439,
    Int.negSucc 1165925923608, Int.ofNat 3016494073122, Int.ofNat 4496745922814, Int.negSucc 724794437993, Int.negSucc 4165320966078, Int.negSucc 1656178698330, Int.ofNat 1553173862958, Int.ofNat 1751329396307,
    Int.ofNat 190318867805, Int.negSucc 704623493709, Int.negSucc 411995385421, Int.ofNat 44987666793, Int.ofNat 142145931615, Int.ofNat 65399812412, Int.negSucc 5351936820, Int.negSucc 21257279513,
    Int.negSucc 9164143264, Int.negSucc 836005709, Int.ofNat 1362240506, Int.ofNat 973616025, Int.ofNat 262235104, Int.ofNat 13699556, Int.negSucc 35547966, Int.negSucc 21628310,
    Int.negSucc 8030104, Int.negSucc 2394685, Int.negSucc 533841, Int.negSucc 108486, Int.negSucc 16488, Int.negSucc 2397, Int.negSucc 248, Int.negSucc 25,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 261824610367053062, Int.ofNat 490919647142055283, Int.negSucc 400275506852632910, Int.ofNat 274020554109155796, Int.negSucc 146254258347715960, Int.ofNat 53215022697550104, Int.negSucc 16558310116758087, Int.ofNat 28550985626040678,
    Int.negSucc 54724861124537823, Int.ofNat 59095390384023266, Int.negSucc 32846280884875244, Int.negSucc 2388677169932574, Int.ofNat 20335991168994058, Int.negSucc 15763851341999440, Int.ofNat 3148679694973031, Int.ofNat 3565692251954597,
    Int.negSucc 3026159621253877, Int.ofNat 806354626231532, Int.ofNat 13275732482680, Int.negSucc 107905324450723, Int.ofNat 294533263247217, Int.negSucc 302082436717740, Int.ofNat 18090082067627, Int.ofNat 180113011343769,
    Int.negSucc 99263742845616, Int.negSucc 38910388596487, Int.ofNat 61623451627708, Int.negSucc 13443253588717, Int.negSucc 22626865069087, Int.ofNat 16155192189175, Int.negSucc 2286333402290, Int.negSucc 9388571023648,
    Int.ofNat 9372561531876, Int.ofNat 2579310440056, Int.negSucc 3901152439611, Int.ofNat 4571442884432, Int.ofNat 647597304011, Int.negSucc 5381283663556, Int.negSucc 1436289894904, Int.negSucc 142281412583,
    Int.negSucc 74915146365, Int.ofNat 3549840095257, Int.ofNat 3301955542781, Int.negSucc 1792492478321, Int.negSucc 4011461576168, Int.negSucc 958265695699, Int.ofNat 2103607604839, Int.ofNat 1543299253903,
    Int.negSucc 265930805176, Int.negSucc 724769519757, Int.negSucc 276516966571, Int.ofNat 94173628228, Int.ofNat 148274392105, Int.ofNat 43892860993, Int.negSucc 18359346157, Int.negSucc 18823635345,
    Int.negSucc 7090087589, Int.ofNat 364822831, Int.ofNat 1619719282, Int.ofNat 732709195, Int.ofNat 186768858, Int.negSucc 23927370, Int.negSucc 36289275, Int.negSucc 17822099,
    Int.negSucc 6242255, Int.negSucc 1568726, Int.negSucc 354005, Int.negSucc 58565, Int.negSucc 9273, Int.negSucc 1027, Int.negSucc 113, Int.negSucc 8,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 68887268638748203, Int.negSucc 129290203718976001, Int.ofNat 107088418637329287, Int.negSucc 79733437224760671, Int.ofNat 57441302107983892, Int.negSucc 46668964162196238, Int.ofNat 45468517483762703, Int.negSucc 44004278466417710,
    Int.ofNat 32274282597937896, Int.negSucc 10069923704000184, Int.negSucc 11296462174953804, Int.ofNat 19346138919676044, Int.negSucc 12766101188512020, Int.ofNat 1609648693053240, Int.ofNat 4128530165901207, Int.negSucc 3320473050376641,
    Int.ofNat 832143570530449, Int.ofNat 101717719437838, Int.negSucc 55140357216130, Int.ofNat 223128781634463, Int.negSucc 411839758682677, Int.ofNat 180330323427726, Int.ofNat 174734520334406, Int.negSucc 206955991652857,
    Int.ofNat 19123263188439, Int.ofNat 85584076391956, Int.negSucc 47870400245797, Int.negSucc 13618832098397, Int.ofNat 22487004819911, Int.negSucc 9017363508525, Int.negSucc 7792102729399, Int.ofNat 9310064469251,
    Int.ofNat 765869097897, Int.negSucc 3791472896534, Int.ofNat 6119363323223, Int.ofNat 2958800748664, Int.negSucc 6020672943345, Int.negSucc 3003310400643, Int.ofNat 984310091302, Int.negSucc 858768966510,
    Int.ofNat 153563160509, Int.ofNat 4248203335114, Int.ofNat 2629298154467, Int.negSucc 3287228017219, Int.negSucc 3891507166731, Int.ofNat 420241645502, Int.ofNat 2353401658960, Int.ofNat 969481561342,
    Int.negSucc 503238388151, Int.negSucc 703162169636, Int.negSucc 169806234012, Int.ofNat 171605293273, Int.ofNat 126096346039, Int.ofNat 17778625010, Int.negSucc 22012028493, Int.negSucc 18324245144,
    Int.negSucc 3987190480, Int.ofNat 1459506655, Int.ofNat 1419650707, Int.ofNat 620792898, Int.ofNat 70407443, Int.negSucc 39598750, Int.negSucc 33803643, Int.negSucc 14549797,
    Int.negSucc 4204624, Int.negSucc 1062185, Int.negSucc 192186, Int.negSucc 33197, Int.negSucc 3940, Int.negSucc 467, Int.negSucc 34, Int.negSucc 3,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 28073381103497997, Int.ofNat 54026022067843441, Int.negSucc 48440416058788508, Int.ofNat 41186186961881143, Int.negSucc 33839800542337193, Int.ofNat 26496066416161997, Int.negSucc 17745674203710132, Int.ofNat 6437865868673616,
    Int.ofNat 5787993036611115, Int.negSucc 14217266881401763, Int.ofNat 14600935876205294, Int.negSucc 7760523356994110, Int.negSucc 360338907573174, Int.ofNat 4105283391250464, Int.negSucc 3051919258225770, Int.ofNat 774511113222835,
    Int.ofNat 102722395471966, Int.ofNat 482748023225, Int.ofNat 148447971284127, Int.negSucc 479647145151314, Int.ofNat 352422532269326, Int.ofNat 115344535605821, Int.negSucc 307137835856562, Int.ofNat 115621081407627,
    Int.ofNat 95479124124815, Int.negSucc 102206224926442, Int.ofNat 10416967176460, Int.ofNat 31870696743860, Int.negSucc 25975871985788, Int.ofNat 1358180160881, Int.ofNat 9167008410257, Int.negSucc 7172493829771,
    Int.ofNat 3325049210471, Int.ofNat 6336957844479, Int.negSucc 1777410166245, Int.negSucc 1258087751786, Int.negSucc 1275675419946, Int.negSucc 2409835254495, Int.negSucc 814371637163, Int.negSucc 427862479844,
    Int.ofNat 2068301525451, Int.ofNat 4497732895346, Int.ofNat 338570239229, Int.negSucc 4189164250855, Int.negSucc 2587408120448, Int.ofNat 1226967706486, Int.ofNat 2267705631963, Int.ofNat 586074353951,
    Int.negSucc 826288262924, Int.negSucc 613574918099, Int.ofNat 8018900844, Int.ofNat 182799587677, Int.ofNat 100497360340, Int.negSucc 8870524, Int.negSucc 29324805250, Int.negSucc 13316817602,
    Int.negSucc 1464144032, Int.ofNat 1821127946, Int.ofNat 1405279345, Int.ofNat 356745178, Int.ofNat 14937019, Int.negSucc 50865167, Int.negSucc 29786727, Int.negSucc 10236460,
    Int.negSucc 2929663, Int.negSucc 583580, Int.negSucc 110280, Int.negSucc 14056, Int.negSucc 1792, Int.negSucc 137, Int.negSucc 11, Int.negSucc 1,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7450061638235690, Int.negSucc 13974127579536228, Int.ofNat 11370560596439180, Int.negSucc 7530959625505098, Int.ofNat 2913075831485586, Int.ofNat 2070493065585718, Int.negSucc 6857005832304071, Int.ofNat 10350625153579402,
    Int.negSucc 11085705071347786, Int.ofNat 8250711285793702, Int.negSucc 2997446656586225, Int.negSucc 1768154103388388, Int.ofNat 3558326227143569, Int.negSucc 2492484193700379, Int.ofNat 764434322246757, Int.negSucc 40108522578353,
    Int.ofNat 40783489656119, Int.ofNat 173107329906155, Int.negSucc 569266604028264, Int.ofNat 506504869479023, Int.ofNat 33664641321583, Int.negSucc 383452479420108, Int.ofNat 236129851814221, Int.ofNat 71141869695254,
    Int.negSucc 156152541004536, Int.ofNat 47438961658552, Int.ofNat 38926121232762, Int.negSucc 44107227947081, Int.ofNat 8685894963558, Int.ofNat 11930863481464, Int.negSucc 15200134947451, Int.ofNat 7842836043545,
    Int.ofNat 8271102345857, Int.negSucc 7898873494928, Int.ofNat 2952776460009, Int.ofNat 3843493711594, Int.negSucc 7157486949620, Int.negSucc 2910482766196, Int.ofNat 2147750556080, Int.ofNat 437758587038,
    Int.ofNat 2141979020638, Int.ofNat 3446673016912, Int.negSucc 821497944758, Int.negSucc 4390083925899, Int.negSucc 1835960163974, Int.ofNat 2258690019511, Int.ofNat 2117619249053, Int.negSucc 169921002847,
    Int.negSucc 915450573352, Int.negSucc 405805521091, Int.ofNat 94782959523, Int.ofNat 202648960720, Int.ofNat 66220449505, Int.negSucc 24327654766, Int.negSucc 25511126802, Int.negSucc 9797163393,
    Int.ofNat 551853407, Int.ofNat 2332188182, Int.ofNat 962718298, Int.ofNat 229556732, Int.negSucc 45141734, Int.negSucc 51483802, Int.negSucc 22450529, Int.negSucc 7414605,
    Int.negSucc 1641185, Int.negSucc 340631, Int.negSucc 46726, Int.negSucc 6414, Int.negSucc 516, Int.negSucc 43, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2389405727459716, Int.negSucc 5050206620888392, Int.ofNat 5768856697698946, Int.negSucc 6710411394340170, Int.ofNat 7534843833965907, Int.negSucc 7868496850414070, Int.ofNat 7311732597700959, Int.negSucc 5603696279422156,
    Int.ofNat 2850419769755001, Int.ofNat 204764274801742, Int.negSucc 2403134242556014, Int.ofNat 2915523143380377, Int.negSucc 2010546635229982, Int.ofNat 811321523890163, Int.negSucc 166196178651575, Int.negSucc 57526705246007,
    Int.ofNat 373247935972041, Int.negSucc 709691719327957, Int.ofNat 587711715934696, Int.ofNat 11676063709930, Int.negSucc 462548004583400, Int.ofNat 359787962708222, Int.ofNat 24272167482749, Int.negSucc 206454784455891,
    Int.ofNat 106771921899356, Int.ofNat 29758892660361, Int.negSucc 60769817986031, Int.ofNat 19512806455103, Int.ofNat 8415361863946, Int.negSucc 15850339310916, Int.ofNat 9436263789279, Int.ofNat 5665126898393,
    Int.negSucc 6772098238830, Int.ofNat 4908372325946, Int.ofNat 4376948678840, Int.negSucc 7401844967349, Int.negSucc 4215347889264, Int.ofNat 2475185033566, Int.ofNat 530823427159, Int.negSucc 544566663433,
    Int.ofNat 3479358169589, Int.ofNat 3250927532522, Int.negSucc 3065127381846, Int.negSucc 4623295224034, Int.ofNat 197608883165, Int.ofNat 2784071085502, Int.ofNat 1277446670883, Int.negSucc 553932208324,
    Int.negSucc 907330123545, Int.negSucc 246781531032, Int.ofNat 229482252245, Int.ofNat 170127835162, Int.ofNat 21190737152, Int.negSucc 29979092621, Int.negSucc 24656222074, Int.negSucc 4735404743,
    Int.ofNat 2437255092, Int.ofNat 1890853558, Int.ofNat 769451032, Int.ofNat 46374264, Int.negSucc 67206064, Int.negSucc 43643182, Int.negSucc 17149936, Int.negSucc 4274977,
    Int.negSucc 979796, Int.negSucc 145059, Int.negSucc 21462, Int.negSucc 1827, Int.negSucc 160, Int.negSucc 5, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2484495849753747, Int.ofNat 4900440404238445, Int.negSucc 4673832285301458, Int.ofNat 4213139304425591, Int.negSucc 3445821888051039, Int.ofNat 2324333730217154, Int.negSucc 904703147760012, Int.negSucc 624118930133728,
    Int.ofNat 1910702612023461, Int.negSucc 2568062892106887, Int.ofNat 2396070037722796, Int.negSucc 1598755951951318, Int.ofNat 675396961041369, Int.negSucc 14611038007590, Int.negSucc 384615769730937, Int.ofNat 691050505119255,
    Int.negSucc 818406475181601, Int.ofNat 525542032940782, Int.ofNat 107864864293195, Int.negSucc 550890088825091, Int.ofNat 440283330608340, Int.negSucc 357238917851, Int.negSucc 258768833721503, Int.ofNat 175008796881088,
    Int.ofNat 12609832291803, Int.negSucc 85906057515197, Int.ofNat 42374177649064, Int.ofNat 458801246233, Int.negSucc 16941601780288, Int.ofNat 15841297781520, Int.negSucc 3442295068419, Int.negSucc 2580468767714,
    Int.ofNat 9532494995065, Int.negSucc 2453033482637, Int.negSucc 4571703071990, Int.ofNat 166667803562, Int.negSucc 1919953372082, Int.negSucc 954625650869, Int.ofNat 711109940836, Int.ofNat 2064016071808,
    Int.ofNat 3907458107173, Int.ofNat 272287661676, Int.negSucc 4339450875085, Int.negSucc 2839467660311, Int.ofNat 1314851997474, Int.ofNat 2675088991069, Int.ofNat 759042269770, Int.negSucc 1056674501623,
    Int.negSucc 789971697404, Int.ofNat 41895328060, Int.ofNat 246957878417, Int.ofNat 124116929467, Int.negSucc 5641023825, Int.negSucc 41081507797, Int.negSucc 16255781999, Int.negSucc 470572490,
    Int.ofNat 2699099690, Int.ofNat 1799806814, Int.ofNat 346230739, Int.negSucc 34085277, Int.negSucc 72632616, Int.negSucc 35970163, Int.negSucc 10304409, Int.negSucc 2627490,
    Int.negSucc 421429, Int.negSucc 67266, Int.negSucc 6055, Int.negSucc 561, Int.negSucc 20, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5787045038062, Int.ofNat 94387463694934, Int.negSucc 345254929661401, Int.ofNat 737485274083830, Int.negSucc 1233872263424309, Int.ofNat 1747160743622998, Int.negSucc 2165752685095447, Int.ofNat 2345317811780360,
    Int.negSucc 2179804566792017, Int.ofNat 1648954421378749, Int.negSucc 881740399096799, Int.ofNat 103619748448633, Int.ofNat 488333801038422, Int.negSucc 825163872403170, Int.ofNat 924255647698453, Int.negSucc 748659783026206,
    Int.ofNat 281522390233324, Int.ofNat 309170411066739, Int.negSucc 623889444742396, Int.ofNat 441498012713641, Int.ofNat 22193507630908, Int.negSucc 305085008924322, Int.ofNat 223276184965006, Int.ofNat 2023834696464,
    Int.negSucc 113130691156543, Int.ofNat 67475909216732, Int.negSucc 1555086621740, Int.negSucc 25064264616612, Int.ofNat 22846280159674, Int.negSucc 9351750314240, Int.negSucc 2307532948631, Int.ofNat 15466498639565,
    Int.negSucc 8375535929207, Int.negSucc 3431568137559, Int.ofNat 7002305144100, Int.negSucc 6552864617257, Int.negSucc 5168454314762, Int.ofNat 4321582330859, Int.ofNat 2205252085304, Int.ofNat 911148591716,
    Int.ofNat 2481194055914, Int.negSucc 671902442810, Int.negSucc 4477719008180, Int.negSucc 2046711185111, Int.ofNat 2709030431959, Int.ofNat 2540229356102, Int.negSucc 373782711474, Int.negSucc 1196014360834,
    Int.negSucc 437003195022, Int.ofNat 167520555663, Int.ofNat 261927777772, Int.ofNat 71133901341, Int.negSucc 42930325720, Int.negSucc 33001752566, Int.negSucc 9703862743, Int.ofNat 2042278980,
    Int.ofNat 3271269789, Int.ofNat 1029713505, Int.ofNat 149518571, Int.negSucc 94322001, Int.negSucc 67380125, Int.negSucc 22928909, Int.negSucc 6573091, Int.negSucc 1147725,
    Int.negSucc 197941, Int.negSucc 18841, Int.negSucc 1844, Int.negSucc 66, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 985329470862322, Int.negSucc 1977103281306285, Int.ofNat 1984994808114613, Int.negSucc 1973885295673759, Int.ofNat 1904282814314527, Int.negSucc 1735346506067014, Int.ofNat 1429257960502259, Int.negSucc 975480444398892,
    Int.ofNat 409060715279797, Int.ofNat 185457269936344, Int.negSucc 683376899887093, Int.ofNat 981224165346584, Int.negSucc 1018023999711107, Int.ofNat 810338876889350, Int.negSucc 397163361387874, Int.negSucc 109960088286910,
    Int.ofNat 531294276722980, Int.negSucc 629785092715367, Int.ofNat 344965854008077, Int.ofNat 99802478602801, Int.negSucc 342693297995849, Int.ofNat 242698007909127, Int.ofNat 788477879748, Int.negSucc 131067936202626,
    Int.ofNat 85952587260888, Int.negSucc 2815639609422, Int.negSucc 32030996325471, Int.ofNat 23177733800669, Int.negSucc 8588850475208, Int.negSucc 895120899886, Int.ofNat 14834432087765, Int.negSucc 8735874520707,
    Int.negSucc 1780823523314, Int.ofNat 8018202142648, Int.negSucc 7752771246531, Int.negSucc 6892982940723, Int.ofNat 5086854642980, Int.ofNat 2934429585539, Int.negSucc 1428459494422, Int.ofNat 2321155650347,
    Int.ofNat 3183873157046, Int.negSucc 3360671584284, Int.negSucc 5054695997523, Int.ofNat 759302771967, Int.ofNat 3478186546020, Int.ofNat 1177102409760, Int.negSucc 918008089910, Int.negSucc 1070382051548,
    Int.negSucc 200494564949, Int.ofNat 343473717735, Int.ofNat 203346433523, Int.negSucc 2502027290, Int.negSucc 45938320451, Int.negSucc 28072021811, Int.negSucc 2641910499, Int.ofNat 4489846836,
    Int.ofNat 2237598678, Int.ofNat 671770782, Int.negSucc 60952848, Int.negSucc 109154691, Int.negSucc 46877969, Int.negSucc 15340327, Int.negSucc 2934531, Int.negSucc 547918,
    Int.negSucc 55165, Int.negSucc 5697, Int.negSucc 211, Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 328992576019045, Int.ofNat 628039284503358, Int.negSucc 536097084414470, Int.ofNat 381602363296463, Int.negSucc 164001577855254, Int.negSucc 105795034313815, Int.ofNat 406963003561291, Int.negSucc 695545570247048,
    Int.ofNat 918624782661423, Int.negSucc 1011763717879387, Int.ofNat 937301052096409, Int.negSucc 685033031871804, Int.ofNat 306251924161527, Int.ofNat 118980952287196, Int.negSucc 465824932895660, Int.ofNat 619008178863095,
    Int.negSucc 493139062920980, Int.ofNat 147215747195997, Int.ofNat 218291019612493, Int.negSucc 361536736220790, Int.ofNat 222916973299410, Int.ofNat 19561381954445, Int.negSucc 147846574006909, Int.ofNat 100736958794756,
    Int.negSucc 9021599790252, Int.negSucc 34898921960651, Int.ofNat 24659476266843, Int.negSucc 9738875312367, Int.ofNat 5942622709403, Int.ofNat 8614297221728, Int.negSucc 10050005244908, Int.ofNat 5379616048480,
    Int.ofNat 3168483455256, Int.negSucc 8745166677020, Int.negSucc 1739661578756, Int.ofNat 1989534877929, Int.ofNat 144721755351, Int.ofNat 368254198264, Int.ofNat 2178664276029, Int.ofNat 3515611331022,
    Int.negSucc 853797171134, Int.negSucc 5055171290435, Int.negSucc 2160968282224, Int.ofNat 2261292505964, Int.ofNat 2849064121902, Int.ofNat 421132837522, Int.negSucc 1444928372420, Int.negSucc 858085504460,
    Int.ofNat 219131777178, Int.ofNat 340778133759, Int.ofNat 107835718227, Int.negSucc 34221875455, Int.negSucc 53995008943, Int.negSucc 14683942544, Int.ofNat 3530480753, Int.ofNat 3840611684,
    Int.ofNat 1803001895, Int.ofNat 134912527, Int.negSucc 140573634, Int.negSucc 87290752, Int.negSucc 33374903, Int.negSucc 7053176, Int.negSucc 1429274, Int.negSucc 152242,
    Int.negSucc 16568, Int.negSucc 628, Int.negSucc 15, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 351677238882565, Int.ofNat 715611715041445, Int.negSucc 747617242473538, Int.ofNat 793777710986731, Int.negSucc 837643611480791, Int.ofNat 863134876657694, Int.negSucc 842928656048980, Int.ofNat 759060158875871,
    Int.negSucc 590561576940665, Int.ofNat 346957692298363, Int.negSucc 47154224300599, Int.negSucc 245829251309473, Int.ofNat 473036590683630, Int.negSucc 556249883538294, Int.ofNat 469658302714820, Int.negSucc 221489964861530,
    Int.negSucc 84003235935710, Int.ofNat 306371047848930, Int.negSucc 324365755031333, Int.ofNat 148636211558470, Int.ofNat 63941283917574, Int.negSucc 162196375444123, Int.ofNat 103689828570782, Int.negSucc 7161682987713,
    Int.negSucc 41571625341757, Int.ofNat 32786814370230, Int.negSucc 14026253015180, Int.ofNat 9447921440016, Int.ofNat 5991456693156, Int.negSucc 15134759369684, Int.ofNat 14500631910870, Int.ofNat 329181004933,
    Int.negSucc 12923567141578, Int.ofNat 5961910288053, Int.negSucc 643217742263, Int.negSucc 6439458330243, Int.ofNat 4425482093410, Int.ofNat 4509190788697, Int.ofNat 247018276621, Int.ofNat 334126525115,
    Int.negSucc 1606564486959, Int.negSucc 3962331002809, Int.negSucc 1130623090267, Int.ofNat 3414817943995, Int.ofNat 2533833773146, Int.negSucc 1045487898731, Int.negSucc 1540306209291, Int.negSucc 237986916123,
    Int.ofNat 361364181020, Int.ofNat 288778497864, Int.ofNat 32128675735, Int.negSucc 75948550210, Int.negSucc 36182473672, Int.negSucc 3185372178, Int.ofNat 5019830134, Int.ofNat 3800790498,
    Int.ofNat 685931271, Int.negSucc 98610604, Int.negSucc 145555706, Int.negSucc 67569973, Int.negSucc 15953133, Int.negSucc 3519220, Int.negSucc 396687, Int.negSucc 45437,
    Int.negSucc 1765, Int.negSucc 43, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 250839135372068, Int.negSucc 489707341834949, Int.ofNat 462783782213897, Int.negSucc 407580003656893, Int.ofNat 330721446527052, Int.negSucc 218457481646668, Int.ofNat 83086330933079, Int.ofNat 79304700465445,
    Int.negSucc 239173039161756, Int.ofNat 381853831266516, Int.negSucc 462081473292996, Int.ofNat 462173981151377, Int.negSucc 357492679085084, Int.ofNat 172481400831887, Int.ofNat 50896042400852, Int.negSucc 232291899683640,
    Int.ofNat 298226688555544, Int.negSucc 221740461700894, Int.ofNat 46737876294636, Int.ofNat 105916212656954, Int.negSucc 153050412374497, Int.ofNat 83356507002513, Int.ofNat 6603439024651, Int.negSucc 48273073335245,
    Int.ofNat 35782740201126, Int.negSucc 13316656683483, Int.ofNat 5502759995278, Int.ofNat 7275083879572, Int.negSucc 16166156762261, Int.ofNat 18057093120766, Int.ofNat 798312383787, Int.negSucc 16420866087083,
    Int.ofNat 9001008702175, Int.negSucc 657676512286, Int.negSucc 11021885119745, Int.ofNat 6340979674369, Int.ofNat 7418540222168, Int.negSucc 2820422139077, Int.negSucc 421412170511, Int.ofNat 2603827099148,
    Int.negSucc 3462575923882, Int.negSucc 4864712592073, Int.ofNat 2138552315064, Int.ofNat 4299547903149, Int.ofNat 339072377187, Int.negSucc 1718973174786, Int.negSucc 995571099961, Int.ofNat 99967935625,
    Int.ofNat 481109185178, Int.ofNat 177526395893, Int.negSucc 68310052076, Int.negSucc 64070543378, Int.negSucc 20502510052, Int.ofNat 3742961945, Int.ofNat 6650115304, Int.ofNat 1868722450,
    Int.ofNat 158054856, Int.negSucc 209545313, Int.negSucc 126875196, Int.negSucc 33986716, Int.negSucc 8191480, Int.negSucc 977316, Int.negSucc 117681, Int.negSucc 4682,
    Int.negSucc 118, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 95332328752663, Int.negSucc 195941948699847, Int.ofNat 220066240583599, Int.negSucc 251782327068184, Int.ofNat 295733459811409, Int.negSucc 336216482111781, Int.ofNat 372297720901397, Int.negSucc 383547369404405,
    Int.ofNat 365726328575662, Int.negSucc 301909876479843, Int.ofNat 197650720491416, Int.negSucc 58154683056019, Int.negSucc 85858941867223, Int.ofNat 201050139867148, Int.negSucc 248821792855845, Int.ofNat 209568874422523,
    Int.negSucc 99422694918988, Int.negSucc 34499040782583, Int.ofNat 118919182654495, Int.negSucc 122155348349409, Int.ofNat 53123577187725, Int.ofNat 15209293003125, Int.negSucc 44240691837336, Int.ofNat 29572192211851,
    Int.negSucc 10222537325698, Int.ofNat 5055112219431, Int.ofNat 5076260073482, Int.negSucc 11380278952083, Int.ofNat 17919185509390, Int.negSucc 2619374999595, Int.negSucc 14372896077420, Int.ofNat 8662357529909,
    Int.negSucc 1899976686732, Int.negSucc 9342161791397, Int.ofNat 5601758229085, Int.ofNat 6238558447895, Int.negSucc 2469934079350, Int.negSucc 408712063036, Int.ofNat 4031410568726, Int.negSucc 1874670298139,
    Int.negSucc 6322799612063, Int.negSucc 333863205157, Int.ofNat 4282837232735, Int.ofNat 2248563232244, Int.negSucc 844096809617, Int.negSucc 1758847442020, Int.negSucc 557815841084, Int.ofNat 551451269126,
    Int.ofNat 393806033202, Int.ofNat 5962546134, Int.negSucc 85130404496, Int.negSucc 52534398831, Int.negSucc 3584506541, Int.ofNat 9588124215, Int.ofNat 3973371782, Int.ofNat 891347995,
    Int.negSucc 235571461, Int.negSucc 219633146, Int.negSucc 68246246, Int.negSucc 18049673, Int.negSucc 2279694, Int.negSucc 288243, Int.negSucc 11740, Int.negSucc 301,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 140934689527373, Int.ofNat 282221340293920, Int.negSucc 273216750679116, Int.ofNat 262486321953546, Int.negSucc 237851039248071, Int.ofNat 205692332157676, Int.negSucc 154080310385654, Int.ofNat 91676160878447,
    Int.negSucc 12287013654475, Int.negSucc 67927915224653, Int.ofNat 144020963882976, Int.negSucc 193194207346931, Int.ofNat 205228544403919, Int.negSucc 169331519575886, Int.ofNat 91908039444552, Int.ofNat 1296671166156,
    Int.negSucc 82391302395678, Int.ofNat 110864874002518, Int.negSucc 91155956930965, Int.ofNat 30844600161571, Int.ofNat 16137913395944, Int.negSucc 36770248592217, Int.ofNat 28565248093199, Int.negSucc 14624626793522,
    Int.ofNat 11808353845356, Int.ofNat 1868965660816, Int.negSucc 11659514174827, Int.ofNat 21684950367544, Int.negSucc 10404148846144, Int.negSucc 10483772054106, Int.ofNat 12243032282354, Int.negSucc 7540057605933,
    Int.negSucc 5391502748926, Int.ofNat 6222074082347, Int.ofNat 46291701278, Int.ofNat 81091921320, Int.ofNat 3220902302766, Int.ofNat 1756330660596, Int.negSucc 1821564742362, Int.negSucc 4227160820217,
    Int.negSucc 2187419825750, Int.ofNat 1769728696721, Int.ofNat 3621943556233, Int.ofNat 1242204064839, Int.negSucc 2024919632677, Int.negSucc 1545654904855, Int.ofNat 326996180763, Int.ofNat 611255653546,
    Int.ofNat 180609156447, Int.negSucc 72664703641, Int.negSucc 98605852977, Int.negSucc 21815670180, Int.ofNat 10453989163, Int.ofNat 7115233915, Int.ofNat 2515190214, Int.negSucc 120942653,
    Int.negSucc 346780218, Int.negSucc 129234008, Int.negSucc 37699137, Int.negSucc 5040811, Int.negSucc 668516, Int.negSucc 27867, Int.negSucc 730, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1603865484785, Int.ofNat 9442540645709, Int.negSucc 18228212892835, Int.ofNat 38791480909535, Int.negSucc 60965452007034, Int.ofNat 91571091163354, Int.negSucc 119823134135536, Int.ofNat 147785098801107,
    Int.negSucc 164656797903217, Int.ofNat 167286666560495, Int.negSucc 149809351067376, Int.ofNat 108674477771415, Int.negSucc 52890512800520, Int.negSucc 14601971538757, Int.ofNat 66634617576282, Int.negSucc 100379971300943,
    Int.ofNat 91583533487887, Int.negSucc 60449281641933, Int.ofNat 10592162729144, Int.ofNat 24460381645144, Int.negSucc 39019735147353, Int.ofNat 35995984116738, Int.negSucc 21695687697627, Int.ofNat 12500303228883,
    Int.ofNat 7455748568028, Int.negSucc 21115724908294, Int.ofNat 27775564724377, Int.negSucc 12596687473357, Int.negSucc 12189309156512, Int.ofNat 19949732655542, Int.negSucc 13668705383104, Int.negSucc 6087612116034,
    Int.ofNat 10468369271842, Int.negSucc 5924893673874, Int.ofNat 932713921990, Int.ofNat 9272640176108, Int.negSucc 1585492773103, Int.negSucc 4408585431945, Int.ofNat 58228473726, Int.negSucc 1943661785300,
    Int.negSucc 2437128615224, Int.ofNat 3465917355206, Int.ofNat 3984921497337, Int.negSucc 1351895728243, Int.negSucc 2531134754483, Int.negSucc 309706445514, Int.ofNat 688116082843, Int.ofNat 459136108147,
    Int.ofNat 11243810348, Int.negSucc 147753113643, Int.negSucc 55607617341, Int.ofNat 5060199124, Int.ofNat 10903770990, Int.ofNat 5586806727, Int.ofNat 329920030, Int.negSucc 489146050,
    Int.negSucc 230855790, Int.negSucc 74726896, Int.negSucc 10577541, Int.negSucc 1469794, Int.negSucc 62689, Int.negSucc 1677, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 66590472387012, Int.negSucc 133788787059922, Int.ofNat 134082098197936, Int.negSucc 134711298392376, Int.ofNat 132339113237409, Int.negSucc 127862007378201, Int.ofNat 115671506023761, Int.negSucc 98734955077368,
    Int.ofNat 70076048617105, Int.negSucc 37726305574640, Int.negSucc 4186671564486, Int.ofNat 40162395760480, Int.negSucc 73955480325103, Int.ofNat 86312565059537, Int.negSucc 84350444831164, Int.ofNat 57361228462326,
    Int.negSucc 22974826186513, Int.negSucc 14751401015837, Int.ofNat 38385124964421, Int.negSucc 44671361933968, Int.ofNat 37108545934908, Int.negSucc 18247031221516, Int.ofNat 1220763090685, Int.ofNat 20260844852929,
    Int.negSucc 28621240888593, Int.ofNat 27204206788916, Int.negSucc 5040830826181, Int.negSucc 18815005703775, Int.ofNat 23542181561729, Int.negSucc 14227906648215, Int.negSucc 11079372502737, Int.ofNat 14999500884534,
    Int.negSucc 6430653122566, Int.negSucc 1290689472763, Int.ofNat 12981893227867, Int.negSucc 2681221764579, Int.negSucc 7474631653824, Int.ofNat 3501170866929, Int.negSucc 61224561796, Int.negSucc 6257594659919,
    Int.ofNat 1746832240289, Int.ofNat 6196360360646, Int.ofNat 266711199989, Int.negSucc 2966268933149, Int.negSucc 1298355415379, Int.ofNat 438717108235, Int.ofNat 784892704111, Int.ofNat 204946164853,
    Int.negSucc 173947719008, Int.negSucc 106669077496, Int.negSucc 13055421327, Int.ofNat 14009068280, Int.ofNat 10724848689, Int.ofNat 1436354225, Int.negSucc 588454724, Int.negSucc 389061880,
    Int.negSucc 140735529, Int.negSucc 21084516, Int.negSucc 3066480, Int.negSucc 133793, Int.negSucc 3655, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24752758429392, Int.ofNat 46934258788780, Int.negSucc 43154038195050, Int.ofNat 33924099622395, Int.negSucc 23523552672922, Int.ofNat 7288303923434, Int.ofNat 9023345329101, Int.negSucc 30142734375515,
    Int.ofNat 47580366648363, Int.negSucc 65915003187300, Int.ofNat 73811478654934, Int.negSucc 77069000755396, Int.ofNat 64296924228255, Int.negSucc 45989934251734, Int.ofNat 15425523888046, Int.ofNat 11214757333078,
    Int.negSucc 35661084193257, Int.ofNat 44815906555362, Int.negSucc 41451025765843, Int.ofNat 27459574606432, Int.negSucc 4780808280985, Int.negSucc 11521719167494, Int.ofNat 29323929044035, Int.negSucc 27088270165640,
    Int.ofNat 18746514067636, Int.ofNat 3790927487358, Int.negSucc 23095517241095, Int.ofNat 19697297370305, Int.negSucc 9836842594847, Int.negSucc 13498902407312, Int.ofNat 15447496640316, Int.negSucc 3105796506866,
    Int.negSucc 3627240128911, Int.ofNat 11433739459024, Int.negSucc 1161198040037, Int.negSucc 7441826915657, Int.ofNat 4001115837039, Int.ofNat 1056917238080, Int.negSucc 7655007163315, Int.negSucc 249969928652,
    Int.ofNat 6620551504003, Int.ofNat 2185425248113, Int.negSucc 2301746909918, Int.negSucc 2326806852585, Int.negSucc 296592338254, Int.ofNat 1026304123450, Int.ofNat 529037399656, Int.negSucc 135421723392,
    Int.negSucc 170334027922, Int.negSucc 52079752383, Int.ofNat 13768027370, Int.ofNat 18435766260, Int.ofNat 3652853456, Int.negSucc 524749021, Int.negSucc 618531477, Int.negSucc 252106300,
    Int.negSucc 39960513, Int.negSucc 6076666, Int.negSucc 271174, Int.negSucc 7562, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26149330667956, Int.ofNat 50847629242300, Int.negSucc 55564702233173, Int.ofNat 56736573658490, Int.negSucc 63585165664424, Int.ofNat 64872947077839, Int.negSucc 70642427248235, Int.ofNat 67563571457934,
    Int.negSucc 67248384320592, Int.ofNat 54787398297499, Int.negSucc 44296530009555, Int.ofNat 21498798603264, Int.negSucc 3171600521618, Int.negSucc 21228119667195, Int.ofNat 35623507029020, Int.negSucc 45244668736375,
    Int.ofNat 43174916526019, Int.negSucc 29511269008662, Int.ofNat 13994691452491, Int.ofNat 10278525589177, Int.negSucc 20557323283609, Int.ofNat 31765383369259, Int.negSucc 22723515053617, Int.ofNat 9263506261010,
    Int.ofNat 8074212838905, Int.negSucc 23176505159661, Int.ofNat 15236386392213, Int.negSucc 6244425329099, Int.negSucc 10976121412453, Int.ofNat 12821107810674, Int.negSucc 2177118065130, Int.negSucc 2858208182739,
    Int.ofNat 7496215182509, Int.ofNat 138513835768, Int.negSucc 3279414274398, Int.ofNat 2240360570100, Int.negSucc 934349640408, Int.negSucc 6120126787803, Int.negSucc 604803054240, Int.ofNat 4694044487158,
    Int.ofNat 3294351897453, Int.negSucc 280089970309, Int.negSucc 2885496948658, Int.negSucc 1564894402032, Int.ofNat 996330564207, Int.ofNat 967716966403, Int.ofNat 18773829324, Int.negSucc 233007622804,
    Int.negSucc 120320415832, Int.ofNat 6068745920, Int.ofNat 28868317156, Int.ofNat 7540896618, Int.negSucc 97540841, Int.negSucc 927286790, Int.negSucc 429998152, Int.negSucc 72068224,
    Int.negSucc 11447148, Int.negSucc 522415, Int.negSucc 14872, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 27135108030151, Int.negSucc 58022584977525, Int.ofNat 52068564982529, Int.negSucc 53314022314586, Int.ofNat 44382194766236, Int.negSucc 41841116257253, Int.ofNat 28770590183343, Int.negSucc 21189404918939,
    Int.ofNat 4125632501600, Int.ofNat 7700358067641, Int.negSucc 24948774869024, Int.ofNat 36146929605483, Int.negSucc 45317660245939, Int.ofNat 48025583686870, Int.negSucc 40947964704578, Int.ofNat 31162885834858,
    Int.negSucc 9441944484976, Int.negSucc 5228667096393, Int.ofNat 25713841113413, Int.negSucc 29712847890102, Int.ofNat 30741157413470, Int.negSucc 17737979197059, Int.ofNat 18659624238, Int.ofNat 13421340523893,
    Int.negSucc 23889924390052, Int.ofNat 14802465266042, Int.negSucc 4791531337050, Int.negSucc 9699160226894, Int.ofNat 12088862769401, Int.negSucc 5554332558131, Int.negSucc 132692486500, Int.ofNat 6893180225468,
    Int.negSucc 1380931946389, Int.ofNat 1722568815835, Int.ofNat 978570363194, Int.negSucc 5942004372540, Int.negSucc 3124499926225, Int.ofNat 1827347967058, Int.ofNat 997880617642, Int.ofNat 2612856560332,
    Int.ofNat 2859385784021, Int.negSucc 2472315081400, Int.negSucc 3244026207352, Int.ofNat 512934034669, Int.ofNat 1460625820682, Int.ofNat 334225307130, Int.negSucc 272522778015, Int.negSucc 223697451581,
    Int.negSucc 14224644465, Int.ofNat 41570160099, Int.ofNat 13685466147, Int.ofNat 977516366, Int.negSucc 1310080325, Int.negSucc 699009837, Int.negSucc 123772621, Int.negSucc 20514682,
    Int.negSucc 957371, Int.negSucc 27826, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6034649345352, Int.negSucc 14831239475826, Int.ofNat 15238144770611, Int.negSucc 20780011096264, Int.ofNat 24183362514534, Int.negSucc 31377792491426, Int.ofNat 36647862158719, Int.negSucc 43027231665534,
    Int.ofNat 47465972794186, Int.negSucc 48927942279609, Int.ofNat 48471610506580, Int.negSucc 40664889284896, Int.ofNat 32291987000240, Int.negSucc 14624162268566, Int.ofNat 785174107945, Int.ofNat 19223266238969,
    Int.negSucc 28601676613506, Int.ofNat 37282373616096, Int.negSucc 31741515885499, Int.ofNat 21626789970913, Int.negSucc 4090468964424, Int.negSucc 13391127084264, Int.ofNat 22636356072726, Int.negSucc 25378775545737,
    Int.ofNat 12059683541208, Int.negSucc 383555844412, Int.negSucc 14628801294526, Int.ofNat 14658616393022, Int.negSucc 7589494374472, Int.ofNat 71668202007, Int.ofNat 11416019130231, Int.negSucc 4824665713369,
    Int.ofNat 2727140876155, Int.ofNat 2413160009534, Int.negSucc 11003756594877, Int.negSucc 1118015702478, Int.ofNat 6346099635902, Int.negSucc 2946639799682, Int.negSucc 38034997649, Int.ofNat 6405687717181,
    Int.negSucc 870349830096, Int.negSucc 5056692594421, Int.negSucc 515382225542, Int.ofNat 1914163369110, Int.ofNat 831861338096, Int.negSucc 262884346242, Int.negSucc 362996182433, Int.negSucc 52157191372,
    Int.ofNat 55364414192, Int.ofNat 22555479148, Int.ofNat 3043023934, Int.negSucc 1742594145, Int.negSucc 1084046808, Int.negSucc 202564939, Int.negSucc 34999654, Int.negSucc 1670143,
    Int.negSucc 49565, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23673717571106, Int.ofNat 47145867046330, Int.negSucc 46880678293131, Int.ofNat 46155871302944, Int.negSucc 44552453327261, Int.ofNat 42376272478533, Int.negSucc 37832679295606, Int.ofNat 32804551557648,
    Int.negSucc 23718913149993, Int.ofNat 15069593503862, Int.negSucc 1438163435825, Int.negSucc 9102350315439, Int.ofNat 23687335155384, Int.negSucc 30560764216053, Int.ofNat 38752435062486, Int.negSucc 34802802321932,
    Int.ofNat 30201618026644, Int.negSucc 14194379232779, Int.negSucc 288809800883, Int.ofNat 16622171971231, Int.negSucc 26695109425301, Int.ofNat 25338275056316, Int.negSucc 19961263153947, Int.ofNat 203927960440,
    Int.ofNat 9318452276463, Int.negSucc 20604816040082, Int.ofNat 15530712726294, Int.negSucc 2356696297837, Int.negSucc 4421570724395, Int.ofNat 16413012092844, Int.negSucc 6412578242903, Int.negSucc 1918339143746,
    Int.ofNat 6069302387468, Int.negSucc 12482560461507, Int.negSucc 1816550347152, Int.ofNat 10636369982167, Int.negSucc 5441707446353, Int.negSucc 3758754715139, Int.ofNat 9439794191705, Int.ofNat 1655263480426,
    Int.negSucc 6659943775634, Int.negSucc 2016123998210, Int.ofNat 2232331101871, Int.ofNat 1490864496847, Int.negSucc 183077518563, Int.negSucc 531901430391, Int.negSucc 110989337006, Int.ofNat 68462806887,
    Int.ofNat 34330666338, Int.ofNat 6436205650, Int.negSucc 2179369584, Int.negSucc 1605313378, Int.negSucc 316099730, Int.negSucc 56879951, Int.negSucc 2775326, Int.negSucc 84111,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1925779624745, Int.negSucc 2260127224889, Int.ofNat 1682116610002, Int.ofNat 2328375823206, Int.negSucc 4735730266854, Int.ofNat 11216034717158, Int.negSucc 14714249329403, Int.ofNat 23001862633785,
    Int.negSucc 25882765495830, Int.ofNat 33925783038889, Int.negSucc 33199034711094, Int.ofNat 37461163225981, Int.negSucc 29858110234331, Int.ofNat 26966838264749, Int.negSucc 12154770049445, Int.ofNat 2545099773031,
    Int.ofNat 12953901136648, Int.negSucc 22436610169120, Int.ofNat 26350058111827, Int.negSucc 26781229120957, Int.ofNat 12570310984963, Int.negSucc 4517713685916, Int.negSucc 14806762018307, Int.ofNat 17679355237532,
    Int.negSucc 18167818524304, Int.ofNat 9559629501736, Int.ofNat 8127173971994, Int.negSucc 10205036400199, Int.ofNat 15712276675089, Int.negSucc 3327015448875, Int.negSucc 8913427732457, Int.ofNat 9110134879475,
    Int.negSucc 9039884801100, Int.negSucc 5060303585388, Int.ofNat 12266803607945, Int.negSucc 5458821459673, Int.negSucc 6957396608311, Int.ofNat 11195145289498, Int.ofNat 4382291359457, Int.negSucc 7768126984840,
    Int.negSucc 3733388563529, Int.ofNat 2355130567715, Int.ofNat 2241879230948, Int.negSucc 27197504201, Int.negSucc 716761103219, Int.negSucc 190365482107, Int.ofNat 78862056137, Int.ofNat 48740831203,
    Int.ofNat 11389820335, Int.negSucc 2558234679, Int.negSucc 2271970562, Int.negSucc 470584377, Int.negSucc 88102317, Int.negSucc 4395522, Int.negSucc 136063, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16326109415500, Int.negSucc 28122204206558, Int.ofNat 32933474967325, Int.negSucc 28356203514240, Int.ofNat 33173879198310, Int.negSucc 27712383371481, Int.ofNat 31599934627407, Int.negSucc 24126299768266,
    Int.ofNat 25630764991128, Int.negSucc 15353126390410, Int.ofNat 13192435851683, Int.negSucc 917972401458, Int.negSucc 4656180720430, Int.ofNat 15115046296031, Int.negSucc 21105466722683, Int.ofNat 23324377511778,
    Int.negSucc 25057934471974, Int.ofNat 14705635893499, Int.negSucc 10572611161199, Int.negSucc 6942376524945, Int.ofNat 11100008498776, Int.negSucc 19885505064079, Int.ofNat 16102810713460, Int.negSucc 6104960432062,
    Int.negSucc 1245657262438, Int.ofNat 15516971602215, Int.negSucc 11430647962362, Int.ofNat 8234302548667, Int.ofNat 3241270052479, Int.negSucc 13023773455667, Int.ofNat 8676962653556, Int.negSucc 2712829854943,
    Int.negSucc 8999768442190, Int.ofNat 10348710481390, Int.negSucc 3070108750945, Int.negSucc 8214292605176, Int.ofNat 11320224574501, Int.ofNat 6405360760425, Int.negSucc 8244090097573, Int.negSucc 5285173872672,
    Int.ofNat 2285132085223, Int.ofNat 2975826292308, Int.ofNat 188565115567, Int.negSucc 898461525290, Int.negSucc 285030595510, Int.ofNat 84942899433, Int.ofNat 64975187671, Int.ofNat 17917116682,
    Int.negSucc 2812327567, Int.negSucc 3075706189, Int.negSucc 668669429, Int.negSucc 130123891, Int.negSucc 6638416, Int.negSucc 209926, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2804829022107, Int.ofNat 9653371329345, Int.negSucc 4456472024957, Int.ofNat 7069838218162, Int.negSucc 961625873302, Int.ofNat 1803571117159, Int.ofNat 4753677161624, Int.negSucc 5865689783280,
    Int.ofNat 11770144957323, Int.negSucc 14426089453326, Int.ofNat 17600728396629, Int.negSucc 20432976593297, Int.ofNat 18186625901921, Int.negSucc 19225127308660, Int.ofNat 10089285040309, Int.negSucc 8418512487119,
    Int.negSucc 4803519984076, Int.ofNat 6982568801941, Int.negSucc 16071335185907, Int.ofNat 14329399643939, Int.negSucc 11321618496943, Int.ofNat 5195742616963, Int.ofNat 6610095695279, Int.negSucc 8888679687884,
    Int.ofNat 14227158108397, Int.negSucc 5874754581484, Int.negSucc 1121365171927, Int.ofNat 8861537288643, Int.negSucc 11689710523761, Int.ofNat 4173448595612, Int.ofNat 2809298850775, Int.negSucc 11332103147278,
    Int.ofNat 6075501173525, Int.ofNat 709177425762, Int.negSucc 7079070986162, Int.ofNat 9929541861637, Int.ofNat 7035172593031, Int.negSucc 8113031049921, Int.negSucc 6283851686846, Int.ofNat 2086364301128,
    Int.ofNat 3567729647893, Int.ofNat 426256548780, Int.negSucc 1055969156471, Int.negSucc 384774102332, Int.ofNat 86061347954, Int.ofNat 81710219085, Int.ofNat 25716242129, Int.negSucc 2887820743,
    Int.negSucc 3985991725, Int.negSucc 907252215, Int.negSucc 183337610, Int.negSucc 9564692, Int.negSucc 309058, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6860837765476, Int.ofNat 13629330742274, Int.negSucc 14110053394633, Int.ofNat 13975101373258, Int.negSucc 14996336405624, Int.ofNat 14118771297647, Int.negSucc 15521156547655, Int.ofNat 12984801072619,
    Int.negSucc 14301410366625, Int.ofNat 9245485081039, Int.negSucc 9910459426596, Int.ofNat 2209124252102, Int.negSucc 2113089587653, Int.negSucc 6648677578258, Int.ofNat 6506046456825, Int.negSucc 12662874371529,
    Int.ofNat 10423557420284, Int.negSucc 10077699653588, Int.ofNat 5265400878223, Int.ofNat 1369674830143, Int.negSucc 5012485314058, Int.ofNat 11186906100585, Int.negSucc 7718091793927, Int.ofNat 6647943734311,
    Int.ofNat 2663398406649, Int.negSucc 6637386680554, Int.ofNat 9551955573508, Int.negSucc 6687085690183, Int.negSucc 2291743837487, Int.ofNat 5034783095365, Int.negSucc 10656695269825, Int.ofNat 1775540427081,
    Int.ofNat 4469926006535, Int.negSucc 4279426677475, Int.ofNat 7471905270615, Int.ofNat 6111713284943, Int.negSucc 7503730816929, Int.negSucc 6472244958479, Int.ofNat 1853850611401, Int.ofNat 3908613485409,
    Int.ofNat 635286653429, Int.negSucc 1170431359581, Int.negSucc 475949315067, Int.ofNat 82866451455, Int.ofNat 97273296026, Int.ofNat 34135829128, Int.negSucc 2762213750, Int.negSucc 4948867962,
    Int.negSucc 1175832100, Int.negSucc 246507201, Int.negSucc 13152254, Int.negSucc 434352, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1674922843238, Int.negSucc 5730203609892, Int.ofNat 2825987639912, Int.negSucc 4844991992357, Int.ofNat 1212967584398, Int.negSucc 2970998808333, Int.negSucc 1511603528637, Int.negSucc 96370380549,
    Int.negSucc 5048643659082, Int.ofNat 3325086905904, Int.negSucc 8362977261838, Int.ofNat 6002629835809, Int.negSucc 9520773325618, Int.ofNat 5972599236140, Int.negSucc 6487623950776, Int.ofNat 2011535842653,
    Int.ofNat 668784399033, Int.negSucc 3928769321927, Int.ofNat 7586959173419, Int.negSucc 6079902274115, Int.ofNat 7493893644694, Int.negSucc 161284823646, Int.negSucc 662580672751, Int.ofNat 7884171132468,
    Int.negSucc 6749671825246, Int.ofNat 4923879357915, Int.negSucc 1774420786682, Int.negSucc 7415767424166, Int.ofNat 4142649426466, Int.negSucc 7135755140864, Int.negSucc 700720786081, Int.ofNat 7002801196409,
    Int.negSucc 1227243789208, Int.ofNat 4534665904336, Int.ofNat 4060902587152, Int.negSucc 6566093701717, Int.negSucc 5816066357470, Int.ofNat 1668920658963, Int.ofNat 3934831602848, Int.ofNat 767780370988,
    Int.negSucc 1228590621290, Int.negSucc 544348231731, Int.ofNat 77152683457, Int.ofNat 109916060269, Int.ofNat 42233395062, Int.negSucc 2456237076, Int.negSucc 5890543848, Int.negSucc 1456124064,
    Int.negSucc 316392677, Int.negSucc 17266263, Int.negSucc 582946, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 1308165453740, Int.negSucc 6311397137386, Int.ofNat 2708475964404, Int.negSucc 6547826291966, Int.ofNat 2897948777510, Int.negSucc 6786896732166, Int.ofNat 2915497273490, Int.negSucc 6548946404354,
    Int.ofNat 2330328220993, Int.negSucc 5184375648102, Int.ofNat 728882884423, Int.negSucc 2209132950666, Int.negSucc 1817348002619, Int.ofNat 2017750387665, Int.negSucc 4129031487126, Int.ofNat 5654026608053,
    Int.negSucc 3921293339037, Int.ofNat 5885120759645, Int.ofNat 357525286151, Int.ofNat 1568218313279, Int.ofNat 6171115295558, Int.negSucc 3759228956564, Int.ofNat 6548976878304, Int.negSucc 4010494419887,
    Int.negSucc 1775142340212, Int.ofNat 719445648698, Int.negSucc 8849786297875, Int.ofNat 2125994219629, Int.negSucc 2234473916379, Int.negSucc 1009048047412, Int.ofNat 7685000192512, Int.ofNat 815605989855,
    Int.ofNat 1686446139532, Int.ofNat 1670814778053, Int.negSucc 5419780233073, Int.negSucc 4512002380961, Int.ofNat 1564011450812, Int.ofNat 3644896069419, Int.ofNat 794276556045, Int.negSucc 1224693748823,
    Int.negSucc 578638161722, Int.ofNat 71246624725, Int.ofNat 118133385203, Int.ofNat 48931290588, Int.negSucc 2033408352, Int.negSucc 6725968446, Int.negSucc 1723455422, Int.negSucc 387752558,
    Int.negSucc 21646559, Int.negSucc 747366, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1120420911317, Int.negSucc 1918134165947, Int.negSucc 2020318654873, Int.negSucc 2164189917860, Int.negSucc 1328854362564, Int.negSucc 2628173570548, Int.negSucc 116283400434, Int.negSucc 3191116633480,
    Int.ofNat 1564964989748, Int.negSucc 3534378554300, Int.ofNat 3370838620268, Int.negSucc 3069269033457, Int.ofNat 4530239596366, Int.negSucc 1118393854455, Int.ofNat 4045090856271, Int.ofNat 2392020287363,
    Int.ofNat 1497589155932, Int.ofNat 5892069385978, Int.negSucc 1879390372515, Int.ofNat 6080538468757, Int.negSucc 3365600712211, Int.ofNat 763245511107, Int.negSucc 1501220147888, Int.negSucc 6352971224375,
    Int.ofNat 1082054562409, Int.negSucc 6472987483288, Int.ofNat 810471611202, Int.ofNat 2144355471240, Int.negSucc 125201429758, Int.ofNat 6585674980802, Int.ofNat 1360115629726, Int.negSucc 616251149943,
    Int.negSucc 278938321662, Int.negSucc 4155142792864, Int.negSucc 2909893337091, Int.ofNat 1515068796861, Int.ofNat 3098507546218, Int.ofNat 713265896109, Int.negSucc 1160765749453, Int.negSucc 573259778003,
    Int.ofNat 67150904164, Int.ofNat 120946442606, Int.ofNat 53239373577, Int.negSucc 1585325254, Int.negSucc 7371148731, Int.negSucc 1950030800, Int.negSucc 453842484, Int.negSucc 25922280,
    Int.negSucc 915524, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1181205587292, Int.ofNat 2732163684571, Int.negSucc 2222757045305, Int.ofNat 2915018296246, Int.negSucc 1762994420713, Int.ofNat 3192752380580, Int.negSucc 873747164450, Int.ofNat 3373062611473,
    Int.ofNat 566876924589, Int.ofNat 3162903629389, Int.ofNat 2551973509853, Int.ofNat 2262023773278, Int.ofNat 4697073051482, Int.ofNat 606289402900, Int.ofNat 5999122745218, Int.negSucc 1319343412578,
    Int.ofNat 5000822782436, Int.negSucc 2462730525465, Int.ofNat 910347391443, Int.negSucc 1944371055925, Int.negSucc 4524227734797, Int.negSucc 253255223284, Int.negSucc 6643313462916, Int.ofNat 829121341754,
    Int.negSucc 2130744569511, Int.ofNat 623608557921, Int.ofNat 4595467394875, Int.ofNat 665831144886, Int.ofNat 4328690189378, Int.ofNat 760653097995, Int.negSucc 2086482557892, Int.negSucc 1332563406519,
    Int.negSucc 2864368898727, Int.negSucc 1386132257462, Int.ofNat 1463339737254, Int.ofNat 2398855485331, Int.ofNat 550640817492, Int.negSucc 1045642122163, Int.negSucc 529812439659, Int.ofNat 65803463220,
    Int.ofNat 118078708672, Int.ofNat 54483805155, Int.negSucc 1206454476, Int.negSucc 7756786344, Int.negSucc 2109563088, Int.negSucc 507396351, Int.negSucc 29657275, Int.negSucc 1071833,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 997494430390, Int.ofNat 3864359281511, Int.ofNat 1921173467592, Int.ofNat 4182420343859, Int.ofNat 1677893715363, Int.ofNat 4740271417605, Int.ofNat 1212230606033, Int.ofNat 5343555984408,
    Int.ofNat 482502153352, Int.ofNat 5628797544559, Int.negSucc 465597303072, Int.ofNat 5060966909323, Int.negSucc 1414312354916, Int.ofNat 3107081532375, Int.negSucc 1967752332702, Int.negSucc 289740786221,
    Int.negSucc 1747257084886, Int.negSucc 4052410090709, Int.negSucc 775089116624, Int.negSucc 5835037636574, Int.ofNat 331055443021, Int.negSucc 3530607447703, Int.ofNat 868048505939, Int.ofNat 1736606528256,
    Int.ofNat 869419289154, Int.ofNat 4757401464305, Int.ofNat 692498280786, Int.ofNat 1793468861730, Int.negSucc 198003951012, Int.negSucc 2647465673336, Int.negSucc 1471246784001, Int.negSucc 1661993712004,
    Int.negSucc 223720980505, Int.ofNat 1351903355685, Int.ofNat 1664720119908, Int.ofNat 349638981499, Int.negSucc 893274963582, Int.negSucc 456477584858, Int.ofNat 66774120118, Int.ofNat 109986228491,
    Int.ofNat 52471621959, Int.negSucc 966914381, Int.negSucc 7840218859, Int.negSucc 2182238151, Int.negSucc 541913363, Int.negSucc 32420677, Int.negSucc 1199432, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2344253628857, Int.negSucc 572387762753, Int.ofNat 4581613743227, Int.negSucc 716272462087, Int.ofNat 4213393676988, Int.negSucc 981700468311, Int.ofNat 3453945563404, Int.negSucc 1310533473175,
    Int.ofNat 2141103558637, Int.negSucc 1592207590236, Int.ofNat 196347228097, Int.negSucc 1667701358077, Int.negSucc 2179713811500, Int.negSucc 1385903028500, Int.negSucc 4303114598154, Int.negSucc 719482843671,
    Int.negSucc 5031601040861, Int.ofNat 132684220215, Int.negSucc 3370780184834, Int.ofNat 805561915116, Int.ofNat 315649982399, Int.ofNat 1028463445790, Int.ofNat 3539002160928, Int.ofNat 786310506121,
    Int.ofNat 3268930414119, Int.ofNat 112826257195, Int.negSucc 235863445774, Int.negSucc 839577194659, Int.negSucc 2438272270279, Int.negSucc 1007749947506, Int.negSucc 670490490380, Int.ofNat 455043522622,
    Int.ofNat 1155887137920, Int.ofNat 1001593184701, Int.ofNat 155928191736, Int.negSucc 720641538845, Int.negSucc 365730306791, Int.ofNat 68522335551, Int.ofNat 97744448351, Int.ofNat 47537640382,
    Int.negSucc 893115798, Int.negSucc 7612903348, Int.negSucc 2158731023, Int.negSucc 552943476, Int.negSucc 33867579, Int.negSucc 1283113, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 720696001374, Int.negSucc 741543937075, Int.negSucc 1441320746655, Int.negSucc 1115506422616, Int.negSucc 1427123178024, Int.negSucc 1831878874122, Int.negSucc 1358717690691, Int.negSucc 2790917249095,
    Int.negSucc 1178623198365, Int.negSucc 3764337018503, Int.negSucc 834581644596, Int.negSucc 4351924228353, Int.negSucc 319380575334, Int.negSucc 4038996379795, Int.ofNat 286082934689, Int.negSucc 2457673989363,
    Int.ofNat 804879681310, Int.ofNat 150292409977, Int.ofNat 1028768423221, Int.ofNat 2591209867680, Int.ofNat 832009566471, Int.ofNat 3168843248762, Int.ofNat 246010368694, Int.ofNat 1253519289478,
    Int.negSucc 506647523125, Int.negSucc 1337672476835, Int.negSucc 912452595550, Int.negSucc 1757029866808, Int.negSucc 362720932459, Int.ofNat 20040169058, Int.ofNat 686612099545, Int.ofNat 891788940152,
    Int.ofNat 480348346488, Int.ofNat 4068023799, Int.negSucc 545387930909, Int.negSucc 271161878333, Int.ofNat 69081676280, Int.ofNat 82828916800, Int.ofNat 40458518373, Int.negSucc 963213014,
    Int.negSucc 7101715283, Int.negSucc 2042157086, Int.negSucc 539023361, Int.negSucc 33809256, Int.negSucc 1312275, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1865083218155, Int.negSucc 559627886889, Int.negSucc 3750550245667, Int.negSucc 478470592706, Int.negSucc 3773223688847, Int.negSucc 311473469939, Int.negSucc 3684370216194, Int.negSucc 57183033668,
    Int.negSucc 3308933142939, Int.ofNat 267748001729, Int.negSucc 2462192797410, Int.ofNat 611428368996, Int.negSucc 1065311490620, Int.ofNat 879027778665, Int.ofNat 685685699273, Int.ofNat 951099246682,
    Int.ofNat 2204364575244, Int.ofNat 736698127593, Int.ofNat 2670692493933, Int.ofNat 245924399310, Int.ofNat 1622490926390, Int.negSucc 354407223103, Int.negSucc 317026907864, Int.negSucc 740834782777,
    Int.negSucc 1528112938360, Int.negSucc 567026573940, Int.negSucc 947981352841, Int.ofNat 139961424561, Int.ofNat 387651613935, Int.ofNat 610397175887, Int.ofNat 605002715601, Int.ofNat 128554592280,
    Int.negSucc 89854897913, Int.negSucc 383362496933, Int.negSucc 184454010700, Int.ofNat 66853220817, Int.ofNat 66847030436, Int.ofNat 32263109768, Int.negSucc 1118367372, Int.negSucc 6363841358,
    Int.negSucc 1847398749, Int.negSucc 501992993, Int.negSucc 32253314, Int.negSucc 1283113, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 272669445975, Int.negSucc 1709207584606, Int.ofNat 570864973633, Int.negSucc 1500294561902, Int.ofNat 641613413751, Int.negSucc 1064914941023, Int.ofNat 738591756562, Int.negSucc 391453387845,
    Int.ofNat 826574604431, Int.ofNat 479554567939, Int.ofNat 853872383723, Int.ofNat 1398243177909, Int.ofNat 761716903040, Int.ofNat 2075862225812, Int.ofNat 509107221244, Int.ofNat 2152074855078,
    Int.ofNat 111018376069, Int.ofNat 1415014786275, Int.negSucc 327481871678, Int.ofNat 102275627088, Int.negSucc 614817251809, Int.negSucc 1016919554350, Int.negSucc 554158267656, Int.negSucc 1134030668294,
    Int.negSucc 119747999916, Int.negSucc 281389192389, Int.ofNat 368000341164, Int.ofNat 484281240433, Int.ofNat 393553822271, Int.ofNat 346243224511, Int.negSucc 65202956484, Int.negSucc 127977386592,
    Int.negSucc 246404102446, Int.negSucc 113356734156, Int.ofNat 61171419775, Int.ofNat 51280837712, Int.ofNat 24000443680, Int.negSucc 1284631602, Int.negSucc 5476571557, Int.negSucc 1598007058,
    Int.negSucc 446598981, Int.negSucc 29402077, Int.negSucc 1199432, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 505396474635, Int.ofNat 716016260331, Int.ofNat 1077215698055, Int.ofNat 698190940760, Int.ofNat 1261312801045, Int.ofNat 652235941824, Int.ofNat 1513191034012, Int.ofNat 560188104247,
    Int.ofNat 1739653863086, Int.ofNat 403146299157, Int.ofNat 1805620154823, Int.ofNat 173642392985, Int.ofNat 1567565008880, Int.negSucc 107399379325, Int.ofNat 955620145972, Int.negSucc 376497274407,
    Int.ofNat 84042526637, Int.negSucc 531745163464, Int.negSucc 700629289706, Int.negSucc 473623927766, Int.negSucc 967496841210, Int.negSucc 186104958185, Int.negSucc 562793437634, Int.ofNat 183794369741,
    Int.ofNat 116160881808, Int.ofNat 357403810424, Int.ofNat 408744199218, Int.ofNat 170133672806, Int.ofNat 150797717968, Int.negSucc 137858493541, Int.negSucc 124699081547, Int.negSucc 140912874985,
    Int.negSucc 61054877031, Int.ofNat 52446048635, Int.ofNat 37289895923, Int.ofNat 16534504732, Int.negSucc 1396668194, Int.negSucc 4524412984, Int.negSucc 1321562246, Int.negSucc 379501887,
    Int.negSucc 25609662, Int.negSucc 1071833, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 65782079928, Int.ofNat 1444062715919, Int.ofNat 111378222635, Int.ofNat 1414772668626, Int.ofNat 50993826993, Int.ofNat 1331983084144, Int.negSucc 47488259486, Int.ofNat 1154588278033,
    Int.negSucc 175597712013, Int.ofNat 842828064136, Int.negSucc 312542102891, Int.ofNat 390224220948, Int.negSucc 421207149767, Int.negSucc 138121665822, Int.negSucc 452256933510, Int.negSucc 588287972192,
    Int.negSucc 363153933368, Int.negSucc 764773122507, Int.negSucc 152719019895, Int.negSucc 562067493712, Int.ofNat 105443073955, Int.negSucc 108041817064, Int.ofNat 270606254250, Int.ofNat 256628612607,
    Int.ofNat 224660283459, Int.ofNat 265100672959, Int.ofNat 12990295511, Int.ofNat 29519456993, Int.negSucc 135355313312, Int.negSucc 98678864647, Int.negSucc 67628252721, Int.negSucc 26790135228,
    Int.ofNat 41893916342, Int.ofNat 25603444424, Int.ofNat 10417591232, Int.negSucc 1414918834, Int.negSucc 3586373150, Int.negSucc 1044744240, Int.negSucc 307972135, Int.negSucc 21310244,
    Int.negSucc 915524, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 210863232884, Int.negSucc 324681708536, Int.ofNat 385556256823, Int.negSucc 339094936936, Int.ofNat 277091344284, Int.negSucc 361827558255, Int.ofNat 99939604776, Int.negSucc 380384941619,
    Int.negSucc 129295762237, Int.negSucc 376438733947, Int.negSucc 369652933501, Int.negSucc 329415395798, Int.negSucc 551699074745, Int.negSucc 225253775677, Int.negSucc 594152584085, Int.negSucc 70067653910,
    Int.negSucc 449341932763, Int.ofNat 97582175050, Int.negSucc 160559946069, Int.ofNat 209947075766, Int.ofNat 122976603158, Int.ofNat 204027732279, Int.ofNat 231477944832, Int.ofNat 80680935546,
    Int.ofNat 129387878833, Int.negSucc 62369394088, Int.negSucc 27813342295, Int.negSucc 98836583010, Int.negSucc 66205571461, Int.negSucc 22660423268, Int.negSucc 7244433874, Int.ofNat 31041359634,
    Int.ofNat 16507991455, Int.ofNat 5861266215, Int.negSucc 1331591015, Int.negSucc 2725931082, Int.negSucc 789307002, Int.negSucc 238623852, Int.negSucc 16937421, Int.negSucc 747366,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 136687977981, Int.negSucc 328844958246, Int.negSucc 267460795374, Int.negSucc 357995297108, Int.negSucc 248100651831, Int.negSucc 406329188955, Int.negSucc 211133037740, Int.negSucc 453446881675,
    Int.negSucc 152052296167, Int.negSucc 469980957936, Int.negSucc 69948437300, Int.negSucc 424924849675, Int.ofNat 27360272283, Int.negSucc 301461007625, Int.ofNat 119409332572, Int.negSucc 117231777740,
    Int.ofNat 175158904901, Int.ofNat 66414666510, Int.ofNat 166127198615, Int.ofNat 167632266728, Int.ofNat 89536927651, Int.ofNat 142844591495, Int.negSucc 13960855906, Int.ofNat 37481178807,
    Int.negSucc 75604543336, Int.negSucc 42222990491, Int.negSucc 56903124565, Int.negSucc 37754469078, Int.ofNat 628858547, Int.ofNat 1913303882, Int.ofNat 21232097610, Int.ofNat 9914914245,
    Int.ofNat 2790643449, Int.negSucc 1165782589, Int.negSucc 1985289435, Int.negSucc 569734612, Int.negSucc 176482974, Int.negSucc 12855066, Int.negSucc 582946, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 175553444662, Int.negSucc 16525922309, Int.negSucc 346637631396, Int.negSucc 2344721255, Int.negSucc 330629382042, Int.ofNat 24860854225, Int.negSucc 296320918017, Int.ofNat 61888157815,
    Int.negSucc 236142151787, Int.ofNat 102136873584, Int.negSucc 147540479202, Int.ofNat 134805672775, Int.negSucc 39929899091, Int.ofNat 146264733613, Int.ofNat 61612572730, Int.ofNat 125189463361,
    Int.ofNat 122623773980, Int.ofNat 71139599040, Int.ofNat 118882465772, Int.ofNat 1857674380, Int.ofNat 59932402314, Int.negSucc 49969104990, Int.negSucc 7722694998, Int.negSucc 57036195017,
    Int.negSucc 35100750854, Int.negSucc 24261173007, Int.negSucc 17709504668, Int.ofNat 9564894645, Int.ofNat 4787257440, Int.ofNat 13315138306, Int.ofNat 5477585830, Int.ofNat 946414184,
    Int.negSucc 951886055, Int.negSucc 1384296197, Int.negSucc 392774253, Int.negSucc 124548088, Int.negSucc 9314104, Int.negSucc 434352, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 55031627675, Int.negSucc 104372044983, Int.ofNat 111776449213, Int.negSucc 89264048489, Int.ofNat 115920301542, Int.negSucc 59671741853, Int.ofNat 119554560771, Int.negSucc 18075454136,
    Int.ofNat 118103858718, Int.ofNat 29341389016, Int.ofNat 106364285417, Int.ofNat 71653738580, Int.ofNat 80634623871, Int.ofNat 95036177005, Int.ofNat 41820759391, Int.ofNat 88915923831,
    Int.negSucc 1951839119, Int.ofNat 54629321974, Int.negSucc 36151990788, Int.ofNat 9728672773, Int.negSucc 46729024921, Int.negSucc 20330444351, Int.negSucc 31247779972, Int.negSucc 21898270277,
    Int.negSucc 4788092750, Int.negSucc 6058932115, Int.ofNat 10539486124, Int.ofNat 4545073539, Int.ofNat 7570014006, Int.ofNat 2722202923, Int.negSucc 5317437, Int.negSucc 726744111,
    Int.negSucc 923306913, Int.negSucc 258514683, Int.negSucc 83840062, Int.negSucc 6440152, Int.negSucc 309058, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20336565866, Int.ofNat 79445787209, Int.ofNat 43661656237, Int.ofNat 75653611064, Int.ofNat 51716891548, Int.ofNat 67399739850, Int.ofNat 62090153446, Int.ofNat 53770896975,
    Int.ofNat 70350947631, Int.ofNat 34453231469, Int.ofNat 71244361597, Int.ofNat 10839617453, Int.ofNat 60717730795, Int.negSucc 13100344791, Int.ofNat 38820256324, Int.negSucc 31101508600,
    Int.ofNat 11733294207, Int.negSucc 36934756936, Int.negSucc 9839078963, Int.negSucc 28534156902, Int.negSucc 17119548745, Int.negSucc 11290389894, Int.negSucc 10666870538, Int.ofNat 3758134996,
    Int.negSucc 631768807, Int.ofNat 8160481206, Int.ofNat 3222721398, Int.ofNat 3820291772, Int.ofNat 1161366747, Int.negSucc 385524529, Int.negSucc 519934792, Int.negSucc 588524162,
    Int.negSucc 162368201, Int.negSucc 53809196, Int.negSucc 4247796, Int.negSucc 209926, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6817924466, Int.ofNat 54845188489, Int.ofNat 11378599149, Int.ofNat 55550740325, Int.ofNat 4860324623, Int.ofNat 55777945357, Int.negSucc 5070380123, Int.ofNat 53523124646,
    Int.negSucc 16773387767, Int.ofNat 46769342902, Int.negSucc 27714809168, Int.ofNat 34700235688, Int.negSucc 34760047904, Int.ofNat 18884421931, Int.negSucc 35119403235, Int.ofNat 3487888691,
    Int.negSucc 27862990995, Int.negSucc 6422425481, Int.negSucc 15250598497, Int.negSucc 8181831114, Int.negSucc 2512770835, Int.negSucc 3989554196, Int.ofNat 4872574444, Int.ofNat 582188480,
    Int.ofNat 5174752717, Int.ofNat 1689717214, Int.ofNat 1833373057, Int.ofNat 399604443, Int.negSucc 359277036, Int.negSucc 329422440, Int.negSucc 348456568, Int.negSucc 96408500,
    Int.negSucc 32861031, Int.negSucc 2671423, Int.negSucc 136063, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r0_e0_M : List (List Int) := c2_LHB_3_r0_e0_p0 ++ c2_LHB_3_r0_e0_p1 ++ c2_LHB_3_r0_e0_p2 ++ c2_LHB_3_r0_e0_p3 ++ c2_LHB_3_r0_e0_p4 ++ c2_LHB_3_r0_e0_p5 ++ c2_LHB_3_r0_e0_p6
private def c2_LHB_3_r0_e0 : List (List Int) × Nat := (c2_LHB_3_r0_e0_M, 11379296211573637)
private def c2_LHB_3_r0 : List (List (List Int) × Nat) := [c2_LHB_3_r0_e0]

private def c2_LHB_3_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 121214923255252612, Int.ofNat 1330853943401282090, Int.negSucc 4556533296736291096, Int.ofNat 6446039636819745821, Int.negSucc 5365957243764950258, Int.ofNat 2282444088939860518, Int.ofNat 547086945306746672, Int.negSucc 1679888024355822392,
    Int.ofNat 1292681797896508900, Int.negSucc 415593900394457992, Int.negSucc 164382411091087555, Int.ofNat 298460285656109490, Int.negSucc 202521561085147619, Int.ofNat 86916395110951570, Int.negSucc 24956067138360585, Int.ofNat 4651919477105160,
    Int.negSucc 675841925583533, Int.ofNat 238512131930416, Int.negSucc 84150773847342, Int.negSucc 28336240333792, Int.ofNat 35455149126895, Int.ofNat 1761227675755, Int.negSucc 12689480655734, Int.ofNat 2680772034090,
    Int.ofNat 5330626802891, Int.negSucc 1716883020021, Int.negSucc 2633715848947, Int.ofNat 1890904484751, Int.negSucc 225591710697, Int.negSucc 2292983910800, Int.ofNat 421380531171, Int.negSucc 75416404032,
    Int.negSucc 343753515483, Int.ofNat 1296664097162, Int.ofNat 560064243522, Int.ofNat 338200470666, Int.ofNat 786637111161, Int.negSucc 903324275731, Int.negSucc 1532937564159, Int.negSucc 69550120384,
    Int.ofNat 142204598688, Int.negSucc 99955713229, Int.ofNat 1009623143062, Int.ofNat 1214784553392, Int.negSucc 443037239535, Int.negSucc 1401754505950, Int.negSucc 506192933540, Int.ofNat 608995650561,
    Int.ofNat 635907474435, Int.ofNat 46788859922, Int.negSucc 257760413418, Int.negSucc 160756636990, Int.ofNat 2116808617, Int.ofNat 55955951236, Int.ofNat 31292387419, Int.ofNat 1673481991,
    Int.negSucc 6806563149, Int.negSucc 4377990925, Int.negSucc 933800964, Int.ofNat 385329628, Int.ofNat 376261162, Int.ofNat 158017293, Int.ofNat 16809900, Int.negSucc 13620201,
    Int.negSucc 12939911, Int.negSucc 5824887, Int.negSucc 2124096, Int.negSucc 601507, Int.negSucc 150896, Int.negSucc 31638, Int.negSucc 6001, Int.negSucc 976,
    Int.negSucc 145, Int.negSucc 18, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 4537486095845239833, Int.negSucc 10727367755113701357, Int.ofNat 13588835347815945029, Int.negSucc 13664972755832938775, Int.ofNat 9316788080322792002, Int.negSucc 2809128803886537376, Int.negSucc 2110377213401563454, Int.ofNat 3542377447170411817,
    Int.negSucc 2356649053474988122, Int.ofNat 587498471542805308, Int.ofNat 438748212871605871, Int.negSucc 603802218796556641, Int.ofNat 378980441300363789, Int.negSucc 153208221932324759, Int.ofNat 40930030017239066, Int.negSucc 6796288291615179,
    Int.ofNat 911855133679150, Int.negSucc 418931673602795, Int.ofNat 145308438256598, Int.ofNat 65993111547182, Int.negSucc 64489038706664, Int.negSucc 8660065221970, Int.ofNat 30671288654310, Int.negSucc 3786757962008,
    Int.negSucc 10309335283799, Int.ofNat 6351339581242, Int.ofNat 1485251195623, Int.negSucc 2950221353883, Int.negSucc 1887155327861, Int.negSucc 787314533500, Int.ofNat 552380997253, Int.negSucc 2084586790283,
    Int.ofNat 109966856558, Int.ofNat 3545779823989, Int.ofNat 239384715518, Int.ofNat 375816474124, Int.ofNat 2210969216434, Int.negSucc 1876697141198, Int.negSucc 3360154059679, Int.negSucc 53204556932,
    Int.ofNat 394893820353, Int.negSucc 189592849480, Int.ofNat 1952142638333, Int.ofNat 2423352802856, Int.negSucc 853564879372, Int.negSucc 2847568003280, Int.negSucc 1000036211256, Int.ofNat 1260315631205,
    Int.ofNat 1248508938771, Int.ofNat 83961207961, Int.negSucc 509785172530, Int.negSucc 325117145782, Int.ofNat 8537550295, Int.ofNat 112519154360, Int.ofNat 60985680590, Int.ofNat 3873439547,
    Int.negSucc 14094258394, Int.negSucc 8593219150, Int.negSucc 1797276341, Int.ofNat 723532777, Int.ofNat 794430518, Int.ofNat 289048705, Int.ofNat 43000623, Int.negSucc 31578945,
    Int.negSucc 24452961, Int.negSucc 11967647, Int.negSucc 4103820, Int.negSucc 1212959, Int.negSucc 292438, Int.negSucc 63221, Int.negSucc 11616, Int.negSucc 1937,
    Int.negSucc 279, Int.negSucc 37, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 11311766749399320914, Int.ofNat 21287360485547087548, Int.negSucc 17165857287610283341, Int.ofNat 10583663726663162399, Int.negSucc 3222194737616757166, Int.negSucc 2371195615238699918, Int.ofNat 4532120012064370712, Int.negSucc 3643166532329698183,
    Int.ofNat 1530570320895775073, Int.ofNat 113803638174237449, Int.negSucc 709835797460160997, Int.ofNat 592988094661822250, Int.negSucc 294686807602063605, Int.ofNat 94507266340378256, Int.negSucc 17244075808927457, Int.ofNat 730718941365392,
    Int.negSucc 2838355768675, Int.ofNat 317231575959804, Int.negSucc 84771196870887, Int.negSucc 91346522766268, Int.ofNat 60435233775921, Int.ofNat 17170546508044, Int.negSucc 25019528320412, Int.ofNat 231045685856,
    Int.ofNat 11872566322231, Int.negSucc 1853051709541, Int.negSucc 6260458500965, Int.ofNat 3353621513079, Int.ofNat 2159094029, Int.negSucc 4462342712411, Int.ofNat 608438411440, Int.negSucc 130012168970,
    Int.negSucc 421364148900, Int.ofNat 2546394867049, Int.ofNat 990040268023, Int.ofNat 776115891806, Int.ofNat 1517108174049, Int.negSucc 1982407935290, Int.negSucc 3013784684691, Int.negSucc 32438409117,
    Int.ofNat 279110062391, Int.negSucc 166261169210, Int.ofNat 2081065590207, Int.ofNat 2366636681896, Int.negSucc 1006728194833, Int.negSucc 2807211929139, Int.negSucc 921206150647, Int.ofNat 1265074056103,
    Int.ofNat 1246225464177, Int.ofNat 58286853580, Int.negSucc 523582141109, Int.negSucc 311378156302, Int.ofNat 12730683078, Int.ofNat 112790111963, Int.ofNat 60571321299, Int.ofNat 2002200767,
    Int.negSucc 13842240076, Int.negSucc 8530570627, Int.negSucc 1710587054, Int.ofNat 814104840, Int.ofNat 745616600, Int.ofNat 303182829, Int.ofNat 28813667, Int.negSucc 28437348,
    Int.negSucc 25510572, Int.negSucc 11356441, Int.negSucc 4080577, Int.negSucc 1148144, Int.negSucc 284738, Int.negSucc 59336, Int.negSucc 11129, Int.negSucc 1797,
    Int.negSucc 263, Int.negSucc 34, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 7974790226715699774, Int.negSucc 12979991720293149261, Int.ofNat 5586080903627758455, Int.ofNat 2587105341136916642, Int.negSucc 7909076176016748087, Int.ofNat 8779543839040560305, Int.negSucc 6184308793397939955, Int.ofNat 2539389491716209942,
    Int.ofNat 107008035361230467, Int.negSucc 1104295006872326814, Int.ofNat 963574525095867198, Int.negSucc 486647290366678804, Int.ofNat 144003919651771157, Int.negSucc 9857452252383838, Int.negSucc 11833002893200259, Int.ofNat 5225079211861505,
    Int.negSucc 514519242732788, Int.negSucc 273597722366862, Int.negSucc 6318262354878, Int.ofNat 123594484800625, Int.negSucc 37736413837647, Int.negSucc 34515979535123, Int.ofNat 28001923732954, Int.ofNat 6155752765009,
    Int.negSucc 11781160174671, Int.ofNat 2594662271959, Int.ofNat 3079047985918, Int.negSucc 1826187498014, Int.negSucc 3177922581730, Int.negSucc 848221092613, Int.ofNat 1219936702501, Int.negSucc 2205065741668,
    Int.ofNat 94737134117, Int.ofNat 3721022643712, Int.ofNat 213271848489, Int.ofNat 321278772739, Int.ofNat 2037258279116, Int.negSucc 2068307448621, Int.negSucc 3258299540714, Int.ofNat 93433207346,
    Int.ofNat 390156248332, Int.negSucc 91392702255, Int.ofNat 2071244609330, Int.ofNat 2270857754370, Int.negSucc 1085673568906, Int.negSucc 2838163616428, Int.negSucc 825632059087, Int.ofNat 1351579575043,
    Int.ofNat 1198674223305, Int.ofNat 10896506553, Int.negSucc 523903758850, Int.negSucc 303704450273, Int.ofNat 24511730699, Int.ofNat 114348905524, Int.ofNat 56844250175, Int.ofNat 1159281232,
    Int.negSucc 14429400226, Int.negSucc 8180122320, Int.negSucc 1470945933, Int.ofNat 804978904, Int.ofNat 775790141, Int.ofNat 266647861, Int.ofNat 31760620, Int.negSucc 32968868,
    Int.negSucc 24021543, Int.negSucc 11271903, Int.negSucc 3807421, Int.negSucc 1097867, Int.negSucc 261457, Int.negSucc 55265, Int.negSucc 10025, Int.negSucc 1632,
    Int.negSucc 232, Int.negSucc 30, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 5226453387764688129, Int.negSucc 12456337537299670436, Int.ofNat 16619242899996072467, Int.negSucc 19014069626501526350, Int.ofNat 16957393181150961006, Int.negSucc 11029191402134525520, Int.ofNat 4233953540996013926, Int.ofNat 526066797962801698,
    Int.negSucc 2285307745921719940, Int.ofNat 1937359321098548556, Int.negSucc 939684577433404639, Int.ofNat 215548308784827434, Int.ofNat 57679591057840348, Int.negSucc 75451577061620319, Int.ofNat 33129926991366763, Int.negSucc 7122970425109381,
    Int.ofNat 23023826748321, Int.ofNat 286654747100897, Int.ofNat 132421655404139, Int.negSucc 147919799982042, Int.ofNat 7486369503469, Int.ofNat 51478774544344, Int.negSucc 15725280290950, Int.negSucc 15026258127589,
    Int.ofNat 12664038739452, Int.ofNat 3555937912510, Int.negSucc 8334129362693, Int.ofNat 1534577854410, Int.ofNat 1153494254902, Int.negSucc 3773928689356, Int.negSucc 95618895566, Int.negSucc 187939696097,
    Int.ofNat 418264341588, Int.ofNat 2428289722307, Int.ofNat 564116239195, Int.ofNat 1054168268292, Int.ofNat 1348683869352, Int.negSucc 2485746928896, Int.negSucc 2836772568129, Int.ofNat 279557618994,
    Int.ofNat 262019474450, Int.negSucc 56502561025, Int.ofNat 2247246944867, Int.ofNat 2153655765314, Int.negSucc 1356663461986, Int.negSucc 2791601025247, Int.negSucc 642756851704, Int.ofNat 1392207064274,
    Int.ofNat 1159195190550, Int.negSucc 45385578356, Int.negSucc 542024931533, Int.negSucc 279261934510, Int.ofNat 37071535203, Int.ofNat 114303204500, Int.ofNat 54276707116, Int.negSucc 1820152971,
    Int.negSucc 14362283700, Int.negSucc 7821466225, Int.negSucc 1256140214, Int.ofNat 926610373, Int.ofNat 719852873, Int.ofNat 265043985, Int.ofNat 15374846, Int.negSucc 31451439,
    Int.negSucc 24319041, Int.negSucc 10478547, Int.negSucc 3605696, Int.negSucc 994882, Int.negSucc 238377, Int.negSucc 48751, Int.negSucc 8833, Int.negSucc 1397,
    Int.negSucc 197, Int.negSucc 25, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 15561184972929145063, Int.ofNat 30868387825279807577, Int.negSucc 29026252445553171232, Int.ofNat 23751651109796748596, Int.negSucc 15011347065373893391, Int.ofNat 5404006938828962079, Int.ofNat 1663188061976739392, Int.negSucc 4488939949586336866,
    Int.ofNat 3894022804491433077, Int.negSucc 1989934154028765703, Int.ofNat 456047342213379882, Int.ofNat 195127007471046272, Int.negSucc 250147458425103534, Int.ofNat 126684301501744678, Int.negSucc 35649284542705523, Int.ofNat 3552265343525795,
    Int.ofNat 1087791824287379, Int.negSucc 151056710917666, Int.negSucc 300093799134334, Int.ofNat 143982881360142, Int.ofNat 49251047632824, Int.negSucc 68089996801465, Int.ofNat 7290325759883, Int.ofNat 24125249071358,
    Int.negSucc 8998099291293, Int.negSucc 5825144317674, Int.ofNat 4423930392629, Int.ofNat 1286344195939, Int.negSucc 5207350596462, Int.negSucc 1448698811663, Int.ofNat 2431202531780, Int.negSucc 2136847341993,
    Int.ofNat 34275014341, Int.ofNat 3868410482900, Int.ofNat 237134259316, Int.ofNat 259535282311, Int.ofNat 1581272905239, Int.negSucc 2416817044936, Int.negSucc 2957679971713, Int.ofNat 365818507208,
    Int.ofNat 355998018290, Int.ofNat 122953910878, Int.ofNat 2280665458121, Int.ofNat 1917945917680, Int.negSucc 1529927544808, Int.negSucc 2762894163186, Int.negSucc 467156861713, Int.ofNat 1502284285512,
    Int.ofNat 1080093468805, Int.negSucc 129334256911, Int.negSucc 541432642314, Int.negSucc 257540018874, Int.ofNat 54092655625, Int.ofNat 115679037487, Int.ofNat 48194493322, Int.negSucc 3850042388,
    Int.negSucc 14778738269, Int.negSucc 7284882405, Int.negSucc 861417162, Int.ofNat 936090958, Int.ofNat 728478968, Int.ofNat 222648193, Int.ofNat 11623463, Int.negSucc 34875948,
    Int.negSucc 22896537, Int.negSucc 9934491, Int.negSucc 3255539, Int.negSucc 893987, Int.negSucc 207584, Int.negSucc 41929, Int.negSucc 7406, Int.negSucc 1148,
    Int.negSucc 158, Int.negSucc 19, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 13462866831419678376, Int.negSucc 25229003707641825282, Int.ofNat 20044767968925041343, Int.negSucc 11810654353647914082, Int.ofNat 2526856482331677157, Int.ofNat 4721723866804863798, Int.negSucc 7728861102745300756, Int.ofNat 6672571181313200009,
    Int.negSucc 3668833472207839106, Int.ofNat 979555882899057081, Int.ofNat 362335998654853525, Int.negSucc 579414743449003598, Int.ofNat 344859644688452304, Int.negSucc 118659480731520581, Int.ofNat 18817180280887707, Int.ofNat 2623293357099801,
    Int.negSucc 1578728290898717, Int.negSucc 306422749910817, Int.ofNat 452114631762374, Int.negSucc 77715395336245, Int.negSucc 113213169236527, Int.ofNat 69748064162071, Int.ofNat 21067062101263, Int.negSucc 33541954138975,
    Int.ofNat 4716154013828, Int.ofNat 12677251454027, Int.negSucc 8271132888350, Int.negSucc 2664058101830, Int.ofNat 2028073066887, Int.negSucc 1722279269682, Int.negSucc 1085915531586, Int.negSucc 670348914907,
    Int.ofNat 1849983811508, Int.ofNat 2331044645624, Int.negSucc 217852511795, Int.ofNat 1413584180606, Int.ofNat 1063617588922, Int.negSucc 3212645077829, Int.negSucc 2479715111958, Int.ofNat 755337551639,
    Int.ofNat 234543501541, Int.ofNat 156070022187, Int.ofNat 2452121977499, Int.ofNat 1723421340651, Int.negSucc 1887882460104, Int.negSucc 2677573946724, Int.negSucc 172047376018, Int.ofNat 1554041888058,
    Int.ofNat 983974087083, Int.negSucc 207865366585, Int.negSucc 553913320873, Int.negSucc 221300068109, Int.ofNat 73260028646, Int.ofNat 113279233705, Int.ofNat 43194157455, Int.negSucc 7424581386,
    Int.negSucc 14702463155, Int.negSucc 6561927946, Int.negSucc 562736745, Int.ofNat 1057656897, Int.ofNat 662741451, Int.ofNat 203886814, Int.negSucc 3756240, Int.negSucc 34722163,
    Int.negSucc 22122680, Int.negSucc 9046944, Int.negSucc 2904638, Int.negSucc 775036, Int.negSucc 175327, Int.negSucc 34700, Int.negSucc 5927, Int.negSucc 904,
    Int.negSucc 119, Int.negSucc 14, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 2689385722475309673, Int.ofNat 3858764139442230135, Int.ofNat 278971793530431134, Int.negSucc 5640350458202342984, Int.ofNat 10003207348269965230, Int.negSucc 11365284847337690093, Int.ofNat 9306693313700913692, Int.negSucc 5300653992390877135,
    Int.ofNat 1545663042443962763, Int.ofNat 575234222718129731, Int.negSucc 1063228207718595969, Int.ofNat 722170634221355287, Int.negSucc 291367844126950928, Int.ofNat 60330316300617237, Int.ofNat 4124267452592614, Int.negSucc 5915535407652278,
    Int.ofNat 481962631506408, Int.ofNat 951688901678801, Int.negSucc 465280672651833, Int.negSucc 60953903281636, Int.ofNat 179148221564911, Int.negSucc 49591727758584, Int.negSucc 45600614114877, Int.ofNat 34831812177668,
    Int.ofNat 7438654834117, Int.negSucc 16435373442374, Int.ofNat 1324656501497, Int.ofNat 6728288216265, Int.negSucc 6237205130067, Int.negSucc 3198407116728, Int.ofNat 3575196446538, Int.negSucc 1300774080218,
    Int.ofNat 9767613899, Int.ofNat 3551612611607, Int.ofNat 405640538029, Int.ofNat 310029235390, Int.ofNat 669422126834, Int.negSucc 2850976745029, Int.negSucc 2290884253809, Int.ofNat 717077606730,
    Int.ofNat 254315713912, Int.ofNat 476764720130, Int.ofNat 2507967264927, Int.ofNat 1287194224320, Int.negSucc 2124397804306, Int.negSucc 2515545056798, Int.ofNat 76960285172, Int.ofNat 1644303750319,
    Int.ofNat 862401552435, Int.negSucc 318922148278, Int.negSucc 541681572144, Int.negSucc 182711402169, Int.ofNat 91652841761, Int.ofNat 112286899838, Int.ofNat 34776246220, Int.negSucc 10194146167,
    Int.negSucc 14576072849, Int.negSucc 5831308942, Int.negSucc 68251884, Int.ofNat 1058229720, Int.ofNat 638421030, Int.ofNat 160315104, Int.negSucc 12799632, Int.negSucc 35837686,
    Int.negSucc 20725828, Int.negSucc 8087782, Int.negSucc 2531363, Int.negSucc 646714, Int.negSucc 144302, Int.negSucc 27189, Int.negSucc 4602, Int.negSucc 661,
    Int.negSucc 87, Int.negSucc 10, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def c2_LHB_3_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 6073927872714920772, Int.ofNat 12637737416472578962, Int.negSucc 13711041275752075497, Int.ofNat 14316122882667661446, Int.negSucc 13272093934016903332, Int.ofNat 10120875612584055594, Int.negSucc 5660485785783444270, Int.ofNat 1514556078779411824,
    Int.ofNat 997279943439798743, Int.negSucc 1665088343513061320, Int.ofNat 1219675364615379480, Int.negSucc 553049175753753138, Int.ofNat 136834511242092256, Int.ofNat 4134856054108808, Int.negSucc 15495867658914303, Int.ofNat 3349895346436424,
    Int.ofNat 1545176773106975, Int.negSucc 1257623175446136, Int.ofNat 230767857123727, Int.ofNat 249789397133926, Int.negSucc 201699608084814, Int.negSucc 2397325297444, Int.ofNat 81182466884424, Int.negSucc 29354621108120,
    Int.negSucc 19180660819721, Int.ofNat 18733543731852, Int.negSucc 994830324532, Int.negSucc 8439293354612, Int.ofNat 389903725378, Int.ofNat 2197403849881, Int.negSucc 1548552244144, Int.negSucc 1953000691057,
    Int.ofNat 3556555628739, Int.ofNat 2430503176811, Int.negSucc 1284004947415, Int.ofNat 1606450319357, Int.ofNat 630490752450, Int.negSucc 3897380365561, Int.negSucc 1873238515088, Int.ofNat 1274152626714,
    Int.ofNat 213254787418, Int.ofNat 512432500445, Int.ofNat 2565777137975, Int.ofNat 987685993502, Int.negSucc 2484932443466, Int.negSucc 2342922161196, Int.ofNat 467245686462, Int.ofNat 1668695560562,
    Int.ofNat 690929681328, Int.negSucc 404442822899, Int.negSucc 533214141818, Int.negSucc 135294526796, Int.ofNat 113255283377, Int.ofNat 105249821915, Int.ofNat 27290785233, Int.negSucc 13522325891,
    Int.negSucc 14204843485, Int.negSucc 4738989131, Int.ofNat 251239934, Int.ofNat 1135192275, Int.ofNat 561929933, Int.ofNat 126182956, Int.negSucc 23885840, Int.negSucc 36224581,
    Int.negSucc 18818774, Int.negSucc 7176023, Int.negSucc 2100206, Int.negSucc 533607, Int.negSucc 111287, Int.negSucc 20968, Int.negSucc 3286, Int.negSucc 474,
    Int.negSucc 57, Int.negSucc 6, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 7213649456351241075, Int.negSucc 14130187326685976789, Int.ofNat 13090171843151699794, Int.negSucc 11001814559833333824, Int.ofNat 7775449823227411890, Int.negSucc 3899358767779517423, Int.ofNat 393469550978904509, Int.ofNat 1765033958066836986,
    Int.negSucc 2290634186950952225, Int.ofNat 1703013036864123048, Int.negSucc 831570475793809227, Int.ofNat 230859112088858028, Int.ofNat 3625154214936556, Int.negSucc 31542538995150443, Int.ofNat 9541618491061156, Int.ofNat 2125567333789383,
    Int.negSucc 2658462485059070, Int.ofNat 872704617284785, Int.ofNat 172224786623366, Int.negSucc 389807844255829, Int.ofNat 157559287975996, Int.ofNat 79574883636380, Int.negSucc 93719401747063, Int.ofNat 5208281944929,
    Int.ofNat 36551735077647, Int.negSucc 17412126341760, Int.negSucc 10012167747949, Int.ofNat 11284687789781, Int.negSucc 3307246401326, Int.negSucc 5689527969605, Int.ofNat 3172238404116, Int.ofNat 773922788193,
    Int.ofNat 445878764223, Int.ofNat 2203978091311, Int.ofNat 681617209695, Int.ofNat 654681691828, Int.negSucc 800243037993, Int.negSucc 3255306367883, Int.negSucc 1109147086442, Int.ofNat 1071330211883,
    Int.ofNat 68170466635, Int.ofNat 966612253117, Int.ofNat 2611927782134, Int.ofNat 319427788949, Int.negSucc 2727163936376, Int.negSucc 1966246804411, Int.ofNat 765137925702, Int.ofNat 1672752281164,
    Int.ofNat 521329273965, Int.negSucc 519115980856, Int.negSucc 497588768368, Int.negSucc 80124172692, Int.ofNat 127328528385, Int.ofNat 99279706788, Int.ofNat 17275255363, Int.negSucc 16270484806,
    Int.negSucc 13194637980, Int.negSucc 3844569220, Int.ofNat 741993240, Int.ofNat 1099952773, Int.ofNat 498089688, Int.ofNat 87532635, Int.negSucc 35227848, Int.negSucc 34366278,
    Int.negSucc 17343228, Int.negSucc 5964335, Int.negSucc 1753550, Int.negSucc 407208, Int.negSucc 85829, Int.negSucc 14687, Int.negSucc 2335, Int.negSucc 300,
    Int.negSucc 37, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 3379508955878924136, Int.ofNat 6313119474837324661, Int.negSucc 5006028359427340639, Int.ofNat 2986057381933094324, Int.negSucc 629879651486119231, Int.negSucc 1452759603944289150, Int.ofNat 2652686397243737865, Int.negSucc 2727800053783426046,
    Int.ofNat 1973862151825407307, Int.negSucc 998711039903444066, Int.ofNat 294291125346843447, Int.ofNat 8450557876421143, Int.negSucc 51802511115216152, Int.ofNat 18534787538661111, Int.ofNat 2742948326595125, Int.negSucc 4872107310808792,
    Int.ofNat 1886773338533459, Int.negSucc 54755931937907, Int.negSucc 521917413670678, Int.ofNat 411594535848462, Int.negSucc 33684663400773, Int.negSucc 156926430618406, Int.ofNat 86920932353462, Int.ofNat 26363234094969,
    Int.negSucc 43693196437711, Int.ofNat 6176768039652, Int.ofNat 14063466298382, Int.negSucc 10153383601624, Int.negSucc 5943100616306, Int.ofNat 6454926643025, Int.ofNat 40461657991, Int.negSucc 3754402117170,
    Int.ofNat 4526228231736, Int.ofNat 2822788012916, Int.negSucc 2185314971934, Int.ofNat 1221308360695, Int.negSucc 56141176931, Int.negSucc 4050216833443, Int.negSucc 963736294465, Int.ofNat 1596275115108,
    Int.ofNat 239919522906, Int.ofNat 1044663738406, Int.ofNat 2386933997191, Int.negSucc 108405344503, Int.negSucc 2931507289043, Int.negSucc 1656925624021, Int.ofNat 1180618370020, Int.ofNat 1621687486030,
    Int.ofNat 273030057621, Int.negSucc 587069136961, Int.negSucc 451827822508, Int.negSucc 26617855412, Int.ofNat 144461312827, Int.ofNat 86138444828, Int.ofNat 7997202931, Int.negSucc 18267229697,
    Int.negSucc 12269447762, Int.negSucc 2505397342, Int.ofNat 1002451530, Int.ofNat 1088991162, Int.ofNat 415806832, Int.ofNat 44311560, Int.negSucc 39455075, Int.negSucc 34294153,
    Int.negSucc 14586385, Int.negSucc 5100597, Int.negSucc 1331532, Int.negSucc 316402, Int.negSucc 59265, Int.negSucc 10413, Int.negSucc 1448, Int.negSucc 192,
    Int.negSucc 20, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 275141267521309411, Int.ofNat 780299134178602629, Int.negSucc 1400191516735730057, Int.ofNat 2201537483554277384, Int.negSucc 2868599586358543963, Int.ofNat 3084753320356901122, Int.negSucc 2704753155624889388, Int.ofNat 1873119147338176285,
    Int.negSucc 951739922454299505, Int.ofNat 280772221920388185, Int.ofNat 23968381212366521, Int.negSucc 69319254360651646, Int.ofNat 26571619706625954, Int.ofNat 3852280910214242, Int.negSucc 7849411259637580, Int.ofNat 3212998479191925,
    Int.negSucc 314561335764121, Int.negSucc 556639102740268, Int.ofNat 648785360380280, Int.negSucc 275126863823524, Int.negSucc 135389097107937, Int.ofNat 201553133505538, Int.negSucc 34855435474487, Int.negSucc 67665500306215,
    Int.ofNat 44272004324721, Int.ofNat 5657132050129, Int.negSucc 23149585717083, Int.ofNat 6834597840920, Int.ofNat 4700675319502, Int.negSucc 5889979608929, Int.negSucc 436609174677, Int.ofNat 3463471155986,
    Int.ofNat 2094629094224, Int.negSucc 368339098629, Int.ofNat 700261135089, Int.ofNat 1370281643734, Int.negSucc 2593241153423, Int.negSucc 3439085540014, Int.ofNat 526732379046, Int.ofNat 1330201426456,
    Int.negSucc 131130989198, Int.ofNat 1506752179574, Int.ofNat 2365503408028, Int.negSucc 938331754363, Int.negSucc 3083296359470, Int.negSucc 1026203405000, Int.ofNat 1468650826822, Int.ofNat 1465846724839,
    Int.ofNat 67744127900, Int.negSucc 665566830471, Int.negSucc 385437116432, Int.ofNat 37836780680, Int.ofNat 147575390061, Int.ofNat 73456529289, Int.negSucc 1817531826, Int.negSucc 20010895625,
    Int.negSucc 10258828693, Int.negSucc 1560898870, Int.ofNat 1354479049, Int.ofNat 1003707784, Int.ofNat 317698844, Int.ofNat 17364338, Int.negSucc 49333681, Int.negSucc 29683490,
    Int.negSucc 13007732, Int.negSucc 3877902, Int.negSucc 1051268, Int.negSucc 216403, Int.negSucc 42173, Int.negSucc 6344, Int.negSucc 922, Int.negSucc 102,
    Int.negSucc 11, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1499851176983393344, Int.negSucc 3019368795370020867, Int.ofNat 3039985678645101224, Int.negSucc 2962480816122108286, Int.ofNat 2676479050283595020, Int.negSucc 2135021370606193941, Int.ofNat 1415080083051376744, Int.negSucc 703493730300179120,
    Int.ofNat 191672639817052164, Int.ofNat 44903153450614972, Int.negSucc 74912065194701411, Int.ofNat 28301300123437800, Int.ofNat 5985730910640315, Int.negSucc 10871050568154414, Int.ofNat 4538732161758366, Int.negSucc 445363509949565,
    Int.negSucc 574595846595762, Int.ofNat 779407998904532, Int.negSucc 577627927589911, Int.ofNat 32913621867236, Int.ofNat 289437285170506, Int.negSucc 169768761373777, Int.negSucc 43807425888234, Int.ofNat 89411021496980,
    Int.negSucc 22322074277357, Int.negSucc 28462454987309, Int.ofNat 22091585218208, Int.ofNat 5744503045, Int.negSucc 14066027237004, Int.ofNat 6386572990573, Int.ofNat 4327890914692, Int.negSucc 4161796988494,
    Int.ofNat 3290383780341, Int.ofNat 3057641434897, Int.negSucc 2014249131493, Int.negSucc 75990542841, Int.negSucc 1184146754618, Int.negSucc 3075320733425, Int.ofNat 243801901483, Int.ofNat 1412751129699,
    Int.ofNat 368073644919, Int.ofNat 1706541934762, Int.ofNat 1687676729547, Int.negSucc 1484403214821, Int.negSucc 2916082646024, Int.negSucc 560691308608, Int.ofNat 1768673285173, Int.ofNat 1297121229617,
    Int.negSucc 220380051951, Int.negSucc 684738610880, Int.negSucc 294281377089, Int.ofNat 86063393094, Int.ofNat 151949906641, Int.ofNat 54963659088, Int.negSucc 11081494502, Int.negSucc 19684917399,
    Int.negSucc 8718534687, Int.negSucc 248597753, Int.ofNat 1478323934, Int.ofNat 884877427, Int.ofNat 242227046, Int.negSucc 24893051, Int.negSucc 45865781, Int.negSucc 28505042,
    Int.negSucc 9977990, Int.negSucc 3144395, Int.negSucc 715696, Int.negSucc 155572, Int.negSucc 25353, Int.negSucc 4040, Int.negSucc 477, Int.negSucc 56,
    Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1095512823137264920, Int.ofNat 2137380808272924776, Int.negSucc 1970241942818366374, Int.ofNat 1680186726633573421, Int.negSucc 1277675498194977248, Int.ofNat 815070633682347548, Int.negSucc 384893909134037549, Int.ofNat 81075048092026399,
    Int.ofNat 56160868876860912, Int.negSucc 63788430154352655, Int.ofNat 21497686147541224, Int.ofNat 8803070147971402, Int.negSucc 12677056176067170, Int.ofNat 5333404140252792, Int.negSucc 420830277197975, Int.negSucc 622062979658574,
    Int.ofNat 785911211601434, Int.negSucc 826447156610939, Int.ofNat 321756734726324, Int.ofNat 284085797052609, Int.negSucc 351914596121346, Int.ofNat 55974291526189, Int.ofNat 126652506367315, Int.negSucc 84166158624161,
    Int.negSucc 10396154116146, Int.ofNat 36422821998064, Int.negSucc 16490733433736, Int.negSucc 10418839580486, Int.ofNat 11241637505893, Int.ofNat 652446148014, Int.negSucc 6177181834003, Int.ofNat 4252310864163,
    Int.ofNat 5065929700554, Int.negSucc 3115432140163, Int.negSucc 157599066733, Int.ofNat 2034903633393, Int.negSucc 3884262362265, Int.negSucc 3069033860194, Int.ofNat 2109662706395, Int.ofNat 1386466411409,
    Int.negSucc 119665411286, Int.ofNat 1872219936205, Int.ofNat 1494924335578, Int.negSucc 2221330850496, Int.negSucc 2845776950799, Int.ofNat 242480034441, Int.ofNat 1947379918089, Int.ofNat 942184037170,
    Int.negSucc 419643960018, Int.negSucc 679989798799, Int.negSucc 201894318587, Int.ofNat 143413017535, Int.ofNat 139161814400, Int.ofNat 36455137034, Int.negSucc 18018570382, Int.negSucc 19569471397,
    Int.negSucc 6003096714, Int.ofNat 545323286, Int.ofNat 1574834988, Int.ofNat 759735728, Int.ofNat 129771118, Int.negSucc 34997147, Int.negSucc 51268687, Int.negSucc 22301160,
    Int.negSucc 8432623, Int.negSucc 2142190, Int.negSucc 523623, Int.negSucc 92674, Int.negSucc 16225, Int.negSucc 2052, Int.negSucc 262, Int.negSucc 23,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 442009114963965090, Int.negSucc 842362049616594620, Int.ofNat 722561419115797253, Int.negSucc 542010954951111151, Int.ofNat 333162111959502197, Int.negSucc 140627962471889418, Int.ofNat 7031810744136065, Int.ofNat 48162514170971922,
    Int.negSucc 40693523287929722, Int.ofNat 9717548487604149, Int.ofNat 10924691633482677, Int.negSucc 12418354873526935, Int.ofNat 5278474983702198, Int.negSucc 377544848464710, Int.negSucc 653704680574511, Int.ofNat 766216132320687,
    Int.negSucc 1011874136457446, Int.ofNat 665009254705369, Int.ofNat 156957542724013, Int.negSucc 520703317509043, Int.ofNat 234809419532862, Int.ofNat 120298062186291, Int.negSucc 164905762753971, Int.ofNat 32766358986716,
    Int.ofNat 48664312804509, Int.negSucc 43099099175046, Int.ofNat 2254538023099, Int.ofNat 16908050670655, Int.negSucc 12564592510472, Int.negSucc 1587934528090, Int.ofNat 7880664782563, Int.negSucc 241250148093,
    Int.negSucc 422622432340, Int.ofNat 1820480998485, Int.negSucc 49484545121, Int.negSucc 1970388532266, Int.negSucc 2794452129293, Int.negSucc 752875489507, Int.ofNat 1601550371418, Int.ofNat 591265517316,
    Int.ofNat 607414272076, Int.ofNat 2246437358302, Int.ofNat 358015143444, Int.negSucc 2792361587073, Int.negSucc 2138734251116, Int.ofNat 806992172119, Int.ofNat 1947157106051, Int.ofNat 650189853417,
    Int.negSucc 660302212970, Int.negSucc 624691552685, Int.negSucc 77694945486, Int.ofNat 170356371589, Int.ofNat 124988339972, Int.ofNat 16608998521, Int.negSucc 24611545935, Int.negSucc 16595265458,
    Int.negSucc 4127719493, Int.ofNat 1474241294, Int.ofNat 1524692153, Int.ofNat 555494229, Int.ofNat 77925846, Int.negSucc 66032850, Int.negSucc 41704775, Int.negSucc 20102124,
    Int.negSucc 5784464, Int.negSucc 1609166, Int.negSucc 310459, Int.negSucc 59937, Int.negSucc 8131, Int.negSucc 1127, Int.negSucc 105, Int.negSucc 10,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 102127205960599982, Int.ofNat 187926341811466167, Int.negSucc 143348963134044513, Int.ofNat 82986108174657512, Int.negSucc 24520616927480547, Int.negSucc 15037864351800094, Int.ofNat 27139383599714184, Int.negSucc 16755864143439680,
    Int.negSucc 852496044040357, Int.ofNat 11209956038585916, Int.negSucc 10433125359550621, Int.ofNat 4541801724026326, Int.negSucc 388453725519883, Int.negSucc 691484977723088, Int.ofNat 892378656052371, Int.negSucc 1226418886772235,
    Int.ofNat 975019920984482, Int.negSucc 8364796810565, Int.negSucc 660567243323912, Int.ofNat 473688114426821, Int.ofNat 46597400971946, Int.negSucc 246136460816670, Int.ofNat 111629890969515, Int.ofNat 40259686824174,
    Int.negSucc 68503962238002, Int.ofNat 20288203244511, Int.ofNat 16346594866869, Int.negSucc 23228497849134, Int.ofNat 4576476020818, Int.ofNat 11994299436222, Int.negSucc 7616667625416, Int.ofNat 666216610573,
    Int.ofNat 6982468761572, Int.negSucc 3608128579483, Int.negSucc 1977040526004, Int.ofNat 1475173813990, Int.negSucc 3467972384302, Int.negSucc 1665340230204, Int.ofNat 2689496298608, Int.ofNat 1139644872451,
    Int.ofNat 407409459364, Int.ofNat 1713643781760, Int.negSucc 144571069296, Int.negSucc 2995690067894, Int.negSucc 1724124504634, Int.ofNat 1514935504474, Int.ofNat 1900296385303, Int.ofNat 152601023527,
    Int.negSucc 783665697397, Int.negSucc 508361250679, Int.ofNat 17650303013, Int.ofNat 198981271936, Int.ofNat 97090589490, Int.negSucc 3117804399, Int.negSucc 26161838595, Int.negSucc 14451067326,
    Int.negSucc 1443552310, Int.ofNat 1905315030, Int.ofNat 1335220963, Int.ofNat 427385688, Int.negSucc 20256026, Int.negSucc 58889102, Int.negSucc 41860133, Int.negSucc 13992372,
    Int.negSucc 4512055, Int.negSucc 954064, Int.negSucc 204124, Int.negSucc 29746, Int.negSucc 4482, Int.negSucc 443, Int.negSucc 46, Int.negSucc 3,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r1_e0_p2 : List (List Int) := [
  [
    Int.ofNat 10448845438122696, Int.negSucc 17358943118376882, Int.ofNat 8428685662648697, Int.ofNat 1543845598867333, Int.negSucc 7593933856354298, Int.ofNat 6853754089329423, Int.negSucc 536782041121659, Int.negSucc 6620775981694555,
    Int.ofNat 9778412761550110, Int.negSucc 7753423824201426, Int.ofNat 3409781867808770, Int.negSucc 219456477095895, Int.negSucc 943632208693564, Int.ofNat 1291573690246466, Int.negSucc 1516202884866013, Int.ofNat 1148309193596723,
    Int.negSucc 65159343941271, Int.negSucc 798636799187670, Int.ofNat 711425028608185, Int.negSucc 61531492396477, Int.negSucc 322911340953254, Int.ofNat 224514646444971, Int.ofNat 6681680855602, Int.negSucc 96256472072925,
    Int.ofNat 52364008702301, Int.ofNat 3206793239291, Int.negSucc 27358723719976, Int.ofNat 15607686773627, Int.ofNat 5640460009673, Int.negSucc 10491924144929, Int.ofNat 3862069631627, Int.ofNat 7397858569950,
    Int.negSucc 3638755810089, Int.negSucc 1883833352116, Int.ofNat 2712649102261, Int.negSucc 3111786950778, Int.negSucc 4166868639236, Int.ofNat 2050661459850, Int.ofNat 2662600851080, Int.negSucc 429532398067,
    Int.ofNat 847869813470, Int.ofNat 2110528704679, Int.negSucc 1356149639404, Int.negSucc 3360574395134, Int.negSucc 556713787566, Int.ofNat 2003588299468, Int.ofNat 1476071468440, Int.negSucc 195128504652,
    Int.negSucc 861881614480, Int.negSucc 380096621541, Int.ofNat 135822500463, Int.ofNat 191374926887, Int.ofNat 66438390434, Int.negSucc 17720651860, Int.negSucc 27819900659, Int.negSucc 9681263632,
    Int.ofNat 180695129, Int.ofNat 2183402600, Int.ofNat 1150675465, Int.ofNat 201478272, Int.negSucc 36384486, Int.negSucc 73302596, Int.negSucc 29896441, Int.negSucc 11513558,
    Int.negSucc 2689072, Int.negSucc 642076, Int.negSucc 100729, Int.negSucc 16529, Int.negSucc 1735, Int.negSucc 195, Int.negSucc 12, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1954699068925476, Int.ofNat 3626429702280911, Int.negSucc 3124161041980709, Int.ofNat 3168745980960554, Int.negSucc 4281363869761791, Int.ofNat 6122736734917285, Int.negSucc 7478524996755066, Int.ofNat 7094854099634869,
    Int.negSucc 4791123440302495, Int.ofNat 1748091060308549, Int.ofNat 554112855819261, Int.negSucc 1600972710960108, Int.ofNat 1868778385236577, Int.negSucc 1729991835889653, Int.ofNat 1045978919648610, Int.ofNat 113135912269739,
    Int.negSucc 974527660148651, Int.ofNat 884911494319135, Int.negSucc 143949675165099, Int.negSucc 389873882391137, Int.ofNat 343580176802852, Int.negSucc 40184653136467, Int.negSucc 125574050268806, Int.ofNat 93401023470277,
    Int.negSucc 13400543961111, Int.negSucc 32712835238247, Int.ofNat 30636063331970, Int.negSucc 7253894709168, Int.negSucc 11863370200058, Int.ofNat 13969439140162, Int.ofNat 1253032411981, Int.negSucc 4493089626546,
    Int.ofNat 3397677285072, Int.negSucc 432882305128, Int.negSucc 3260026457760, Int.negSucc 1321280556686, Int.negSucc 879044030972, Int.ofNat 998840196009, Int.ofNat 1552300972961, Int.ofNat 550195521456,
    Int.ofNat 1447379504895, Int.ofNat 747209554893, Int.negSucc 2214678348162, Int.negSucc 2625694436893, Int.ofNat 201571482301, Int.ofNat 2213878084041, Int.ofNat 1144189231537, Int.negSucc 647201290050,
    Int.negSucc 840376500596, Int.negSucc 177866509173, Int.ofNat 196489089862, Int.ofNat 176641817428, Int.ofNat 32871079270, Int.negSucc 31579190655, Int.negSucc 23360818706, Int.negSucc 6418412126,
    Int.ofNat 1938902332, Int.ofNat 2167951823, Int.ofNat 771587231, Int.ofNat 117728814, Int.negSucc 97264391, Int.negSucc 54769532, Int.negSucc 26588340, Int.negSucc 6939694,
    Int.negSucc 1867580, Int.negSucc 316340, Int.negSucc 56661, Int.negSucc 6321, Int.negSucc 761, Int.negSucc 51, Int.negSucc 4, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3000857915689795, Int.negSucc 5959841487477653, Int.ofNat 5855645458033298, Int.negSucc 5695106769137183, Int.ofNat 5371928317965073, Int.negSucc 4645171608865829, Int.ofNat 3311153471940393, Int.negSucc 1457044216737272,
    Int.negSucc 436891385372352, Int.ofNat 1784528923417221, Int.negSucc 2304820115186402, Int.ofNat 2138115083524779, Int.negSucc 1505605297666389, Int.ofNat 530161277399946, Int.ofNat 546434852760815, Int.negSucc 1164809960277223,
    Int.ofNat 927373898762061, Int.negSucc 127256071614678, Int.negSucc 465723493934905, Int.ofNat 447319546105771, Int.negSucc 90639206323870, Int.negSucc 148145768861754, Int.ofNat 134475413055421, Int.negSucc 31817024752116,
    Int.negSucc 35160262785848, Int.ofNat 40080549519702, Int.negSucc 16868410164368, Int.negSucc 10366992204552, Int.ofNat 21741943570179, Int.negSucc 5245705526592, Int.negSucc 7140256308355, Int.ofNat 10173010809970,
    Int.negSucc 2120890803761, Int.negSucc 5803552162402, Int.ofNat 2983562313192, Int.negSucc 2039192078395, Int.negSucc 3444716445122, Int.ofNat 3338001369462, Int.ofNat 2608256386970, Int.negSucc 586481816029,
    Int.ofNat 849078996515, Int.ofNat 662881635250, Int.negSucc 2685538035522, Int.negSucc 2440243637161, Int.ofNat 1326107175402, Int.ofNat 2359287904931, Int.ofNat 395652952739, Int.negSucc 901527880909,
    Int.negSucc 686972804980, Int.negSucc 24282335447, Int.ofNat 256048175719, Int.ofNat 135559757061, Int.negSucc 1734634474, Int.negSucc 35033766169, Int.negSucc 20000830975, Int.negSucc 1797484003,
    Int.ofNat 2736178782, Int.ofNat 1807397969, Int.ofNat 565466454, Int.negSucc 55733133, Int.negSucc 79820843, Int.negSucc 54971518, Int.negSucc 16333191, Int.negSucc 5025217,
    Int.negSucc 922725, Int.negSucc 181006, Int.negSucc 21473, Int.negSucc 2774, Int.negSucc 194, Int.negSucc 15, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1060576308557033, Int.ofNat 2015784511726035, Int.negSucc 1697610783693704, Int.ofNat 1172408047033870, Int.negSucc 444071016965311, Int.negSucc 440197588159724, Int.ofNat 1361589204503535, Int.negSucc 2099510148993991,
    Int.ofNat 2429390835834251, Int.negSucc 2230624479367745, Int.ofNat 1582026508988942, Int.negSucc 665841543984667, Int.negSucc 287200885394312, Int.ofNat 1017879916088361, Int.negSucc 1210545214072212, Int.ofNat 753570839294853,
    Int.ofNat 36809921984181, Int.negSucc 561739980401242, Int.ofNat 506552775673780, Int.negSucc 113089178993550, Int.negSucc 174632623641945, Int.ofNat 178700054315973, Int.negSucc 55748829569033, Int.negSucc 33138499505357,
    Int.ofNat 46966734686544, Int.negSucc 27501354858760, Int.negSucc 1052721158083, Int.ofNat 20706183692861, Int.negSucc 12362075600902, Int.negSucc 2962964164364, Int.ofNat 12173863356209, Int.negSucc 3084943074413,
    Int.negSucc 5576168325392, Int.ofNat 3197786485061, Int.negSucc 1845396446008, Int.negSucc 4795063359910, Int.ofNat 2267931762481, Int.ofNat 3871176066740, Int.negSucc 544499176539, Int.negSucc 192934904369,
    Int.ofNat 2118423574583, Int.negSucc 872232381962, Int.negSucc 3574000524529, Int.negSucc 874368071726, Int.ofNat 2151120056485, Int.ofNat 1800473006515, Int.negSucc 117408990075, Int.negSucc 1054055979981,
    Int.negSucc 511597354726, Int.ofNat 170548757398, Int.ofNat 250446074271, Int.ofNat 85089113467, Int.negSucc 25356147180, Int.negSucc 37790002783, Int.negSucc 12030595472, Int.ofNat 912330463,
    Int.ofNat 3059750478, Int.ofNat 1492718281, Int.ofNat 180881430, Int.negSucc 68484943, Int.negSucc 99586415, Int.negSucc 34787787, Int.negSucc 12502282, Int.negSucc 2502147,
    Int.negSucc 539962, Int.negSucc 68204, Int.negSucc 9452, Int.negSucc 693, Int.negSucc 57, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 797054369500866, Int.ofNat 1638444024597487, Int.negSucc 1754424341281359, Int.ofNat 1917099149258849, Int.negSucc 2066168279646132, Int.ofNat 2133769123602655, Int.negSucc 2026974987734852, Int.ofNat 1685787182219819,
    Int.negSucc 1096848564615184, Int.ofNat 351902802677402, Int.ofNat 397928574592922, Int.negSucc 960461173434741, Int.ofNat 1178641847742699, Int.negSucc 954803091216185, Int.ofNat 367195231025778, Int.ofNat 289626212907601,
    Int.negSucc 625701201286938, Int.ofNat 478936661808258, Int.negSucc 75070304251480, Int.negSucc 210900688709021, Int.ofNat 213217309708055, Int.negSucc 71572171032946, Int.negSucc 38039917942659, Int.ofNat 58657489345691,
    Int.negSucc 39902472452135, Int.ofNat 8891964247120, Int.ofNat 18918165161074, Int.negSucc 22394147472103, Int.ofNat 8443467413193, Int.ofNat 11677090233353, Int.negSucc 9405133935229, Int.ofNat 65786191581,
    Int.ofNat 2292111702302, Int.negSucc 4543580329080, Int.negSucc 1250564035948, Int.ofNat 662757161355, Int.ofNat 762115459940, Int.ofNat 1726528184276, Int.ofNat 810360916062, Int.ofNat 755429106840,
    Int.ofNat 369365654824, Int.negSucc 1960041587087, Int.negSucc 2583259750257, Int.ofNat 57276048975, Int.ofNat 2446759914410, Int.ofNat 1412952922090, Int.negSucc 788932479761, Int.negSucc 1054000960643,
    Int.negSucc 194808846258, Int.ofNat 265511076590, Int.ofNat 222253645190, Int.ofNat 33027123721, Int.negSucc 46539566098, Int.negSucc 29653412653, Int.negSucc 6533582695, Int.ofNat 3386974949,
    Int.ofNat 2916951171, Int.ofNat 825096590, Int.ofNat 71736166, Int.negSucc 150523460, Int.negSucc 66050643, Int.negSucc 28707807, Int.negSucc 6309572, Int.negSucc 1506823,
    Int.negSucc 202991, Int.negSucc 30196, Int.negSucc 2315, Int.negSucc 199, Int.negSucc 6, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 675831885238704, Int.negSucc 1325375646654736, Int.ofNat 1247949642335769, Int.negSucc 1100766839545204, Int.ofNat 874817587579700, Int.negSucc 554149697312988, Int.ofNat 153843186836054, Int.ofNat 293813344829758,
    Int.negSucc 707105724562705, Int.ofNat 995086312500372, Int.negSucc 1060077246936344, Int.ofNat 864451589088192, Int.negSucc 435964196811386, Int.negSucc 86430858930702, Int.ofNat 495512407971138, Int.negSucc 594094175860101,
    Int.ofNat 358630314057186, Int.ofNat 9633180538019, Int.negSucc 240259854872113, Int.ofNat 218431198214251, Int.negSucc 69583886135419, Int.negSucc 47230376243908, Int.ofNat 67754178663931, Int.negSucc 44927513085712,
    Int.ofNat 12391968376529, Int.ofNat 18522557800786, Int.negSucc 28734398490236, Int.ofNat 17046782194625, Int.ofNat 11273948069815, Int.negSucc 17581405685996, Int.ofNat 6237640807814, Int.ofNat 4639752128470,
    Int.negSucc 9480032233436, Int.ofNat 1718351116151, Int.ofNat 1372900199887, Int.negSucc 4173978966331, Int.ofNat 3014752667448, Int.ofNat 4141822162094, Int.negSucc 1208368918950, Int.negSucc 543263544310,
    Int.ofNat 866830937045, Int.negSucc 2260742508179, Int.negSucc 2668535287376, Int.ofNat 1481195577400, Int.ofNat 2771748084381, Int.ofNat 329406586784, Int.negSucc 1176031237886, Int.negSucc 787089161101,
    Int.ofNat 32751979359, Int.ofNat 339430733980, Int.ofNat 155831872781, Int.negSucc 20399771295, Int.negSucc 48399587793, Int.negSucc 22793269843, Int.ofNat 251973620, Int.ofNat 4274915842,
    Int.ofNat 2104826932, Int.ofNat 517666012, Int.negSucc 163141368, Int.negSucc 108303840, Int.negSucc 60611990, Int.negSucc 14787943, Int.negSucc 3939412, Int.negSucc 567209,
    Int.negSucc 90631, Int.negSucc 7269, Int.negSucc 653, Int.negSucc 20, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 163583058924533, Int.negSucc 348103079450690, Int.ofNat 417935795176956, Int.negSucc 520405975350144, Int.ofNat 650519776219129, Int.negSucc 775631621253261, Int.ofNat 871359370077053, Int.negSucc 888746884675222,
    Int.ofNat 800173255462721, Int.negSucc 580986638886938, Int.ofNat 259144384398339, Int.ofNat 105976538273748, Int.negSucc 406920698695486, Int.ofNat 539892267463959, Int.negSucc 447750690595773, Int.ofNat 178862009392652,
    Int.ofNat 107409679757003, Int.negSucc 252059832823408, Int.ofNat 198778255686012, Int.negSucc 56508646051643, Int.negSucc 51697067910175, Int.ofNat 70908264299419, Int.negSucc 46768992690422, Int.ofNat 15952713273747,
    Int.ofNat 13437151467467, Int.negSucc 28619466669142, Int.ofNat 22488181493198, Int.ofNat 6493563919148, Int.negSucc 19280649720738, Int.ofNat 10780973638292, Int.ofNat 5472778450652, Int.negSucc 11644107069186,
    Int.ofNat 1450701042733, Int.ofNat 2131420933961, Int.negSucc 5372120961150, Int.ofNat 2166291759440, Int.ofNat 5658607728886, Int.negSucc 1030388484981, Int.negSucc 1723736920794, Int.ofNat 2061539461354,
    Int.negSucc 613503717380, Int.negSucc 3836847061695, Int.negSucc 616066107220, Int.ofNat 2707680023275, Int.ofNat 1835643313688, Int.negSucc 412187337715, Int.negSucc 1283245671634, Int.negSucc 514976719608,
    Int.ofNat 299470286307, Int.ofNat 313607569249, Int.ofNat 70198522270, Int.negSucc 49722484597, Int.negSucc 47411263162, Int.negSucc 10113390201, Int.ofNat 3836949129, Int.ofNat 4030260776,
    Int.ofNat 1526603554, Int.negSucc 23612328, Int.negSucc 141277547, Int.negSucc 116845293, Int.negSucc 32160948, Int.negSucc 9660487, Int.negSucc 1490589, Int.negSucc 256075,
    Int.negSucc 21470, Int.negSucc 2017, Int.negSucc 63, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 338294391443383, Int.ofNat 674591473102104, Int.negSucc 659805725870948, Int.ofNat 632335108013325, Int.negSucc 576332221067397, Int.ofNat 487215576314793, Int.negSucc 351556206950881, Int.ofNat 174596145424110,
    Int.ofNat 33865581177239, Int.negSucc 239034743930127, Int.ofNat 397452803903458, Int.negSucc 459916659771100, Int.ofNat 396466083876546, Int.negSucc 220322965153622, Int.negSucc 7896118566455, Int.ofNat 185406470310504,
    Int.negSucc 239271519674692, Int.ofNat 159669314450933, Int.negSucc 32239656516537, Int.negSucc 59508900652519, Int.ofNat 76198363928372, Int.negSucc 53515238907639, Int.ofNat 21123234755942, Int.ofNat 9842354720294,
    Int.negSucc 30787602249593, Int.ofNat 31459842847307, Int.negSucc 2378099768227, Int.negSucc 17785973149200, Int.ofNat 17785446129743, Int.negSucc 526575204661, Int.negSucc 11018728244157, Int.ofNat 3225089221266,
    Int.negSucc 563336454304, Int.negSucc 3134415523340, Int.ofNat 2051969693806, Int.ofNat 2509452413356, Int.ofNat 695826424802, Int.ofNat 26945353767, Int.ofNat 731324408371, Int.negSucc 130415929634,
    Int.negSucc 2400611423438, Int.negSucc 2109943361736, Int.ofNat 730054037823, Int.ofNat 2672535419752, Int.ofNat 1228484477942, Int.negSucc 1194120555802, Int.negSucc 1218545670825, Int.negSucc 37216989847,
    Int.ofNat 404886108155, Int.ofNat 233953573884, Int.negSucc 3177031177, Int.negSucc 70780638985, Int.negSucc 30929059958, Int.negSucc 1734422276, Int.ofNat 5930843392, Int.ofNat 3339250343,
    Int.ofNat 488316013, Int.negSucc 102408075, Int.negSucc 202951020, Int.negSucc 64689307, Int.negSucc 22242210, Int.negSucc 3689856, Int.negSucc 682329, Int.negSucc 59775,
    Int.negSucc 5870, Int.negSucc 186, Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 25369374781057, Int.negSucc 39113606942263, Int.ofNat 9434375374045, Int.ofNat 42367982814950, Int.negSucc 108982246316319, Int.ofNat 189454267081514, Int.negSucc 269622381675611, Int.ofNat 338358101612416,
    Int.negSucc 373820073145691, Int.ofNat 360299645663254, Int.negSucc 285879592422355, Int.ofNat 156613148440653, Int.negSucc 811064065595, Int.negSucc 138686602354507, Int.ofNat 209648623916219, Int.negSucc 193614760057243,
    Int.ofNat 101120861790947, Int.ofNat 3051375046317, Int.negSucc 73336511573775, Int.ofNat 81564647297121, Int.negSucc 56499168011496, Int.ofNat 19178197414411, Int.ofNat 16521754650806, Int.negSucc 38014157176484,
    Int.ofNat 39233552770575, Int.negSucc 6680764111937, Int.negSucc 20965268827351, Int.ofNat 26762602450331, Int.negSucc 7782820824561, Int.negSucc 12186897993884, Int.ofNat 10032922548130, Int.negSucc 4859580375202,
    Int.negSucc 3195433042787, Int.ofNat 4544432587788, Int.negSucc 2045745813427, Int.ofNat 1171370780744, Int.ofNat 4457799122560, Int.negSucc 1082465353347, Int.negSucc 2054119298868, Int.ofNat 319164598173,
    Int.negSucc 1630430740760, Int.negSucc 2156373991464, Int.ofNat 1990453128057, Int.ofNat 2991880376317, Int.negSucc 219205761558, Int.negSucc 1649224467619, Int.negSucc 684054965584, Int.ofNat 271308509398,
    Int.ofNat 425427065752, Int.ofNat 120957741818, Int.negSucc 69663618564, Int.negSucc 60828953863, Int.negSucc 17018325933, Int.ofNat 5824934656, Int.ofNat 5913353680, Int.ofNat 1708873290,
    Int.ofNat 147915594, Int.negSucc 309080556, Int.negSucc 119616891, Int.negSucc 48113046, Int.negSucc 8616266, Int.negSucc 1717350, Int.negSucc 157115, Int.negSucc 16103,
    Int.negSucc 523, Int.negSucc 18, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 148521622337017, Int.negSucc 297780099760134, Int.ofNat 302395549920543, Int.negSucc 305104995678768, Int.ofNat 304301653792158, Int.negSucc 292056526703769, Int.ofNat 263586942081367, Int.negSucc 213317833425434,
    Int.ofNat 138941289220367, Int.negSucc 47273148695851, Int.negSucc 52679677182488, Int.ofNat 135356309000803, Int.negSucc 185596258111222, Int.ofNat 178680808187873, Int.negSucc 125806601818277, Int.ofNat 37653047926198,
    Int.ofNat 38919545083770, Int.negSucc 84073266632831, Int.ofNat 81036837076257, Int.negSucc 49867981430495, Int.ofNat 9610429595674, Int.ofNat 27446743442326, Int.negSucc 43801230992461, Int.ofNat 38842118164979,
    Int.negSucc 4129021660704, Int.negSucc 25677319124222, Int.ofNat 31562897172844, Int.negSucc 9419485390562, Int.negSucc 14927766920917, Int.ofNat 15948253258256, Int.negSucc 6721553747053, Int.negSucc 6807510711304,
    Int.ofNat 7057523246636, Int.negSucc 2932914571336, Int.negSucc 102683411821, Int.ofNat 7297329720099, Int.negSucc 1185616598406, Int.negSucc 4299815748060, Int.ofNat 1892727853633, Int.ofNat 116821129775,
    Int.negSucc 4019636106238, Int.ofNat 97308857500, Int.ofNat 3693079859385, Int.ofNat 1358660588622, Int.negSucc 1286985823190, Int.negSucc 1411658834199, Int.negSucc 220666749125, Int.ofNat 526552034782,
    Int.ofNat 324908145639, Int.negSucc 9205908343, Int.negSucc 88291291848, Int.negSucc 45839117118, Int.negSucc 64997560, Int.ofNat 8444420111, Int.ofNat 4015906683, Int.ofNat 862973202,
    Int.negSucc 385948372, Int.negSucc 201083478, Int.negSucc 97818562, Int.negSucc 19004444, Int.negSucc 4088887, Int.negSucc 390434, Int.negSucc 41723, Int.negSucc 1384,
    Int.negSucc 49, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 63755353118341, Int.ofNat 122417296003517, Int.negSucc 110952265151744, Int.ofNat 88466887101579, Int.negSucc 59054938305633, Int.ofNat 18065246551221, Int.ofNat 27233505866715, Int.negSucc 79061330709156,
    Int.ofNat 123831383328483, Int.negSucc 160296846219637, Int.ofNat 170610535062913, Int.negSucc 156773906871397, Int.ofNat 109129837136764, Int.negSucc 45759307449977, Int.negSucc 24588706686704, Int.ofNat 73254748365194,
    Int.negSucc 92167894914568, Int.ofNat 75178074036909, Int.negSucc 36882856442723, Int.negSucc 5435624165048, Int.ofNat 38853491290754, Int.negSucc 47937211319294, Int.ofNat 35121474362773, Int.ofNat 544722830151,
    Int.negSucc 27293249861425, Int.ofNat 32193077576389, Int.negSucc 9063915460448, Int.negSucc 15143180211032, Int.ofNat 16491917035112, Int.negSucc 7174704384651, Int.negSucc 8368303881602, Int.ofNat 6915078371717,
    Int.negSucc 909049062855, Int.negSucc 497146147386, Int.ofNat 5650258175004, Int.negSucc 147213078097, Int.negSucc 3476424889127, Int.ofNat 1359507425783, Int.ofNat 654741669256, Int.negSucc 3619780823293,
    Int.negSucc 1447523723980, Int.ofNat 2558591937811, Int.ofNat 2627546246213, Int.ofNat 112642132839, Int.negSucc 1766774469605, Int.negSucc 1053180317377, Int.ofNat 373843092389, Int.ofNat 552284888696,
    Int.ofNat 143159732942, Int.negSucc 87520961952, Int.negSucc 87220506471, Int.negSucc 17050370201, Int.ofNat 8740907898, Int.ofNat 7599528899, Int.ofNat 2424826851, Int.negSucc 306727885,
    Int.negSucc 300648807, Int.negSucc 186929226, Int.negSucc 39640598, Int.negSucc 9221875, Int.negSucc 918501, Int.negSucc 102236, Int.negSucc 3463, Int.negSucc 127,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 57649865546859, Int.ofNat 116222232503577, Int.negSucc 123447080753439, Int.ofNat 131120872622525, Int.negSucc 142545914083450, Int.ofNat 149859476145407, Int.negSucc 155383770019318, Int.ofNat 149336887868104,
    Int.negSucc 134745977912931, Int.ofNat 102671554649378, Int.negSucc 61347169955537, Int.ofNat 7836383740522, Int.ofNat 40894687758751, Int.negSucc 81588712270731, Int.ofNat 96195961693893, Int.negSucc 87297164263118,
    Int.ofNat 52864442021761, Int.negSucc 8934609943452, Int.negSucc 30730318421281, Int.ofNat 54534795782721, Int.negSucc 50341702517423, Int.ofNat 28721946882188, Int.ofNat 9530922721877, Int.negSucc 31589132715187,
    Int.ofNat 33482742771612, Int.negSucc 10599237579288, Int.negSucc 14488108142233, Int.ofNat 16717095016352, Int.negSucc 9774841391877, Int.negSucc 5418314439892, Int.ofNat 6155865987763, Int.negSucc 1417726620973,
    Int.ofNat 1423021933685, Int.ofNat 2267947061388, Int.negSucc 299450463039, Int.ofNat 832746744382, Int.ofNat 147217479085, Int.negSucc 1730389502182, Int.negSucc 1564593579148, Int.negSucc 1038025773229,
    Int.negSucc 43848872637, Int.ofNat 2580686156767, Int.ofNat 2204362855816, Int.negSucc 1300897347177, Int.negSucc 1965891485678, Int.negSucc 154628941076, Int.ofNat 675013919412, Int.ofNat 391646863342,
    Int.negSucc 20594284103, Int.negSucc 130054816079, Int.negSucc 50264224607, Int.ofNat 2703657079, Int.ofNat 12028694940, Int.ofNat 5300156312, Int.ofNat 181773160, Int.negSucc 380195878,
    Int.negSucc 335648193, Int.negSucc 78281525, Int.negSucc 19725971, Int.negSucc 2048007, Int.negSucc 237209, Int.negSucc 8204, Int.negSucc 308, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 52448268380748, Int.negSucc 105749799608940, Int.ofNat 99091215913278, Int.negSucc 93537035228888, Int.ofNat 78952600790409, Int.negSucc 64300528677072, Int.ofNat 39071400755085, Int.negSucc 14172464070835,
    Int.negSucc 19671001774011, Int.ofNat 48052385564884, Int.negSucc 77453102338233, Int.ofNat 91269160920371, Int.negSucc 94739250631511, Int.ofNat 76469603362262, Int.negSucc 45483074513699, Int.ofNat 4687476786756,
    Int.ofNat 34026874568911, Int.negSucc 56344543276533, Int.ofNat 61651016015033, Int.negSucc 39086299344318, Int.ofNat 9540651000297, Int.ofNat 26174874931363, Int.negSucc 39877128214763, Int.ofNat 32292619614126,
    Int.negSucc 7449767107863, Int.negSucc 18383022591075, Int.ofNat 20889046315874, Int.negSucc 12729120566133, Int.negSucc 3681707390903, Int.ofNat 8142011027707, Int.negSucc 5770356021788, Int.ofNat 3265995473468,
    Int.ofNat 2159616316613, Int.negSucc 2190327360774, Int.ofNat 4922399280811, Int.ofNat 155644919797, Int.negSucc 5756475697363, Int.ofNat 285985350959, Int.ofNat 1346378317402, Int.negSucc 2720723229228,
    Int.ofNat 971270369106, Int.ofNat 4095377508096, Int.ofNat 72618410859, Int.negSucc 2498152011764, Int.negSucc 1020824395403, Int.ofNat 522251798221, Int.ofNat 683213568972, Int.ofNat 150081258335,
    Int.negSucc 148896030855, Int.negSucc 101167244408, Int.negSucc 15667532866, Int.ofNat 15646798866, Int.ofNat 9896243399, Int.ofNat 1505758055, Int.negSucc 346711496, Int.negSucc 565825884,
    Int.negSucc 146510266, Int.negSucc 40064029, Int.negSucc 4332806, Int.negSucc 521740, Int.negSucc 18420, Int.negSucc 708, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15702944316987, Int.negSucc 35796067635101, Int.ofNat 37276843238619, Int.negSucc 47071706761490, Int.ofNat 53212142219905, Int.negSucc 65842559697697, Int.ofNat 72799431487480, Int.negSucc 82258704281327,
    Int.ofNat 82659154158188, Int.negSucc 79823444854052, Int.ofNat 65473671613496, Int.negSucc 44116684045205, Int.ofNat 15243803403880, Int.ofNat 16664086896279, Int.negSucc 42202629228520, Int.ofNat 59881374776671,
    Int.negSucc 56611713056974, Int.ofNat 41860732688720, Int.negSucc 9781211828220, Int.negSucc 18188032823641, Int.ofNat 40043136902079, Int.negSucc 39505727035846, Int.ofNat 21317094675249, Int.ofNat 4625613691847,
    Int.negSucc 24854754582679, Int.ofNat 22960201209312, Int.negSucc 10818461987403, Int.negSucc 7549072850299, Int.ofNat 11461003404102, Int.negSucc 8540975315182, Int.ofNat 2311612535247, Int.ofNat 5680235387198,
    Int.negSucc 3595826147395, Int.ofNat 5031928991348, Int.ofNat 1331878663341, Int.negSucc 7986511478421, Int.ofNat 681110789905, Int.ofNat 3707340110860, Int.negSucc 4077101066048, Int.negSucc 1202179986044,
    Int.ofNat 4831192823332, Int.ofNat 1833963956011, Int.negSucc 2196269479746, Int.negSucc 1949090510957, Int.negSucc 43780445148, Int.ofNat 893953198864, Int.ofNat 439778774530, Int.negSucc 104383371966,
    Int.negSucc 162922900400, Int.negSucc 53302248141, Int.ofNat 14969352930, Int.ofNat 16299927618, Int.ofNat 4285259373, Int.negSucc 22406018, Int.negSucc 894190182, Int.negSucc 260136417,
    Int.negSucc 77342683, Int.negSucc 8705948, Int.negSucc 1088974, Int.negSucc 39244, Int.negSucc 1543, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 33589557509797, Int.ofNat 65653475767105, Int.negSucc 65894975843893, Int.ofNat 62760997862179, Int.negSucc 60240433309745, Int.ofNat 53566762580724, Int.negSucc 45616232941799, Int.ofNat 33101244055111,
    Int.negSucc 17935043472294, Int.negSucc 83858439987, Int.ofNat 19531631979090, Int.negSucc 36197957676356, Int.ofNat 49564556571324, Int.negSucc 52050597634830, Int.ofNat 47087032042506, Int.negSucc 28191321561240,
    Int.ofNat 6722791875938, Int.ofNat 19375811497641, Int.negSucc 33492000533643, Int.ofNat 38254982236313, Int.negSucc 24718144465343, Int.ofNat 4113915248849, Int.ofNat 16023942025747, Int.negSucc 26079375829932,
    Int.ofNat 16795867162407, Int.negSucc 4492991767709, Int.negSucc 12112248574144, Int.ofNat 11721255139858, Int.negSucc 5854570790911, Int.negSucc 144819100435, Int.ofNat 7906694134293, Int.negSucc 2642092578008,
    Int.ofNat 1966904760193, Int.ofNat 1785881144279, Int.negSucc 6332811096089, Int.ofNat 179112839350, Int.ofNat 3552262639589, Int.negSucc 3826590134513, Int.negSucc 2153396684440, Int.ofNat 4036274626599,
    Int.ofNat 2974204627372, Int.negSucc 891741070782, Int.negSucc 2467628564179, Int.negSucc 1034802678941, Int.ofNat 848933067800, Int.ofNat 818465250025, Int.ofNat 48911720336, Int.negSucc 216612111531,
    Int.negSucc 115968994962, Int.ofNat 4405433482, Int.ofNat 23939778419, Int.ofNat 9299531316, Int.ofNat 880484523, Int.negSucc 1321552609, Int.negSucc 438612568, Int.negSucc 142051561,
    Int.negSucc 16628560, Int.negSucc 2158859, Int.negSucc 79409, Int.negSucc 3192, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1465546921004, Int.negSucc 3004299634385, Int.negSucc 429320299992, Int.ofNat 3789990158970, Int.negSucc 10246117664667, Int.ofNat 16649011224190, Int.negSucc 24860121921579, Int.ofNat 32494603069075,
    Int.negSucc 39145668316571, Int.ofNat 43898735566548, Int.negSucc 43485840071798, Int.ofNat 40130830232434, Int.negSucc 28190858161550, Int.ofNat 15545566808711, Int.ofNat 4493094139004, Int.negSucc 17556213032686,
    Int.ofNat 31317566283669, Int.negSucc 30059888573213, Int.ofNat 24466741306716, Int.negSucc 7788719532395, Int.negSucc 8461493359936, Int.ofNat 17730256402504, Int.negSucc 20961906613752, Int.ofNat 7828822180013,
    Int.ofNat 172375997797, Int.negSucc 11055245420670, Int.ofNat 8659062920517, Int.negSucc 1710076621387, Int.negSucc 495474998240, Int.ofNat 5622277859629, Int.negSucc 672823558771, Int.ofNat 312782996380,
    Int.ofNat 319216856123, Int.negSucc 2559899418072, Int.ofNat 401025787113, Int.ofNat 224757326307, Int.negSucc 2981764982877, Int.negSucc 561310647224, Int.ofNat 2219575116877, Int.ofNat 2512305993226,
    Int.ofNat 1134347159035, Int.negSucc 2092716816922, Int.negSucc 2283651907756, Int.ofNat 380190471570, Int.ofNat 1201383220579, Int.ofNat 347495222163, Int.negSucc 231154641866, Int.negSucc 205497429170,
    Int.negSucc 23312116240, Int.ofNat 31291503928, Int.ofNat 17373600727, Int.ofNat 2764984769, Int.negSucc 1819730665, Int.negSucc 702955680, Int.negSucc 248435752, Int.negSucc 30215572,
    Int.negSucc 4068551, Int.negSucc 152741, Int.negSucc 6279, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 18982624672249, Int.negSucc 37431508682336, Int.ofNat 38578894766997, Int.negSucc 38152626451379, Int.ofNat 39431789306041, Int.negSucc 37634073451315, Int.ofNat 37636470766179, Int.negSucc 32278204727309,
    Int.ofNat 29190312447627, Int.negSucc 18511806424711, Int.ofNat 11702958809747, Int.ofNat 3226731164436, Int.negSucc 10872030892814, Int.ofNat 23993942628279, Int.negSucc 25847116238635, Int.ofNat 28434275834703,
    Int.negSucc 19998409876535, Int.ofNat 9799057516025, Int.ofNat 2269677482956, Int.negSucc 14210735441891, Int.ofNat 15112300160689, Int.negSucc 15907435612381, Int.ofNat 4100609841822, Int.ofNat 1094931878978,
    Int.negSucc 7326472810460, Int.ofNat 6851999868953, Int.negSucc 2002905716816, Int.ofNat 1753645663298, Int.ofNat 2191878698004, Int.negSucc 742502313387, Int.ofNat 2813638012525, Int.negSucc 1807175625007,
    Int.negSucc 807969471955, Int.ofNat 2163349734292, Int.negSucc 4151583661708, Int.negSucc 2934503574093, Int.ofNat 3289595040287, Int.ofNat 468513672093, Int.ofNat 138843200178, Int.ofNat 3244176939420,
    Int.negSucc 585779337052, Int.negSucc 3481868412295, Int.negSucc 594906931522, Int.ofNat 1466181720718, Int.ofNat 801463082958, Int.negSucc 169339677156, Int.negSucc 317394174741, Int.negSucc 75723159085,
    Int.ofNat 35810943056, Int.ofNat 29185097147, Int.ofNat 6117135104, Int.negSucc 2320547942, Int.negSucc 1071939441, Int.negSucc 414066691, Int.negSucc 52270445, Int.negSucc 7294465,
    Int.negSucc 279496, Int.negSucc 11747, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8354460287538, Int.ofNat 19518559497438, Int.negSucc 14887287199745, Int.ofNat 15917480755274, Int.negSucc 9197620040770, Int.ofNat 8316719351666, Int.ofNat 572411576897, Int.negSucc 3167321914501,
    Int.ofNat 13280865627248, Int.negSucc 16260852305047, Int.ofNat 24776291139388, Int.negSucc 25305240688093, Int.ofNat 27892402268852, Int.negSucc 23088146330968, Int.ofNat 16961356746578, Int.negSucc 7665712142680,
    Int.negSucc 3840761384616, Int.ofNat 10653461499853, Int.negSucc 18194275398034, Int.ofNat 14990656480840, Int.negSucc 12813029364926, Int.ofNat 2589789257206, Int.ofNat 2963021049268, Int.negSucc 8174409406238,
    Int.ofNat 8605599956029, Int.negSucc 5189104186458, Int.ofNat 2861619109028, Int.ofNat 3212782785777, Int.negSucc 3627719087159, Int.ofNat 6744016264418, Int.negSucc 2060402943034, Int.negSucc 3417354425686,
    Int.ofNat 4495555601499, Int.negSucc 6206610442391, Int.negSucc 4271068025071, Int.ofNat 7454807284497, Int.negSucc 254721552514, Int.negSucc 3449241689802, Int.ofNat 4764319101610, Int.ofNat 1856470796716,
    Int.negSucc 4308423399318, Int.negSucc 2010911002757, Int.ofNat 1497742484451, Int.ofNat 1382258730699, Int.negSucc 80058490, Int.negSucc 440220414598, Int.negSucc 158336452087, Int.ofNat 34274142982,
    Int.ofNat 45025455088, Int.ofNat 11423592234, Int.negSucc 2713393213, Int.negSucc 1556885027, Int.negSucc 658159242, Int.negSucc 86141140, Int.negSucc 12450344, Int.negSucc 486897,
    Int.negSucc 20925, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9124590994802, Int.ofNat 21004175044478, Int.negSucc 19358802370201, Int.ofNat 23016020990827, Int.negSucc 22204394498021, Int.ofNat 26003458474208, Int.negSucc 25200308166548, Int.ofNat 27706081661526,
    Int.negSucc 25538932233448, Int.ofNat 24840726406709, Int.negSucc 19920626377439, Int.ofNat 14673992777911, Int.negSucc 7024894363101, Int.negSucc 1671051422639, Int.ofNat 8971270568142, Int.negSucc 16520366337671,
    Int.ofNat 17982426289698, Int.negSucc 19014808340096, Int.ofNat 11772974613159, Int.negSucc 6406760500635, Int.negSucc 4247523378755, Int.ofNat 8519856018524, Int.negSucc 12502016108697, Int.ofNat 10037646969972,
    Int.negSucc 4094301553618, Int.negSucc 224732121057, Int.ofNat 8702814120853, Int.negSucc 6524738996124, Int.ofNat 6848456751087, Int.ofNat 637941614596, Int.negSucc 8415165140670, Int.ofNat 5491760458196,
    Int.negSucc 4101446293259, Int.negSucc 6363189034895, Int.ofNat 9533885155014, Int.ofNat 327798462824, Int.negSucc 6805340903809, Int.ofNat 5328717017288, Int.ofNat 4605672526730, Int.negSucc 4585540266266,
    Int.negSucc 3642968455831, Int.ofNat 1244293691089, Int.ofNat 2022682606293, Int.ofNat 286474019471, Int.negSucc 557652144204, Int.negSucc 271963870861, Int.ofNat 23590396738, Int.ofNat 64583215477,
    Int.ofNat 19040813766, Int.negSucc 2857784806, Int.negSucc 2156095449, Int.negSucc 998351791, Int.negSucc 135314500, Int.negSucc 20242713, Int.negSucc 808014, Int.negSucc 35510,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10742335917886, Int.negSucc 19461569539755, Int.ofNat 20640454123938, Int.negSucc 17759958482435, Int.ofNat 17772550514016, Int.negSucc 13764005900463, Int.ofNat 12092939016090, Int.negSucc 6748938693377,
    Int.ofNat 3100059506310, Int.ofNat 3108206124507, Int.negSucc 8125734199965, Int.ofNat 13344422847949, Int.negSucc 17715528226799, Int.ofNat 18736256633854, Int.negSucc 19729039203122, Int.ofNat 13937108033440,
    Int.negSucc 10639842146085, Int.negSucc 335217179800, Int.ofNat 4528644903581, Int.negSucc 13261610916081, Int.ofNat 12826985525234, Int.negSucc 11555294387685, Int.ofNat 6323298184808, Int.ofNat 3527768304686,
    Int.negSucc 5612133848859, Int.ofNat 12451294263654, Int.negSucc 5984095248478, Int.ofNat 1396303362983, Int.ofNat 4704749027321, Int.negSucc 11328587994583, Int.ofNat 3992393458249, Int.ofNat 921478300286,
    Int.negSucc 7966574601971, Int.ofNat 8280675134048, Int.ofNat 1789049325284, Int.negSucc 8474632607763, Int.ofNat 5009730564600, Int.ofNat 6825548775836, Int.negSucc 4366094576410, Int.negSucc 5160740059631,
    Int.ofNat 755964992568, Int.ofNat 2631099953734, Int.ofNat 667242064825, Int.negSucc 652964675996, Int.negSucc 410616167945, Int.ofNat 1943431059, Int.ofNat 86830582181, Int.ofNat 29038951940,
    Int.negSucc 2613845493, Int.negSucc 2850565977, Int.negSucc 1446064996, Int.negSucc 202712153, Int.negSucc 31368373, Int.negSucc 1278103, Int.negSucc 57443, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4016578260683, Int.negSucc 7025006104108, Int.ofNat 8937913452644, Int.negSucc 9022896496563, Int.ofNat 11435367422832, Int.negSucc 12582049271000, Int.ofNat 14733995167021, Int.negSucc 16557766782421,
    Int.ofNat 17179435141851, Int.negSucc 18831052042583, Int.ofNat 16281558191274, Int.negSucc 16673255166575, Int.ofNat 9809665938749, Int.negSucc 8465681496428, Int.negSucc 1680957897225, Int.ofNat 3515429010516,
    Int.negSucc 12476011308627, Int.ofNat 12041730837337, Int.negSucc 13687978788670, Int.ofNat 9743603140827, Int.negSucc 2187251261189, Int.negSucc 1455584352936, Int.ofNat 11095768497721, Int.negSucc 8282833910274,
    Int.ofNat 9397949939555, Int.negSucc 1508562296318, Int.negSucc 5754544571691, Int.ofNat 7277096009132, Int.negSucc 9402855246201, Int.ofNat 457293359301, Int.ofNat 5571318739848, Int.negSucc 8142882854981,
    Int.ofNat 4414363683442, Int.ofNat 3427355666671, Int.negSucc 7772952527120, Int.ofNat 4164383060062, Int.ofNat 7814563704268, Int.negSucc 3891107552906, Int.negSucc 6229095069831, Int.ofNat 180106283894,
    Int.ofNat 3114912179130, Int.ofNat 1084537848044, Int.negSucc 714302112978, Int.negSucc 560952414440, Int.negSucc 30110546726, Int.ofNat 110074213607, Int.ofNat 41064505967, Int.negSucc 1886606979,
    Int.negSucc 3602711785, Int.negSucc 2001134884, Int.negSucc 289743121, Int.negSucc 46351141, Int.negSucc 1927958, Int.negSucc 88626, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7946582434072, Int.ofNat 13340215863683, Int.negSucc 15689845984864, Int.ofNat 12577983724822, Int.negSucc 14823777623621, Int.ofNat 10609988965851, Int.negSucc 12606241464428, Int.ofNat 6761106284310,
    Int.negSucc 8239386721227, Int.ofNat 680158664383, Int.negSucc 1540933467743, Int.negSucc 6718602867179, Int.ofNat 6033459347698, Int.negSucc 12439302148204, Int.ofNat 10932477572452, Int.negSucc 12124305733590,
    Int.ofNat 9206977348624, Int.negSucc 3692593832114, Int.ofNat 849147649610, Int.ofNat 7833841213667, Int.negSucc 7051045357520, Int.ofNat 11293782245930, Int.negSucc 5446491061652, Int.ofNat 1473293715504,
    Int.ofNat 3980945171352, Int.negSucc 9196434941211, Int.ofNat 6519404470177, Int.negSucc 3945042367446, Int.negSucc 3507474839711, Int.ofNat 7121865368827, Int.negSucc 6717565952367, Int.ofNat 58952222028,
    Int.ofNat 4714850347860, Int.negSucc 5123187333098, Int.ofNat 3142638487825, Int.ofNat 7295676014944, Int.negSucc 3439256977851, Int.negSucc 6613908530618, Int.negSucc 291824570486, Int.ofNat 3403826045512,
    Int.ofNat 1457747565807, Int.negSucc 738351723983, Int.negSucc 703900290255, Int.negSucc 69075264476, Int.ofNat 132179981796, Int.ofNat 54275712235, Int.negSucc 671845562, Int.negSucc 4359259599,
    Int.negSucc 2647010393, Int.negSucc 395289828, Int.negSucc 65336753, Int.negSucc 2774641, Int.negSucc 130478, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1802284088116, Int.negSucc 434181348202, Int.negSucc 4177278944852, Int.ofNat 746323524114, Int.negSucc 5806841426080, Int.ofNat 2987624881885, Int.negSucc 8134766818845, Int.ofNat 5865171005699,
    Int.negSucc 10311242838472, Int.ofNat 8387609902223, Int.negSucc 10866247294859, Int.ofNat 8963470380228, Int.negSucc 8116112821062, Int.ofNat 6093789461135, Int.negSucc 1534708137201, Int.ofNat 17117583912,
    Int.ofNat 6353770208839, Int.negSucc 5778327237648, Int.ofNat 9856521929845, Int.negSucc 5966684294666, Int.ofNat 4666089468780, Int.ofNat 737184480347, Int.negSucc 4958637649591, Int.ofNat 6763767953619,
    Int.negSucc 7209720016772, Int.ofNat 2784132727014, Int.ofNat 1243915651724, Int.negSucc 6222754089460, Int.ofNat 5303990093488, Int.negSucc 4127207340978, Int.negSucc 2698617418811, Int.ofNat 5427333301807,
    Int.negSucc 1765903605044, Int.ofNat 2094850920151, Int.ofNat 5512069074875, Int.negSucc 3164467265420, Int.negSucc 6250514980649, Int.negSucc 503694181955, Int.ofNat 3464171718482, Int.ofNat 1705899022156,
    Int.negSucc 730561656498, Int.negSucc 818330443851, Int.negSucc 108865798986, Int.ofNat 150919921872, Int.ofNat 67394873911, Int.ofNat 914319200, Int.negSucc 5058232596, Int.negSucc 3348158948,
    Int.negSucc 514914082, Int.negSucc 87890592, Int.negSucc 3811202, Int.negSucc 183374, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3368507932020, Int.negSucc 8266849070281, Int.ofNat 6725012923331, Int.negSucc 7982728216917, Int.ofNat 6559166632814, Int.negSucc 7151242904401, Int.ofNat 5873274236982, Int.negSucc 5329802076700,
    Int.ofNat 4183916589980, Int.negSucc 2149709577501, Int.ofNat 1217186368981, Int.ofNat 2184070298196, Int.negSucc 2529322722612, Int.ofNat 6311952952829, Int.negSucc 5331653065117, Int.ofNat 7742848855533,
    Int.negSucc 4777849143072, Int.ofNat 4464255299029, Int.negSucc 50589934216, Int.negSucc 2078703679169, Int.ofNat 5396051881860, Int.negSucc 6022815299983, Int.ofNat 5221513647581, Int.negSucc 2634373710644,
    Int.negSucc 1882885100627, Int.ofNat 3353923068617, Int.negSucc 6718227029662, Int.ofNat 2050187289396, Int.negSucc 1066641547375, Int.negSucc 3040701966592, Int.ofNat 5497777265754, Int.ofNat 938504631212,
    Int.ofNat 1003747734186, Int.ofNat 3095417642380, Int.negSucc 3025745723222, Int.negSucc 5252302657569, Int.negSucc 401258664741, Int.ofNat 3300849664140, Int.ofNat 1773134422807, Int.negSucc 701710403459,
    Int.negSucc 885862320468, Int.negSucc 142146465631, Int.ofNat 164347129215, Int.ofNat 78890911697, Int.ofNat 2638576100, Int.negSucc 5638547553, Int.negSucc 4051185995, Int.negSucc 640612136,
    Int.negSucc 112862730, Int.negSucc 4998134, Int.negSucc 246108, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 306217922666, Int.negSucc 497532481571, Int.ofNat 929619352103, Int.negSucc 1002185676181, Int.ofNat 1857105002015, Int.negSucc 1964930320978, Int.ofNat 3273524094609, Int.negSucc 3201623291330,
    Int.ofNat 4832196242735, Int.negSucc 4249674492144, Int.ofNat 5841436139824, Int.negSucc 4312419888175, Int.ofNat 5358095264159, Int.negSucc 2548330285844, Int.ofNat 2757920832571, Int.ofNat 1085020040474,
    Int.negSucc 1259853340578, Int.ofNat 4811422574236, Int.negSucc 4170827721753, Int.ofNat 5304790681521, Int.negSucc 3267073778454, Int.ofNat 763475704789, Int.ofNat 669778190475, Int.negSucc 5105347120842,
    Int.ofNat 2499333912962, Int.negSucc 4991391579893, Int.negSucc 341692978375, Int.ofNat 1718541203202, Int.negSucc 1640426789766, Int.ofNat 4879507393411, Int.ofNat 2175581619574, Int.negSucc 137727821999,
    Int.ofNat 788157518800, Int.negSucc 2847837362580, Int.negSucc 3863769798316, Int.negSucc 51806527627, Int.ofNat 2949672732813, Int.ofNat 1646929552200, Int.negSucc 662562384070, Int.negSucc 895359518751,
    Int.negSucc 162300088452, Int.ofNat 171101485974, Int.ofNat 87261986896, Int.ofNat 4193345061, Int.negSucc 6049758320, Int.negSucc 4690430447, Int.negSucc 761376400, Int.negSucc 138386929,
    Int.negSucc 6259885, Int.negSucc 315523, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1696498889179, Int.ofNat 4344914093649, Int.negSucc 3328979649215, Int.ofNat 4340698518959, Int.negSucc 3073801935550, Int.ofNat 4203166649408, Int.negSucc 2449960065096, Int.ofNat 3695559004201,
    Int.negSucc 1225345524205, Int.ofNat 2559028970495, Int.ofNat 720610338219, Int.ofNat 715931349977, Int.ofNat 3095403739805, Int.negSucc 1437904585596, Int.ofNat 4900104228090, Int.negSucc 2903999738459,
    Int.ofNat 4598021202416, Int.negSucc 2579265082949, Int.ofNat 1287629230000, Int.negSucc 506689145559, Int.negSucc 3474292652752, Int.ofNat 1321297181456, Int.negSucc 5491491076850, Int.ofNat 758421024252,
    Int.negSucc 1915795080742, Int.negSucc 879556458399, Int.ofNat 3542969465689, Int.ofNat 90823924876, Int.ofNat 3597268981271, Int.ofNat 1949281908739, Int.negSucc 1192981543141, Int.negSucc 840224900829,
    Int.negSucc 2461307037765, Int.negSucc 2381584116806, Int.ofNat 391972350997, Int.ofNat 2465940947453, Int.ofNat 1361552718960, Int.negSucc 619360623133, Int.negSucc 845687645108, Int.negSucc 165352429836,
    Int.ofNat 170584382266, Int.ofNat 91348535697, Int.ofNat 5271404309, Int.negSucc 6259408523, Int.negSucc 5197570017, Int.negSucc 864626814, Int.negSucc 162056755, Int.negSucc 7489237,
    Int.negSucc 386515, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 592226291894, Int.ofNat 1949622542499, Int.ofNat 1054347561253, Int.ofNat 2304189028093, Int.ofNat 659228653335, Int.ofNat 2969000759258, Int.ofNat 5000572950, Int.ofNat 3804733412678,
    Int.negSucc 834573924001, Int.ofNat 4496087205224, Int.negSucc 1647704880112, Int.ofNat 4509448943284, Int.negSucc 2071765765187, Int.ofNat 3231574766126, Int.negSucc 1750646010199, Int.ofNat 439823312389,
    Int.negSucc 700189039307, Int.negSucc 3001790203038, Int.ofNat 395927867058, Int.negSucc 4938503604034, Int.ofNat 586477838263, Int.negSucc 3303737111119, Int.negSucc 95621121556, Int.ofNat 1133680101371,
    Int.negSucc 149038947522, Int.ofNat 3980810434642, Int.ofNat 1029547243130, Int.ofNat 1886421642174, Int.ofNat 886123993744, Int.negSucc 1916207311611, Int.negSucc 1561374884960, Int.negSucc 1822843796550,
    Int.negSucc 1072767682801, Int.ofNat 762878607530, Int.ofNat 1913843164584, Int.ofNat 985567986448, Int.negSucc 572359730092, Int.negSucc 745867318616, Int.negSucc 151133201645, Int.ofNat 162991601955,
    Int.ofNat 90588702230, Int.ofNat 5649798413, Int.negSucc 6256363264, Int.negSucc 5513427397, Int.negSucc 938303410, Int.negSucc 181274477, Int.negSucc 8560522, Int.negSucc 452506,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2066093372025, Int.negSucc 1136031733738, Int.ofNat 4085160088099, Int.negSucc 1226677683292, Int.ofNat 3895481827651, Int.negSucc 1366390958500, Int.ofNat 3423929838024, Int.negSucc 1470386518849,
    Int.ofNat 2474801108937, Int.negSucc 1422999017511, Int.ofNat 894816349742, Int.negSucc 1128017662833, Int.negSucc 1233237484242, Int.negSucc 602719714800, Int.negSucc 3354837402369, Int.negSucc 53047762280,
    Int.negSucc 4399142782790, Int.ofNat 217321110622, Int.negSucc 3299995178102, Int.ofNat 142751111139, Int.negSucc 157123655672, Int.ofNat 149548462308, Int.ofNat 2923630682861, Int.ofNat 638127424988,
    Int.ofNat 3103723822433, Int.ofNat 909433049279, Int.ofNat 200825292447, Int.negSucc 225027591886, Int.negSucc 2114093432890, Int.negSucc 1491295550404, Int.negSucc 1041546413111, Int.negSucc 113912477635,
    Int.ofNat 947483624348, Int.ofNat 1357864821811, Int.ofNat 598966619387, Int.negSucc 517819559554, Int.negSucc 612630955391, Int.negSucc 123236018249, Int.ofNat 149232154478, Int.ofNat 85140627961,
    Int.ofNat 5254118308, Int.negSucc 6049945877, Int.negSucc 5599209306, Int.negSucc 973156978, Int.negSucc 193710294, Int.negSucc 9350014, Int.negSucc 506376, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 550067007833, Int.ofNat 27089584039, Int.negSucc 1085390111579, Int.negSucc 310340997790, Int.negSucc 1032580892710, Int.negSucc 975769400693, Int.negSucc 920683641024, Int.negSucc 1912780843539,
    Int.negSucc 730901112987, Int.negSucc 2950517985111, Int.negSucc 469209805003, Int.negSucc 3739407951494, Int.negSucc 183102170311, Int.negSucc 3771647523360, Int.ofNat 55992499379, Int.negSucc 2603175392586,
    Int.ofNat 221354713103, Int.negSucc 309947704419, Int.ofNat 389867307486, Int.ofNat 2101471708020, Int.ofNat 635534324231, Int.ofNat 2991208443401, Int.ofNat 736147121914, Int.ofNat 1503276625706,
    Int.ofNat 192683446507, Int.negSucc 984399133139, Int.negSucc 850855072185, Int.negSucc 1787977846238, Int.negSucc 960498494949, Int.negSucc 308574168213, Int.ofNat 434948628985, Int.ofNat 920205616927,
    Int.ofNat 855092272054, Int.ofNat 269378048442, Int.negSucc 451970169819, Int.negSucc 466231848602, Int.negSucc 87819713803, Int.ofNat 130771981921, Int.ofNat 75836161312, Int.ofNat 4179684348,
    Int.negSucc 5666013664, Int.negSucc 5444259045, Int.negSucc 964643616, Int.negSucc 197762417, Int.negSucc 9759130, Int.negSucc 541704, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1613798271827, Int.negSucc 525142641320, Int.negSucc 3270855270891, Int.negSucc 475505020654, Int.negSucc 3365767548649, Int.negSucc 375582246231, Int.negSucc 3405940691781, Int.negSucc 227614099777,
    Int.negSucc 3217358741394, Int.negSucc 41199496830, Int.negSucc 2594761884442, Int.ofNat 165983098647, Int.negSucc 1404256655501, Int.ofNat 373738234288, Int.ofNat 243343223098, Int.ofNat 561982518687,
    Int.ofNat 1838734629144, Int.ofNat 687082502835, Int.ofNat 2560617247105, Int.ofNat 632018940956, Int.ofNat 1810001950421, Int.ofNat 231710437030, Int.negSucc 18892804417, Int.negSucc 465901861574,
    Int.negSucc 1427605776923, Int.negSucc 880596246961, Int.negSucc 1142171969867, Int.negSucc 334351825273, Int.ofNat 210740171996, Int.ofNat 619764251292, Int.ofNat 733636052529, Int.ofNat 447738931837,
    Int.ofNat 36105106837, Int.negSucc 374559591607, Int.negSucc 325843263396, Int.negSucc 51743370788, Int.ofNat 109431281329, Int.ofNat 63983194584, Int.ofNat 2661890206, Int.negSucc 5141695281,
    Int.negSucc 5068204644, Int.negSucc 913891044, Int.negSucc 192893668, Int.negSucc 9734507, Int.negSucc 554016, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 67284181511, Int.negSucc 1939713085493, Int.ofNat 157533013375, Int.negSucc 1759903115587, Int.ofNat 224425058239, Int.negSucc 1373854665273, Int.ofNat 328360671207, Int.negSucc 750493487844,
    Int.ofNat 455305568346, Int.ofNat 100147123441, Int.ofNat 581181512927, Int.ofNat 1063488452751, Int.ofNat 668786555052, Int.ofNat 1872714928499, Int.ofNat 665207495739, Int.ofNat 2148366317660,
    Int.ofNat 506189167547, Int.ofNat 1599858078939, Int.ofNat 149149931637, Int.ofNat 350907987284, Int.negSucc 339366859824, Int.negSucc 891087265712, Int.negSucc 688203658841, Int.negSucc 1226160817198,
    Int.negSucc 527903594061, Int.negSucc 464057884067, Int.ofNat 129579064529, Int.ofNat 451690511106, Int.ofNat 554085674348, Int.ofNat 478898334698, Int.ofNat 157245032213, Int.negSucc 93711819958,
    Int.negSucc 290132883036, Int.negSucc 205873599693, Int.negSucc 20739093367, Int.ofNat 87151924521, Int.ofNat 51078791688, Int.ofNat 1007110664, Int.negSucc 4520251506, Int.negSucc 4516912593,
    Int.negSucc 827454987, Int.negSucc 179747608, Int.negSucc 9279357, Int.negSucc 541704, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 365045622848, Int.ofNat 617614596319, Int.ofNat 803783551589, Int.ofNat 629985726239, Int.ofNat 1012446310235, Int.ofNat 645974120683, Int.ofNat 1313110626514, Int.ofNat 647815113469,
    Int.ofNat 1619228484792, Int.ofNat 609294405860, Int.ofNat 1794154465482, Int.ofNat 499420062876, Int.ofNat 1675093813165, Int.ofNat 292928003250, Int.ofNat 1151154212744, Int.negSucc 8001828826,
    Int.ofNat 286682179868, Int.negSucc 341429686256, Int.negSucc 594412656516, Int.negSucc 564120614771, Int.negSucc 1014464418704, Int.negSucc 498693795126, Int.negSucc 705605571774, Int.negSucc 103823885869,
    Int.ofNat 25159801149, Int.ofNat 337493402535, Int.ofNat 457198859858, Int.ofNat 369681480472, Int.ofNat 241151541190, Int.negSucc 17504508064, Int.negSucc 138053394865, Int.negSucc 206670199894,
    Int.negSucc 114067821793, Int.ofNat 1776293624, Int.ofNat 65752523508, Int.ofNat 38516300818, Int.negSucc 490484575, Int.negSucc 3846751444, Int.negSucc 3853387690, Int.negSucc 715937751,
    Int.negSucc 160009805, Int.negSucc 8452782, Int.negSucc 506376, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r1_e0_p6 : List (List Int) := [
  [
    Int.ofNat 219714916926, Int.ofNat 1488169625500, Int.ofNat 425525631855, Int.ofNat 1476590948827, Int.ofNat 381116998698, Int.ofNat 1426386920795, Int.ofNat 299246125923, Int.ofNat 1289245522997,
    Int.ofNat 172447534993, Int.ofNat 1011971507335, Int.negSucc 95701425, Int.ofNat 568898359828, Int.negSucc 201932868063, Int.ofNat 6589891133, Int.negSucc 388340595868, Int.negSucc 525014824605,
    Int.negSucc 484721376867, Int.negSucc 804530776815, Int.negSucc 412037869920, Int.negSucc 671149309661, Int.negSucc 152365442792, Int.negSucc 202227381323, Int.ofNat 174665737035, Int.ofNat 250467329507,
    Int.ofNat 330908404296, Int.ofNat 330836244620, Int.ofNat 174581524181, Int.ofNat 71084099647, Int.negSucc 96346244420, Int.negSucc 127269658590, Int.negSucc 132645859307, Int.negSucc 51583290769,
    Int.ofNat 14982283122, Int.ofNat 46702548697, Int.ofNat 27361264874, Int.negSucc 1618020243, Int.negSucc 3164529411, Int.negSucc 3146086368, Int.negSucc 591868066, Int.negSucc 136055204,
    Int.negSucc 7357256, Int.negSucc 452506, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 286726361164, Int.negSucc 101727941467, Int.ofNat 536649342770, Int.negSucc 132353713842, Int.ofNat 424621562478, Int.negSucc 190490308810, Int.ofNat 236351367810, Int.negSucc 267882393772,
    Int.negSucc 17710896531, Int.negSucc 347865919454, Int.negSucc 301048720675, Int.negSucc 402972678003, Int.negSucc 541832572792, Int.negSucc 397500827213, Int.negSucc 644683648984, Int.negSucc 300512138644,
    Int.negSucc 537029969470, Int.negSucc 111680279515, Int.negSucc 239229900580, Int.ofNat 110650780521, Int.ofNat 97874573879, Int.ofNat 252067023833, Int.ofNat 265436698553, Int.ofNat 213943526134,
    Int.ofNat 176292473923, Int.ofNat 31150456844, Int.negSucc 20388350507, Int.negSucc 109476453262, Int.negSucc 91626883837, Int.negSucc 74167831603, Int.negSucc 14595496709, Int.ofNat 20140475443,
    Int.ofNat 30959038166, Int.ofNat 18239720679, Int.negSucc 2279233181, Int.negSucc 2512105613, Int.negSucc 2457598037, Int.negSucc 467422988, Int.negSucc 110482790, Int.negSucc 6117900,
    Int.negSucc 386515, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 171667147723, Int.negSucc 286154308457, Int.negSucc 345083370520, Int.negSucc 323934535441, Int.negSucc 347663020017, Int.negSucc 389436800459, Int.negSucc 343202939479, Int.negSucc 461149397023,
    Int.negSucc 319494961209, Int.negSucc 506026313891, Int.negSucc 262870101293, Int.negSucc 485576120911, Int.negSucc 164581939537, Int.negSucc 372497971978, Int.negSucc 30787534943, Int.negSucc 175652030202,
    Int.ofNat 108012222632, Int.ofNat 42550891210, Int.ofNat 198639482925, Int.ofNat 183543915990, Int.ofNat 190802704501, Int.ofNat 177896165698, Int.ofNat 84099672347, Int.ofNat 58186618798,
    Int.negSucc 43654037401, Int.negSucc 50076993169, Int.negSucc 87819585417, Int.negSucc 53296181091, Int.negSucc 33467660613, Int.ofNat 3375991042, Int.ofNat 19652063867, Int.ofNat 18904402860,
    Int.ofNat 11342820562, Int.negSucc 2491224571, Int.negSucc 1920450639, Int.negSucc 1836201647, Int.negSucc 352554190, Int.negSucc 85662241, Int.negSucc 4859304, Int.negSucc 315523,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 196993911845, Int.negSucc 183169055090, Int.negSucc 391155979929, Int.negSucc 168126755687, Int.negSucc 379391437393, Int.negSucc 136567634877, Int.negSucc 349893317290, Int.negSucc 86899158988,
    Int.negSucc 291759899454, Int.negSucc 20128954137, Int.negSucc 198490777639, Int.ofNat 56508288911, Int.negSucc 76713965192, Int.ofNat 126714957213, Int.ofNat 47377581650, Int.ofNat 166536017152,
    Int.ofNat 132253820422, Int.ofNat 153967086675, Int.ofNat 142455810216, Int.ofNat 86554348259, Int.ofNat 79703647290, Int.negSucc 4193316307, Int.negSucc 4684272280, Int.negSucc 63095849218,
    Int.negSucc 44791398389, Int.negSucc 55661206226, Int.negSucc 23920712801, Int.negSucc 9077707147, Int.ofNat 9247911587, Int.ofNat 16104192236, Int.ofNat 10398171481, Int.ofNat 6518790377,
    Int.negSucc 2351912637, Int.negSucc 1410865323, Int.negSucc 1311679225, Int.negSucc 253889758, Int.negSucc 63398934, Int.negSucc 3685735, Int.negSucc 246108, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 21297464668, Int.negSucc 143161997857, Int.ofNat 48206175544, Int.negSucc 126377031414, Int.ofNat 64215803932, Int.negSucc 92870236055, Int.ofNat 87848998041, Int.negSucc 44328537139,
    Int.ofNat 113689257429, Int.ofNat 13415884153, Int.ofNat 133291565130, Int.ofNat 68444200658, Int.ofNat 136264123646, Int.ofNat 103954417515, Int.ofNat 114018824694, Int.ofNat 104949983152,
    Int.ofNat 66125855519, Int.ofNat 69329361705, Int.ofNat 6020206383, Int.ofNat 15686947469, Int.negSucc 40807284999, Int.negSucc 23777798600, Int.negSucc 51629334524, Int.negSucc 27621933473,
    Int.negSucc 27499979707, Int.negSucc 6418778184, Int.ofNat 2812843950, Int.ofNat 8824064778, Int.ofNat 11600229764, Int.ofNat 4920519411, Int.ofNat 3406771758, Int.negSucc 1995115174,
    Int.negSucc 993973652, Int.negSucc 895431036, Int.negSucc 174508927, Int.negSucc 44774613, Int.negSucc 2668848, Int.negSucc 183374, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16247113606, Int.ofNat 112826871295, Int.ofNat 36413569801, Int.ofNat 113228217407, Int.ofNat 47183787307, Int.ofNat 112358859299, Int.ofNat 61743718017, Int.ofNat 107166358177,
    Int.ofNat 74926453285, Int.ofNat 94026447691, Int.ofNat 80183848657, Int.ofNat 70341260411, Int.ofNat 71804547333, Int.ofNat 36845375236, Int.ofNat 48558220280, Int.negSucc 367024717,
    Int.ofNat 16868971251, Int.negSucc 30193731731, Int.negSucc 10129628536, Int.negSucc 41350008984, Int.negSucc 20137101712, Int.negSucc 30755761691, Int.negSucc 12085528764, Int.negSucc 8874275216,
    Int.ofNat 1367018078, Int.ofNat 6685136120, Int.ofNat 6102459026, Int.ofNat 7474738375, Int.ofNat 1758844949, Int.ofNat 1568619741, Int.negSucc 1549827277, Int.negSucc 670198450,
    Int.negSucc 583853601, Int.negSucc 114437615, Int.negSucc 30163035, Int.negSucc 1844255, Int.negSucc 130478, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30777038080, Int.ofNat 58660131904, Int.ofNat 59489615117, Int.ofNat 58295593190, Int.ofNat 53115885607, Int.ofNat 56509101354, Int.ofNat 42083893427, Int.ofNat 51566079020,
    Int.ofNat 26429194641, Int.ofNat 41884598186, Int.ofNat 7361341694, Int.ofNat 27258339418, Int.negSucc 12067450521, Int.ofNat 9992314307, Int.negSucc 27068653220, Int.negSucc 5064366674,
    Int.negSucc 32695162345, Int.negSucc 12587025446, Int.negSucc 26850026957, Int.negSucc 10545832761, Int.negSucc 12997170783, Int.negSucc 2793428766, Int.ofNat 569621556, Int.ofNat 3244954486,
    Int.ofNat 6406984322, Int.ofNat 3301592176, Int.ofNat 4329038004, Int.ofNat 182786530, Int.ofNat 588895690, Int.negSucc 1114068732, Int.negSucc 431681025, Int.negSucc 363398523,
    Int.negSucc 71564685, Int.negSucc 19374152, Int.negSucc 1215737, Int.negSucc 88626, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14408965611, Int.ofNat 5821420178, Int.ofNat 28271788103, Int.ofNat 2210726448, Int.ofNat 26469571639, Int.negSucc 4513468555, Int.ofNat 23051774016, Int.negSucc 13245084794,
    Int.ofNat 17826349455, Int.negSucc 22161480667, Int.ofNat 11230897628, Int.negSucc 28837571053, Int.ofNat 4604921401, Int.negSucc 30823601052, Int.negSucc 115232474, Int.negSucc 26748010850,
    Int.negSucc 1452719071, Int.negSucc 17528978930, Int.ofNat 313033972, Int.negSucc 6692887996, Int.ofNat 2866807475, Int.ofNat 1199640250, Int.ofNat 3535717330, Int.ofNat 3626395771,
    Int.ofNat 1820835207, Int.ofNat 2063034075, Int.negSucc 205050269, Int.ofNat 158437543, Int.negSucc 690443413, Int.negSucc 255913981, Int.negSucc 212191639, Int.negSucc 42418430,
    Int.negSucc 11838398, Int.negSucc 764149, Int.negSucc 57443, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r1_e0_M : List (List Int) := c2_LHB_3_r1_e0_p0 ++ c2_LHB_3_r1_e0_p1 ++ c2_LHB_3_r1_e0_p2 ++ c2_LHB_3_r1_e0_p3 ++ c2_LHB_3_r1_e0_p4 ++ c2_LHB_3_r1_e0_p5 ++ c2_LHB_3_r1_e0_p6
private def c2_LHB_3_r1_e0 : List (List Int) × Nat := (c2_LHB_3_r1_e0_M, 17987223191057230)
private def c2_LHB_3_r1 : List (List (List Int) × Nat) := [c2_LHB_3_r1_e0]

private def c2_LHB_3_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 7579741443355332545, Int.negSucc 12034850399621379268, Int.ofNat 4798200367624680185, Int.ofNat 1953108365443642503, Int.negSucc 4827718384224981891, Int.ofNat 3764339219522165359, Int.negSucc 1115548184257918178, Int.negSucc 795747559458259084,
    Int.ofNat 1216915885661137220, Int.negSucc 727394015991945148, Int.ofNat 157361648164703316, Int.ofNat 111178718665138275, Int.negSucc 129596345012856007, Int.ofNat 68660879805839566, Int.negSucc 23374260938559881, Int.ofNat 5792341027525454,
    Int.negSucc 1385252516278937, Int.ofNat 379362367436204, Int.negSucc 36244284824543, Int.negSucc 46067336870268, Int.ofNat 19291288643311, Int.ofNat 9274209603792, Int.negSucc 9914673253038, Int.negSucc 1348249091656,
    Int.ofNat 3896434233576, Int.negSucc 821993373181, Int.negSucc 2374666854554, Int.ofNat 931130716808, Int.ofNat 603167784441, Int.negSucc 714619458121, Int.ofNat 721022060302, Int.ofNat 637768292516,
    Int.ofNat 23991025671, Int.ofNat 387633410246, Int.negSucc 204908336739, Int.negSucc 474349742270, Int.negSucc 132580774351, Int.negSucc 541902064384, Int.negSucc 326701608367, Int.ofNat 571918014193,
    Int.ofNat 378899474215, Int.negSucc 77016946657, Int.ofNat 310292708496, Int.ofNat 348318179288, Int.negSucc 450161268710, Int.negSucc 752086638514, Int.negSucc 66320472208, Int.ofNat 525071720493,
    Int.ofNat 358742046459, Int.negSucc 70500574955, Int.negSucc 218229563892, Int.negSucc 103408043125, Int.ofNat 24686994298, Int.ofNat 51774676207, Int.ofNat 23379853543, Int.negSucc 584173148,
    Int.negSucc 6613504294, Int.negSucc 3598905448, Int.negSucc 569846028, Int.ofNat 413639906, Int.ofNat 366319884, Int.ofNat 126255983, Int.ofNat 10459329, Int.negSucc 17608236,
    Int.negSucc 13151415, Int.negSucc 6017306, Int.negSucc 2114279, Int.negSucc 611023, Int.negSucc 151659, Int.negSucc 32453, Int.negSucc 6154, Int.negSucc 1021,
    Int.negSucc 152, Int.negSucc 20, Int.negSucc 2, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 5716511575900366912, Int.ofNat 7321005606893320565, Int.ofNat 1825577227295680820, Int.negSucc 9309460468176615801, Int.ofNat 10626545799896322315, Int.negSucc 6511429042583504468, Int.ofNat 1096254766694246148, Int.ofNat 2108675579606099985,
    Int.negSucc 2432581159165069759, Int.ofNat 1280802517813452185, Int.negSucc 187550443716127440, Int.negSucc 263016237781260235, Int.ofNat 254504145878159279, Int.negSucc 125119160662106779, Int.ofNat 39929267998323588, Int.negSucc 9327927199542318,
    Int.ofNat 2244230938025194, Int.negSucc 633517081697037, Int.ofNat 37065674084483, Int.ofNat 96448928735791, Int.negSucc 32722250921933, Int.negSucc 22749083404273, Int.ofNat 19677426251275, Int.ofNat 1967396399403,
    Int.negSucc 9944754456138, Int.ofNat 1345652667408, Int.ofNat 1987398909593, Int.negSucc 1469007540747, Int.negSucc 779238795898, Int.ofNat 844750959345, Int.ofNat 1684408484943, Int.negSucc 85744733046,
    Int.ofNat 412433947885, Int.ofNat 1475581369135, Int.negSucc 897608075769, Int.negSucc 1207926292903, Int.ofNat 65681163775, Int.negSucc 1030100979703, Int.negSucc 816003497685, Int.ofNat 1163122518133,
    Int.ofNat 837788226523, Int.negSucc 196659531917, Int.ofNat 606243941528, Int.ofNat 721158665761, Int.negSucc 932150460029, Int.negSucc 1499235064015, Int.negSucc 107159959610, Int.ofNat 1042081353478,
    Int.ofNat 716684516474, Int.negSucc 144967826439, Int.negSucc 441424250917, Int.negSucc 201058130474, Int.ofNat 49899413601, Int.ofNat 102977582133, Int.ofNat 47141167888, Int.negSucc 1998887188,
    Int.negSucc 13057864198, Int.negSucc 7141724683, Int.negSucc 1161011639, Int.ofNat 879803813, Int.ofNat 707086874, Int.ofNat 258691814, Int.ofNat 16961276, Int.negSucc 34746540,
    Int.negSucc 26306606, Int.negSucc 11954871, Int.negSucc 4178420, Int.negSucc 1211411, Int.negSucc 297907, Int.negSucc 64148, Int.negSucc 12025, Int.negSucc 2012,
    Int.negSucc 296, Int.negSucc 39, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 11827703148025208480, Int.ofNat 23170064997122040566, Int.negSucc 21022024104885597768, Int.ofNat 16190808280520820721, Int.negSucc 9162036482692669543, Int.ofNat 2231693945776674768, Int.ofNat 2162300765207506609, Int.negSucc 3266152260567481399,
    Int.ofNat 2209775120007534007, Int.negSucc 720435820218251135, Int.negSucc 161755001720952536, Int.ofNat 354905179652430376, Int.negSucc 229123537362636653, Int.ofNat 87968380849505007, Int.negSucc 21225697271279965, Int.ofNat 3628142657373665,
    Int.negSucc 1007081435316058, Int.ofNat 340351382472984, Int.ofNat 55888731988613, Int.negSucc 105326620948354, Int.ofNat 21128621425211, Int.ofNat 26320384833257, Int.negSucc 16616715733429, Int.negSucc 6473305852359,
    Int.ofNat 7697201846281, Int.negSucc 187726390053, Int.negSucc 5100701732042, Int.ofNat 1436744963654, Int.ofNat 1489157617099, Int.negSucc 1267460088312, Int.ofNat 1289851891070, Int.ofNat 1238443455844,
    Int.ofNat 161198362870, Int.ofNat 709743022843, Int.negSucc 516965174038, Int.negSucc 897787388703, Int.negSucc 251529457852, Int.negSucc 1120969741063, Int.negSucc 596592510457, Int.ofNat 1192461189496,
    Int.ofNat 722256593970, Int.negSucc 161982064986, Int.ofNat 644036991838, Int.ofNat 660453083026, Int.negSucc 951231124329, Int.negSucc 1484566623522, Int.negSucc 77677550569, Int.ofNat 1067112885982,
    Int.ofNat 692839222733, Int.negSucc 164721033871, Int.negSucc 437386441219, Int.negSucc 197074631100, Int.ofNat 55099103723, Int.ofNat 103494593736, Int.ofNat 44810906347, Int.negSucc 2266734451,
    Int.negSucc 13303012345, Int.negSucc 6992435659, Int.negSucc 1001451257, Int.ofNat 858870748, Int.ofNat 721515499, Int.ofNat 241552457, Int.ofNat 16093687, Int.negSucc 35840508,
    Int.negSucc 25952807, Int.negSucc 11693350, Int.negSucc 4066826, Int.negSucc 1164797, Int.negSucc 286593, Int.negSucc 60837, Int.negSucc 11431, Int.negSucc 1882,
    Int.negSucc 277, Int.negSucc 36, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 17947656165132002130, Int.negSucc 32018613615977020960, Int.ofNat 21975116992528809191, Int.negSucc 9734064395617223291, Int.negSucc 336190236919081387, Int.ofNat 5580157799424257175, Int.negSucc 6046065470201174900, Int.ofNat 3803678873314217814,
    Int.negSucc 1253880842719367976, Int.negSucc 244059734528349155, Int.ofNat 611530154295436182, Int.negSucc 413937217096600639, Int.ofNat 157700793514352576, Int.negSucc 27789357263465726, Int.negSucc 3666464791544352, Int.ofNat 2672335365327708,
    Int.negSucc 135653523260499, Int.negSucc 27560758596788, Int.negSucc 165591294790106, Int.ofNat 104152437433599, Int.ofNat 4478755806720, Int.negSucc 35913240052608, Int.ofNat 11992928566953, Int.ofNat 8915584622324,
    Int.negSucc 9063390402477, Int.negSucc 1646356118299, Int.ofNat 2526205934878, Int.negSucc 311284476436, Int.negSucc 1351797099682, Int.ofNat 662354297688, Int.ofNat 2087191068894, Int.negSucc 157876138844,
    Int.ofNat 249651970762, Int.ofNat 1479453936158, Int.negSucc 932300493874, Int.negSucc 1236086755925, Int.ofNat 33450543561, Int.negSucc 1020913452755, Int.negSucc 690174919970, Int.ofNat 1215947288134,
    Int.ofNat 771747336897, Int.negSucc 194434745767, Int.ofNat 641537734399, Int.ofNat 646044165766, Int.negSucc 1027493216749, Int.negSucc 1460604812605, Int.ofNat 4290527597, Int.ofNat 1074293830182,
    Int.ofNat 664339766670, Int.negSucc 190445432108, Int.negSucc 442438153316, Int.negSucc 181829847686, Int.ofNat 61514830677, Int.ofNat 102449990016, Int.ofNat 43214339284, Int.negSucc 4070349144,
    Int.negSucc 13235023005, Int.negSucc 6699649338, Int.negSucc 893150381, Int.ofNat 935821357, Int.ofNat 687345229, Int.ofNat 234958447, Int.ofNat 8364007, Int.negSucc 36124717,
    Int.negSucc 25524731, Int.negSucc 11286012, Int.negSucc 3861582, Int.negSucc 1099398, Int.negSucc 265929, Int.negSucc 56253, Int.negSucc 10375, Int.negSucc 1702,
    Int.negSucc 246, Int.negSucc 32, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 6700137121850288462, Int.ofNat 9462285060216421004, Int.negSucc 92093787699740724, Int.negSucc 9179668223904783153, Int.ofNat 13625143165478178138, Int.negSucc 12162925633276726455, Int.ofNat 7203994016972208724, Int.negSucc 2215982287885991358,
    Int.negSucc 674579945315797477, Int.ofNat 1369994639493631327, Int.negSucc 921252492772748601, Int.ofNat 334672888170860002, Int.negSucc 25848964954695426, Int.negSucc 43020745097769202, Int.ofNat 25049073541662431, Int.negSucc 6082662513556406,
    Int.ofNat 492342040307218, Int.negSucc 210121465263366, Int.ofNat 263055410902103, Int.negSucc 79055387971218, Int.negSucc 37503170511603, Int.ofNat 39118415475986, Int.negSucc 2272144957555, Int.negSucc 16026335740411,
    Int.ofNat 5317413480113, Int.ofNat 4146701666498, Int.negSucc 5371633452667, Int.negSucc 51428203956, Int.ofNat 2104228422473, Int.negSucc 617592842232, Int.ofNat 861235367053, Int.ofNat 1037064864200,
    Int.ofNat 512124710836, Int.ofNat 542053080200, Int.negSucc 849028437694, Int.negSucc 751671500940, Int.negSucc 201590202629, Int.negSucc 1217713076302, Int.negSucc 426082301485, Int.ofNat 1323393807492,
    Int.ofNat 613398198844, Int.negSucc 178818022164, Int.ofNat 708370598828, Int.ofNat 543209631375, Int.negSucc 1096152358972, Int.negSucc 1412070462684, Int.ofNat 86769224846, Int.ofNat 1107468786504,
    Int.ofNat 614125827350, Int.negSucc 232658476037, Int.negSucc 436330364011, Int.negSucc 167120610340, Int.ofNat 71131543871, Int.ofNat 102446899761, Int.ofNat 38888796343, Int.negSucc 5357297365,
    Int.negSucc 13398048215, Int.negSucc 6352597818, Int.negSucc 607360977, Int.ofNat 939208276, Int.ofNat 684244312, Int.ofNat 209198172, Int.ofNat 2727639, Int.negSucc 37281401,
    Int.negSucc 24804964, Int.negSucc 10692385, Int.negSucc 3606769, Int.negSucc 1005723, Int.negSucc 240974, Int.negSucc 49928, Int.negSucc 9121, Int.negSucc 1464,
    Int.negSucc 209, Int.negSucc 27, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 9402133027450479403, Int.ofNat 20389677925462389456, Int.negSucc 23275147314600260578, Int.ofNat 23624268877806318302, Int.negSucc 19195330549284117964, Int.ofNat 11269678136658851578, Int.negSucc 3390798909510277554, Int.negSucc 1504848321721046106,
    Int.ofNat 2859775150255585944, Int.negSucc 2056994721268581318, Int.ofNat 819391273172196288, Int.negSucc 69217751294294024, Int.negSucc 138588149449994999, Int.ofNat 97950205289192748, Int.negSucc 32397392877440261, Int.ofNat 4668338204910556,
    Int.negSucc 137394936782764, Int.ofNat 451952754428693, Int.negSucc 321715930452402, Int.ofNat 16688951515680, Int.ofNat 78647430856716, Int.negSucc 39607295776733, Int.negSucc 10809192514925, Int.ofNat 18287534260354,
    Int.negSucc 3361047638254, Int.negSucc 7191425854419, Int.ofNat 2092502806713, Int.ofNat 2274048072899, Int.negSucc 1998423106596, Int.ofNat 35349501954, Int.ofNat 2736901848215, Int.negSucc 131356627114,
    Int.negSucc 76286838765, Int.ofNat 1369275070561, Int.negSucc 950228532862, Int.negSucc 1234525693681, Int.negSucc 69262635841, Int.negSucc 993621777554, Int.negSucc 408599447344, Int.ofNat 1293251773096,
    Int.ofNat 622310151621, Int.negSucc 172368476517, Int.ofNat 703182605760, Int.ofNat 475830019944, Int.negSucc 1200519673629, Int.negSucc 1355808186603, Int.ofNat 223919698518, Int.ofNat 1118126897547,
    Int.ofNat 550759102943, Int.negSucc 274872006204, Int.negSucc 436595820578, Int.negSucc 142269838889, Int.ofNat 82336183335, Int.ofNat 99765330777, Int.ofNat 35209381436, Int.negSucc 7785839818,
    Int.negSucc 13322756825, Int.negSucc 5784448908, Int.negSucc 395344595, Int.ofNat 1018518027, Int.ofNat 640420144, Int.ofNat 189189030, Int.negSucc 6891946, Int.negSucc 37944785,
    Int.negSucc 23819098, Int.negSucc 9989788, Int.negSucc 3279115, Int.negSucc 899959, Int.negSucc 210588, Int.negSucc 42952, Int.negSucc 7665, Int.negSucc 1207,
    Int.negSucc 168, Int.negSucc 21, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 15292123981482180683, Int.negSucc 29846752671416291449, Int.ofNat 26899013450279309346, Int.negSucc 20661131013518120655, Int.ofNat 11714954309093057153, Int.negSucc 2739697491886294016, Int.negSucc 3252327329403218758, Int.ofNat 5073648117396581476,
    Int.negSucc 3857604390184044300, Int.ofNat 1740449525692620011, Int.negSucc 247043955061767727, Int.negSucc 288379846020445540, Int.ofNat 259600547984238234, Int.negSucc 108003488040858290, Int.ofNat 21717362002340143, Int.negSucc 86012477147297,
    Int.ofNat 14040356453729, Int.negSucc 795151793008447, Int.ofNat 295936458475419, Int.ofNat 87382014978993, Int.negSucc 110834649232242, Int.ofNat 22286439601649, Int.ofNat 28799736423110, Int.negSucc 22465348657874,
    Int.negSucc 4233039636938, Int.ofNat 9717937877477, Int.negSucc 3237989787866, Int.negSucc 2715204081235, Int.ofNat 2210472810085, Int.ofNat 860548869454, Int.ofNat 343649132562, Int.ofNat 432272317291,
    Int.ofNat 1073024608929, Int.ofNat 369592260640, Int.negSucc 1404746820144, Int.negSucc 546715132117, Int.negSucc 97563168485, Int.negSucc 1318234404627, Int.negSucc 145958775288, Int.ofNat 1484650837781,
    Int.ofNat 430326459454, Int.negSucc 182100098125, Int.ofNat 790898916499, Int.ofNat 321893950459, Int.negSucc 1306209300308, Int.negSucc 1248080400145, Int.ofNat 354145015934, Int.ofNat 1139020958161,
    Int.ofNat 469823674199, Int.negSucc 333446149191, Int.negSucc 422328164730, Int.negSucc 115779094684, Int.ofNat 93789297911, Int.ofNat 97971388170, Int.ofNat 28954502062, Int.negSucc 9788231477,
    Int.negSucc 13149199322, Int.negSucc 5233823949, Int.negSucc 24249179, Int.ofNat 1027518458, Int.ofNat 611735993, Int.ofNat 157780334, Int.negSucc 15923528, Int.negSucc 38384520,
    Int.negSucc 22643455, Int.negSucc 9114231, Int.negSucc 2922586, Int.negSucc 779660, Int.negSucc 178530, Int.negSucc 35503, Int.negSucc 6176, Int.negSucc 948,
    Int.negSucc 128, Int.negSucc 15, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 8754338223507914895, Int.ofNat 16018549029502530663, Int.negSucc 11647396845247855176, Int.ofNat 5116016025073257506, Int.ofNat 1722776228809232915, Int.negSucc 6464118986807294809, Int.ofNat 7664741342108572878, Int.negSucc 5827999182203951054,
    Int.ofNat 2850177627609098880, Int.negSucc 526073214409528071, Int.negSucc 479887036748215553, Int.ofNat 527888967518218480, Int.negSucc 263095468039673842, Int.ofNat 67516080879738167, Int.negSucc 1758905580343102, Int.negSucc 2853862482070212,
    Int.negSucc 1023438066238993, Int.ofNat 1109688302142790, Int.negSucc 108114675566827, Int.negSucc 215324467682803, Int.ofNat 117936208736802, Int.ofNat 6730118483360, Int.negSucc 45593946516880, Int.ofNat 15968423138093,
    Int.ofNat 11329704032479, Int.negSucc 11611480036461, Int.negSucc 1932298473538, Int.ofNat 5744325229157, Int.negSucc 1530543338098, Int.negSucc 1240256551916, Int.ofNat 3132329403325, Int.ofNat 275141519363,
    Int.negSucc 463319037041, Int.ofNat 910215684669, Int.negSucc 889491174126, Int.negSucc 1077363515371, Int.negSucc 296540204514, Int.negSucc 938941435542, Int.ofNat 68321523813, Int.ofNat 1341164872014,
    Int.ofNat 367138452266, Int.negSucc 99635253827, Int.ofNat 766386486326, Int.ofNat 178667407018, Int.negSucc 1406743943212, Int.negSucc 1134904077980, Int.ofNat 534923251882, Int.ofNat 1131619581752,
    Int.ofNat 364243227626, Int.negSucc 382134997674, Int.negSucc 409516458843, Int.negSucc 82071153484, Int.ofNat 107070622731, Int.ofNat 92121016357, Int.ofNat 23208082757, Int.negSucc 12243168665,
    Int.negSucc 12859348284, Int.negSucc 4384199971, Int.ofNat 246392995, Int.ofNat 1075885051, Int.ofNat 556170416, Int.ofNat 126133671, Int.negSucc 25042218, Int.negSucc 38663065,
    Int.negSucc 21031981, Int.negSucc 8180156, Int.negSucc 2528430, Int.negSucc 656134, Int.negSucc 146015, Int.negSucc 28129, Int.negSucc 4769, Int.negSucc 703,
    Int.negSucc 92, Int.negSucc 10, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def c2_LHB_3_r2_e0_p1 : List (List Int) := [
  [
    Int.negSucc 1038875139695016968, Int.ofNat 2988440475262104143, Int.negSucc 5374814892044761698, Int.ofNat 8194151468056754732, Int.negSucc 9961630590721615059, Int.ofNat 9533962174362520399, Int.negSucc 6948586500481881275, Int.ofNat 3462099689322355039,
    Int.negSucc 629330019558110167, Int.negSucc 744662552193892413, Int.ofNat 880989414544308580, Int.negSucc 497527013478561362, Int.ofNat 152349424639758221, Int.negSucc 8240396726391753, Int.negSucc 10590565943036450, Int.ofNat 593997002060190,
    Int.ofNat 2660252841809850, Int.negSucc 939236303341027, Int.negSucc 261411080780574, Int.ofNat 307529725540147, Int.negSucc 77575486490198, Int.negSucc 53101894360954, Int.ofNat 56773012967802, Int.negSucc 7527745183672,
    Int.negSucc 21412241004326, Int.ofNat 10093161227408, Int.ofNat 3736070428208, Int.negSucc 5057468123667, Int.ofNat 385525559617, Int.ofNat 3100598493801, Int.ofNat 280948304433, Int.negSucc 784493898254,
    Int.ofNat 1609031589680, Int.ofNat 349917275561, Int.negSucc 2067900960177, Int.negSucc 381605138565, Int.ofNat 53319407856, Int.negSucc 1300565671163, Int.ofNat 225943323883, Int.ofNat 1571916241461,
    Int.ofNat 188994266652, Int.negSucc 132959014530, Int.ofNat 840704358070, Int.negSucc 29096564994, Int.negSucc 1517222386020, Int.negSucc 939315416724, Int.ofNat 696787029297, Int.ofNat 1108782595175,
    Int.ofNat 250665129263, Int.negSucc 443547171729, Int.negSucc 379630605943, Int.negSucc 44344761151, Int.ofNat 116406584919, Int.ofNat 86840715815, Int.ofNat 15516697438, Int.negSucc 14404683634,
    Int.negSucc 12083254521, Int.negSucc 3643359184, Int.ofNat 626899301, Int.ofNat 1066052201, Int.ofNat 496874026, Int.ofNat 93163584, Int.negSucc 34857098, Int.negSucc 37690331,
    Int.negSucc 19333467, Int.negSucc 7129513, Int.negSucc 2129860, Int.negSucc 534238, Int.negSucc 114502, Int.negSucc 21460, Int.negSucc 3470, Int.negSucc 499,
    Int.negSucc 62, Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 5621018761151258674, Int.negSucc 11322548020460567110, Int.ofNat 11344531951364324044, Int.negSucc 10759367404418001777, Int.ofNat 9043732699991049407, Int.negSucc 6183941154665380460, Int.ofNat 2889326590230331109, Int.negSucc 218461319655853763,
    Int.negSucc 1134259788876796398, Int.ofNat 1249315188007860146, Int.negSucc 753121112353845983, Int.ofNat 259126089804543125, Int.negSucc 19065825450306777, Int.negSucc 24434744318510494, Int.ofNat 6069728321120435, Int.ofNat 4710806315271722,
    Int.negSucc 3045762741803424, Int.ofNat 30064873694145, Int.ofNat 630944954854556, Int.negSucc 277007670115791, Int.negSucc 10990807110887, Int.ofNat 92973479284056, Int.negSucc 52403715310484, Int.negSucc 14713762181891,
    Int.ofNat 28221769510384, Int.negSucc 6116191872125, Int.negSucc 10145621480611, Int.ofNat 7059019901045, Int.ofNat 1419943514896, Int.negSucc 2548028895165, Int.ofNat 2332582128093, Int.ofNat 1181548345393,
    Int.negSucc 561196469161, Int.negSucc 150394959682, Int.negSucc 770724590781, Int.negSucc 595368105209, Int.negSucc 654092567367, Int.negSucc 855453801055, Int.ofNat 736760873561, Int.ofNat 1291344597965,
    Int.ofNat 8753693593, Int.ofNat 52708516896, Int.ofNat 778594806920, Int.negSucc 267089130412, Int.negSucc 1561035370581, Int.negSucc 741978218991, Int.ofNat 888629587768, Int.ofNat 1054641407592,
    Int.ofNat 103120618839, Int.negSucc 482548663619, Int.negSucc 344349922423, Int.negSucc 5194561384, Int.ofNat 127257610949, Int.ofNat 76625571218, Int.ofNat 8175633581, Int.negSucc 16077701124,
    Int.negSucc 11353762152, Int.negSucc 2588246629, Int.ofNat 890851628, Int.ofNat 1049019733, Int.ofNat 430123951, Int.ofNat 55129832, Int.negSucc 41051642, Int.negSucc 36757664,
    Int.negSucc 17186581, Int.negSucc 6074816, Int.negSucc 1737797, Int.negSucc 417486, Int.negSucc 86764, Int.negSucc 15407, Int.negSucc 2430, Int.negSucc 325,
    Int.negSucc 40, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 4288260764128787374, Int.ofNat 8275029527260174506, Int.negSucc 7330852133662837195, Int.ofNat 5697634096057774052, Int.negSucc 3499352701486788338, Int.ofNat 1163233849034796752, Int.ofNat 685455077198712067, Int.negSucc 1576162233883581871,
    Int.ofNat 1508911070180710977, Int.negSucc 921870643061676699, Int.ofNat 337029269047353726, Int.negSucc 25121141246382412, Int.negSucc 42563719946721252, Int.ofNat 15308551828373018, Int.ofNat 6816247472427567, Int.negSucc 6863950404302709,
    Int.ofNat 1086324545275262, Int.ofNat 1100118272663313, Int.negSucc 686213113198132, Int.ofNat 99080903782513, Int.ofNat 110121037092029, Int.negSucc 114282854484980, Int.ofNat 29134901287839, Int.ofNat 34413486675607,
    Int.negSucc 29582554483263, Int.negSucc 3707556132216, Int.ofNat 12937766984289, Int.negSucc 2957279985372, Int.negSucc 3956533494799, Int.ofNat 4697831021383, Int.ofNat 1417366435038, Int.negSucc 2324487917053,
    Int.ofNat 1538829183236, Int.ofNat 567079160361, Int.negSucc 2468149553938, Int.negSucc 406033039860, Int.ofNat 159938973858, Int.negSucc 975488391555, Int.ofNat 651592326203, Int.ofNat 1428436125759,
    Int.negSucc 60633164740, Int.ofNat 13730916530, Int.ofNat 769664148753, Int.negSucc 511288608579, Int.negSucc 1615667841559, Int.negSucc 443469820363, Int.ofNat 1045317266218, Int.ofNat 952187514238,
    Int.negSucc 34841617793, Int.negSucc 524496272295, Int.negSucc 293437984435, Int.ofNat 39334248116, Int.ofNat 129613821024, Int.ofNat 66542783860, Int.ofNat 257470325, Int.negSucc 17633671559,
    Int.negSucc 9834843936, Int.negSucc 1730238586, Int.ofNat 1177932794, Int.ofNat 999401356, Int.ofNat 343768502, Int.ofNat 25907196, Int.negSucc 48442066, Int.negSucc 34082778,
    Int.negSucc 15042083, Int.negSucc 5005422, Int.negSucc 1363823, Int.negSucc 315903, Int.negSucc 61839, Int.negSucc 10696, Int.negSucc 1558, Int.negSucc 205,
    Int.negSucc 22, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1168470519952097362, Int.negSucc 2086818299422070865, Int.ofNat 1377616785539458373, Int.negSucc 349483451435574320, Int.negSucc 737293369051722253, Int.ofNat 1546314508153294804, Int.negSucc 1812968026121254114, Int.ofNat 1515418444970792852,
    Int.negSucc 905073433571784023, Int.ofNat 333013234399719271, Int.negSucc 14887793422721029, Int.negSucc 59014380946409562, Int.ofNat 23867315039329427, Int.ofNat 9267389571498174, Int.negSucc 12103736486427532, Int.ofNat 3105215008163542,
    Int.ofNat 1663092049356515, Int.negSucc 1426010447600990, Int.ofNat 307525242373876, Int.ofNat 122187970455960, Int.negSucc 168044937980298, Int.ofNat 95956784196517, Int.ofNat 10423570053065, Int.negSucc 56693608602700,
    Int.ofNat 21785795138990, Int.ofNat 14115901816103, Int.negSucc 14975982198205, Int.ofNat 1502802677346, Int.ofNat 6024496523050, Int.negSucc 1855123211237, Int.negSucc 384132349121, Int.ofNat 2017860475551,
    Int.ofNat 169996293875, Int.negSucc 1754011119692, Int.negSucc 790005978391, Int.ofNat 281689224458, Int.negSucc 992509201021, Int.negSucc 733638799494, Int.ofNat 1458942315521, Int.ofNat 1084605794690,
    Int.negSucc 378390023764, Int.ofNat 278994179861, Int.ofNat 651216064934, Int.negSucc 830378326675, Int.negSucc 1531978688640, Int.negSucc 151864796410, Int.ofNat 1186299083311, Int.ofNat 824729691178,
    Int.negSucc 205977680387, Int.negSucc 532708223526, Int.negSucc 230123173082, Int.ofNat 76350549485, Int.ofNat 132393739343, Int.ofNat 52101320595, Int.negSucc 7446013164, Int.negSucc 17707815432,
    Int.negSucc 8551219189, Int.negSucc 657552239, Int.ofNat 1359200380, Int.ofNat 897676873, Int.ofNat 272236893, Int.negSucc 10133796, Int.negSucc 49966508, Int.negSucc 31502990,
    Int.negSucc 12644939, Int.negSucc 3982738, Int.negSucc 1036512, Int.negSucc 224924, Int.negSucc 42752, Int.negSucc 6783, Int.negSucc 969, Int.negSucc 113,
    Int.negSucc 12, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 591106801623892906, Int.negSucc 1261566694802519986, Int.ofNat 1461792679670205702, Int.negSucc 1677392178761229342, Int.ofNat 1766666690520891769, Int.negSucc 1615986989116854248, Int.ofNat 1216863442807725452, Int.negSucc 694922134591424018,
    Int.ofNat 242194938693731548, Int.ofNat 9463696278524248, Int.negSucc 64562636665360970, Int.ofNat 24721547740745793, Int.ofNat 13107179887616851, Int.negSucc 17411498333692891, Int.ofNat 5454096933254308, Int.ofNat 2317149975141326,
    Int.negSucc 2541160706914688, Int.ofNat 660920616896552, Int.ofNat 168820193546781, Int.negSucc 223263937401798, Int.ofNat 155422764985402, Int.negSucc 49992498723030, Int.negSucc 56125913309589, Int.ofNat 59345054796032,
    Int.negSucc 2037215955401, Int.negSucc 26277987213981, Int.ofNat 12206408304056, Int.ofNat 6301049843632, Int.negSucc 7539626203032, Int.ofNat 3020840954781, Int.ofNat 3576578705438, Int.negSucc 2911035258509,
    Int.ofNat 206437812506, Int.ofNat 728791202135, Int.negSucc 1987974215510, Int.negSucc 676725852996, Int.ofNat 17549094935, Int.negSucc 182646680424, Int.ofNat 1072943931244, Int.ofNat 905482172882,
    Int.negSucc 233481603907, Int.ofNat 271053762976, Int.ofNat 467575133490, Int.negSucc 1056518597332, Int.negSucc 1445803354020, Int.ofNat 223487851131, Int.ofNat 1275474941599, Int.ofNat 619785377026,
    Int.negSucc 341981007218, Int.negSucc 527747186106, Int.negSucc 160001134580, Int.ofNat 117743435251, Int.ofNat 123590886380, Int.ofNat 37439030965, Int.negSucc 13663433505, Int.negSucc 17896162718,
    Int.negSucc 6427850202, Int.ofNat 164330627, Int.ofNat 1454920402, Int.ofNat 802421495, Int.ofNat 174069303, Int.negSucc 30080583, Int.negSucc 52371396, Int.negSucc 27457156,
    Int.negSucc 10334674, Int.negSucc 3060493, Int.negSucc 742391, Int.negSucc 155585, Int.negSucc 26959, Int.negSucc 4191, Int.negSucc 526, Int.negSucc 61,
    Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 753356109412227712, Int.ofNat 1491063372484718669, Int.negSucc 1431219433592712606, Int.ofNat 1296963021765799937, Int.negSucc 1064250995743010498, Int.ofNat 744697588111649659, Int.negSucc 400229312229338585, Int.ofNat 121071970251889307,
    Int.ofNat 28263159865019362, Int.negSucc 52320224737989766, Int.ofNat 14511703844752840, Int.ofNat 18166448230936437, Int.negSucc 20546242610727470, Int.ofNat 6664317144003880, Int.ofNat 3176319937138476, Int.negSucc 3827222968904260,
    Int.ofNat 1112875038119755, Int.ofNat 288133304411224, Int.negSucc 325975565777096, Int.ofNat 185066055069763, Int.negSucc 113835823862194, Int.negSucc 14307273351207, Int.ofNat 90906396821203, Int.negSucc 46113206442095,
    Int.negSucc 22634728469794, Int.ofNat 29388306577908, Int.negSucc 2806296965610, Int.negSucc 9484922017569, Int.ofNat 6885375858393, Int.ofNat 2595121168756, Int.negSucc 3822829749685, Int.ofNat 1369874101583,
    Int.ofNat 1802357290728, Int.negSucc 3071098285310, Int.negSucc 1208849501384, Int.ofNat 1239432632151, Int.negSucc 953737405323, Int.negSucc 493111644748, Int.ofNat 1888330737713, Int.ofNat 700973712955,
    Int.negSucc 613133721525, Int.ofNat 495081052273, Int.ofNat 278253514735, Int.negSucc 1371331311722, Int.negSucc 1169451832253, Int.ofNat 571386322373, Int.ofNat 1280441684288, Int.ofNat 413521297079,
    Int.negSucc 492427925708, Int.negSucc 486104586912, Int.negSucc 73920706783, Int.ofNat 141311272090, Int.ofNat 113677259668, Int.ofNat 21154060592, Int.negSucc 19774162632, Int.negSucc 15936042042,
    Int.negSucc 4720908542, Int.ofNat 984373520, Int.ofNat 1493376091, Int.ofNat 628204205, Int.ofNat 110258864, Int.negSucc 55224100, Int.negSucc 48933748, Int.negSucc 23530309,
    Int.negSucc 8096736, Int.negSucc 2223297, Int.negSucc 516400, Int.negSucc 98105, Int.negSucc 16608, Int.negSucc 2253, Int.negSucc 281, Int.negSucc 27,
    Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 367442115887268275, Int.negSucc 707179532818291291, Int.ofNat 624886281997044110, Int.negSucc 493447902211478189, Int.ofNat 329559570944685544, Int.negSucc 164676500205893645, Int.ofNat 37617187206324527, Int.ofNat 24787349279919287,
    Int.negSucc 26047478529181351, Int.negSucc 1519923831961047, Int.ofNat 21502844832105545, Int.negSucc 19408669463324599, Int.ofNat 5479625701350305, Int.ofNat 4263263568581040, Int.negSucc 4816418789135812, Int.ofNat 1460517110334391,
    Int.ofNat 471335359679838, Int.negSucc 484641873320353, Int.ofNat 181822580138736, Int.negSucc 137584933982260, Int.ofNat 56951612245941, Int.ofNat 85955160173392, Int.negSucc 102180102557852, Int.ofNat 5521170758127,
    Int.ofNat 47181962660462, Int.negSucc 24179275659281, Int.negSucc 7111576647881, Int.ofNat 14269405648107, Int.negSucc 3649137437261, Int.negSucc 2382390477623, Int.ofNat 4268472863114, Int.negSucc 918498279911,
    Int.negSucc 2117658257766, Int.ofNat 36926022366, Int.negSucc 248932303164, Int.negSucc 902117096124, Int.negSucc 544021283492, Int.ofNat 965969332449, Int.ofNat 1398466361533, Int.ofNat 22673656770,
    Int.negSucc 245268150110, Int.ofNat 547431412979, Int.negSucc 129297293913, Int.negSucc 1476380454623, Int.negSucc 870191169260, Int.ofNat 927627187534, Int.ofNat 1228053263029, Int.ofNat 124351431190,
    Int.negSucc 580897857112, Int.negSucc 413924707128, Int.ofNat 1480776340, Int.ofNat 165447100115, Int.ofNat 92969877438, Int.ofNat 4648226233, Int.negSucc 22223220470, Int.negSucc 14389082042,
    Int.negSucc 2480460051, Int.ofNat 1569956824, Int.ofNat 1355790021, Int.ofNat 504894107, Int.ofNat 23955346, Int.negSucc 62359858, Int.negSucc 45782047, Int.negSucc 19015200,
    Int.negSucc 6028792, Int.negSucc 1563936, Int.negSucc 327553, Int.negSucc 60512, Int.negSucc 8879, Int.negSucc 1194, Int.negSucc 121, Int.negSucc 12,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 102897609009402548, Int.ofNat 192620386619017187, Int.negSucc 155927910681965132, Int.ofNat 104258941353064383, Int.negSucc 51047419608313070, Int.ofNat 11211988418418594, Int.ofNat 5425331367073968, Int.negSucc 503273748067255,
    Int.negSucc 12908852481661978, Int.ofNat 19578659614284995, Int.negSucc 13802888537047556, Int.ofNat 2201788668907528, Int.ofNat 5169096778488567, Int.negSucc 4992746049262390, Int.ofNat 1451144357485924, Int.ofNat 666408125503349,
    Int.negSucc 636690370664480, Int.ofNat 162584092282321, Int.negSucc 118475335814947, Int.ofNat 134787703470588, Int.ofNat 32666402441425, Int.negSucc 146924888145540, Int.ofNat 64770538873120, Int.ofNat 45881872151581,
    Int.negSucc 52665929586537, Int.ofNat 4231118560210, Int.ofNat 20752129388831, Int.negSucc 11222290338808, Int.negSucc 748556609165, Int.ofNat 7662686642841, Int.negSucc 4272876635374, Int.negSucc 1535234565021,
    Int.ofNat 2908943857609, Int.negSucc 2624796505127, Int.negSucc 1840811289255, Int.ofNat 1425824173788, Int.negSucc 191312440623, Int.ofNat 67519163778, Int.ofNat 1567534337879, Int.ofNat 181895275593,
    Int.negSucc 466330814948, Int.ofNat 522025589540, Int.negSucc 380924686002, Int.negSucc 1613931600805, Int.negSucc 395683875161, Int.ofNat 1219966734477, Int.ofNat 1024743435713, Int.negSucc 121017142660,
    Int.negSucc 646628840035, Int.negSucc 319156328566, Int.ofNat 88988730630, Int.ofNat 164656864362, Int.ofNat 70185390799, Int.negSucc 8872371208, Int.negSucc 24744761885, Int.negSucc 10774387166,
    Int.negSucc 767752804, Int.ofNat 1896557267, Int.ofNat 1243369014, Int.ofNat 305817578, Int.negSucc 18126331, Int.negSucc 71409944, Int.negSucc 38902206, Int.negSucc 14728726,
    Int.negSucc 4317414, Int.negSucc 1004737, Int.negSucc 203151, Int.negSucc 32319, Int.negSucc 4689, Int.negSucc 507, Int.negSucc 52, Int.negSucc 4,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 22117087516477954, Int.negSucc 40832976670552126, Int.ofNat 31958795902959374, Int.negSucc 21130283966152090, Int.ofNat 12675239589554726, Int.negSucc 9528295111162699, Int.ofNat 11226851718544393, Int.negSucc 13778491883174374,
    Int.ofNat 12539081735398946, Int.negSucc 6324405205284652, Int.negSucc 1240925619470622, Int.ofNat 5215073403137026, Int.negSucc 4183832527527846, Int.ofNat 1048340830127170, Int.ofNat 773811279019982, Int.negSucc 677417431793419,
    Int.ofNat 136635061023566, Int.negSucc 92752989217439, Int.ofNat 200266682977003, Int.negSucc 45467359778052, Int.negSucc 169619626149406, Int.ofNat 144522960227622, Int.ofNat 16649678224572, Int.negSucc 83746805553654,
    Int.ofNat 33358252906860, Int.ofNat 19732829662313, Int.negSucc 20955452440332, Int.ofNat 4932727071943, Int.ofNat 7045019390007, Int.negSucc 5845134797034, Int.ofNat 447315056951, Int.ofNat 3015301461412,
    Int.negSucc 3380884671899, Int.negSucc 1976122574179, Int.ofNat 1930158023597, Int.negSucc 444056499652, Int.negSucc 1235550597879, Int.ofNat 1848416573689, Int.ofNat 1444714708872, Int.negSucc 840565626292,
    Int.negSucc 85472660339, Int.ofNat 590587343851, Int.negSucc 910235029470, Int.negSucc 1463263128471, Int.ofNat 96824344387, Int.ofNat 1390247099735, Int.ofNat 790309623197, Int.negSucc 410436107236,
    Int.negSucc 638526458881, Int.negSucc 186162692709, Int.ofNat 144028230547, Int.ofNat 159523172098, Int.ofNat 42868416891, Int.negSucc 22238412073, Int.negSucc 22399237197, Int.negSucc 7909136359,
    Int.ofNat 891430927, Int.ofNat 2097232727, Int.ofNat 928251402, Int.ofNat 191725203, Int.negSucc 71158489, Int.negSucc 66485490, Int.negSucc 32097783, Int.negSucc 10830292,
    Int.negSucc 2832329, Int.negSucc 629507, Int.negSucc 108934, Int.negSucc 17072, Int.negSucc 1973, Int.negSucc 215, Int.negSucc 15, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8198730021663734, Int.ofNat 15734687977096396, Int.negSucc 14057653462149721, Int.ofNat 12110129008821570, Int.negSucc 10518970890737604, Int.ofNat 9262967293336225, Int.negSucc 7562169054312627, Int.ofNat 4581044044201282,
    Int.negSucc 512095171610178, Int.negSucc 3036484546633704, Int.ofNat 4230376225317011, Int.negSucc 2823919926596559, Int.ofNat 536060024404520, Int.ofNat 701300598212717, Int.negSucc 575495139664847, Int.ofNat 133563874294845,
    Int.negSucc 121630130839629, Int.ofNat 261092152950105, Int.negSucc 113880202147364, Int.negSucc 176913182289396, Int.ofNat 223530598710305, Int.negSucc 33300493704466, Int.negSucc 107754304369395, Int.ofNat 76016596774828,
    Int.ofNat 10159582183407, Int.negSucc 35500193371270, Int.ofNat 16597948695801, Int.ofNat 4595811094534, Int.negSucc 8543926794632, Int.ofNat 5556415306083, Int.ofNat 276831820239, Int.negSucc 4324966838239,
    Int.ofNat 1043792904036, Int.ofNat 109196144975, Int.negSucc 1585965946258, Int.ofNat 89933214909, Int.ofNat 1054543876726, Int.ofNat 1082054763452, Int.ofNat 360458837006, Int.negSucc 351975631502,
    Int.ofNat 101159317474, Int.ofNat 166058086230, Int.negSucc 1143293109835, Int.negSucc 1233714491902, Int.ofNat 641488124223, Int.ofNat 1461240868766, Int.ofNat 388891666882, Int.negSucc 600898226698,
    Int.negSucc 567360666510, Int.negSucc 65243328504, Int.ofNat 199442164477, Int.ofNat 131699153363, Int.ofNat 14145385405, Int.negSucc 27996530204, Int.negSucc 20550792126, Int.negSucc 3952160390,
    Int.ofNat 2065740083, Int.ofNat 1874222652, Int.ofNat 728425158, Int.ofNat 31683041, Int.negSucc 84191948, Int.negSucc 61166773, Int.negSucc 24527189, Int.negSucc 7331098,
    Int.negSucc 1802170, Int.negSucc 340745, Int.negSucc 57751, Int.negSucc 7149, Int.negSucc 832, Int.negSucc 62, Int.negSucc 5, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3111126489148388, Int.negSucc 5961446517379928, Int.ofNat 5237703251670799, Int.negSucc 4167157760459813, Int.ofNat 2842021358505424, Int.negSucc 1279950987981413, Int.negSucc 456909537503027, Int.ofNat 2077873201908854,
    Int.negSucc 3020702382988348, Int.ofNat 2809002824705812, Int.negSucc 1582356153135809, Int.ofNat 182482431615368, Int.ofNat 528619297507796, Int.negSucc 464423960042644, Int.ofNat 221476850504286, Int.negSucc 237111387991068,
    Int.ofNat 313167049600865, Int.negSucc 126909694252145, Int.negSucc 202929094730593, Int.ofNat 293870356431506, Int.negSucc 88739662687595, Int.negSucc 120010419443210, Int.ofNat 122977300644731, Int.negSucc 10704200690607,
    Int.negSucc 48430079462679, Int.ofNat 31511542274400, Int.ofNat 2418979849965, Int.negSucc 12090807004832, Int.ofNat 9684066281660, Int.negSucc 1676515526765, Int.negSucc 5601004556031, Int.ofNat 4398011269327,
    Int.negSucc 1361247056952, Int.negSucc 3730418826489, Int.ofNat 2341026162268, Int.ofNat 893078673272, Int.negSucc 1030149027065, Int.ofNat 1582812024996, Int.ofNat 911072312143, Int.negSucc 1014905024063,
    Int.ofNat 116834744021, Int.ofNat 98467548905, Int.negSucc 1481287164953, Int.negSucc 745062729910, Int.ofNat 1134921661255, Int.ofNat 1279096142114, Int.ofNat 32058091529, Int.negSucc 752790836651,
    Int.negSucc 446838603544, Int.ofNat 81164537824, Int.ofNat 208179849614, Int.ofNat 97329133525, Int.negSucc 8802078998, Int.negSucc 33369838113, Int.negSucc 14598062653, Int.negSucc 977588560,
    Int.ofNat 2610981452, Int.ofNat 1706946964, Int.ofNat 378568951, Int.negSucc 36144602, Int.negSucc 97500492, Int.negSucc 49517575, Int.negSucc 17378120, Int.negSucc 4767092,
    Int.negSucc 990727, Int.negSucc 181953, Int.negSucc 24164, Int.negSucc 3002, Int.negSucc 236, Int.negSucc 18, Int.negSucc 1, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 148647006601836, Int.negSucc 406381683125440, Int.ofNat 712710633681340, Int.negSucc 1152675472720123, Int.ofNat 1639832647642719, Int.negSucc 2059548358117251, Int.ofNat 2269573472027460, Int.negSucc 2119732746736504,
    Int.ofNat 1549064619249917, Int.negSucc 702323607953808, Int.negSucc 78478595830213, Int.ofNat 481350531073159, Int.negSucc 500366221010606, Int.ofNat 397096994676640, Int.negSucc 363507047842438, Int.ofNat 293521425428394,
    Int.negSucc 39769329446696, Int.negSucc 274270429263509, Int.ofNat 344134219957863, Int.negSucc 117926055207392, Int.negSucc 135645950964543, Int.ofNat 170378783777746, Int.negSucc 40177762972817, Int.negSucc 56596357531521,
    Int.ofNat 51024184302846, Int.negSucc 4513066337817, Int.negSucc 13965274550363, Int.ofNat 11832924221506, Int.negSucc 3567216348140, Int.negSucc 3759935277228, Int.ofNat 4902281260442, Int.negSucc 2713264716371,
    Int.negSucc 3585018588693, Int.ofNat 2720069656694, Int.ofNat 577820197848, Int.negSucc 1870178284575, Int.ofNat 1654111152007, Int.ofNat 2044357820507, Int.negSucc 1008559562353, Int.negSucc 670951774933,
    Int.ofNat 634917372366, Int.negSucc 568055170225, Int.negSucc 1487084701676, Int.negSucc 131810996442, Int.ofNat 1457443178700, Int.ofNat 1016926245448, Int.negSucc 409380238927, Int.negSucc 777672742830,
    Int.negSucc 250389553386, Int.ofNat 171800785979, Int.ofNat 204454685974, Int.ofNat 54924464313, Int.negSucc 31076645593, Int.negSucc 29417227371, Int.negSucc 9830435956, Int.ofNat 1640589144,
    Int.ofNat 2921694980, Int.ofNat 1144984270, Int.ofNat 198808065, Int.negSucc 114128390, Int.negSucc 86844671, Int.negSucc 37528768, Int.negSucc 11639917, Int.negSucc 2680635,
    Int.negSucc 534971, Int.negSucc 76369, Int.negSucc 10133, Int.negSucc 840, Int.negSucc 67, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 874410374866739, Int.ofNat 1750610199753626, Int.negSucc 1744144306286123, Int.ofNat 1700929419553947, Int.negSucc 1580517823827338, Int.ofNat 1345162914582292, Int.negSucc 975431487884865, Int.ofNat 493699217303596,
    Int.ofNat 15311121551834, Int.negSucc 425044602208469, Int.ofNat 628762277811594, Int.negSucc 627439829933127, Int.ofNat 508172260746540, Int.negSucc 351315597713977, Int.ofNat 137546068675581, Int.ofNat 138496911045828,
    Int.negSucc 361344270559341, Int.ofNat 344007978223610, Int.negSucc 89824164461131, Int.negSucc 167979037688242, Int.ofNat 206943066478884, Int.negSucc 61377690426183, Int.negSucc 66476381996895, Int.ofNat 74522383341277,
    Int.negSucc 15989120987149, Int.negSucc 16889791509023, Int.ofNat 17046813613034, Int.negSucc 7051341117607, Int.negSucc 107438266529, Int.ofNat 4520653950714, Int.negSucc 6086441771211, Int.negSucc 364339868617,
    Int.ofNat 2345169930540, Int.negSucc 1911128081917, Int.negSucc 211157079761, Int.ofNat 1830785626028, Int.ofNat 870733394347, Int.ofNat 73140007922, Int.negSucc 311156176466, Int.negSucc 199326315598,
    Int.ofNat 107708334995, Int.negSucc 865178071064, Int.negSucc 1271189174640, Int.ofNat 556896743306, Int.ofNat 1623181280920, Int.ofNat 477074120145, Int.negSucc 700845185368, Int.negSucc 681578663188,
    Int.negSucc 72836551203, Int.ofNat 257022433360, Int.ofNat 161912761989, Int.ofNat 9411284971, Int.negSucc 38747670145, Int.negSucc 25790792445, Int.negSucc 3617963771, Int.ofNat 3385959514,
    Int.ofNat 2392973098, Int.ofNat 814979191, Int.negSucc 36896885, Int.negSucc 124337158, Int.negSucc 73103570, Int.negSucc 26169098, Int.negSucc 6753766, Int.negSucc 1470181,
    Int.negSucc 226165, Int.negSucc 32047, Int.negSucc 2801, Int.negSucc 236, Int.negSucc 8, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 285329476932198, Int.negSucc 542733919266540, Int.ofNat 456265893189477, Int.negSucc 312645191754118, Int.ofNat 113669694587216, Int.ofNat 123767318062500, Int.negSucc 372580683923893, Int.ofNat 583932016179455,
    Int.negSucc 709480849248372, Int.ofNat 708023420072984, Int.negSucc 584013554750857, Int.ofNat 370693918838637, Int.negSucc 123082082460616, Int.negSucc 125217899687651, Int.ofNat 321973908092515, Int.negSucc 392048086462504,
    Int.ofNat 265709429855957, Int.negSucc 3294800719000, Int.negSucc 209944521485978, Int.ofNat 217400642761672, Int.negSucc 59922910419233, Int.negSucc 79843518293581, Int.ofNat 93291783557438, Int.negSucc 24350440164858,
    Int.negSucc 22339958771418, Int.ofNat 24846042135450, Int.negSucc 9330212610065, Int.ofNat 383301229436, Int.ofNat 4879303394962, Int.negSucc 9029798432081, Int.ofNat 2596225138603, Int.ofNat 2832713791004,
    Int.negSucc 5250264756316, Int.ofNat 1544664698225, Int.ofNat 3011054172938, Int.negSucc 1605229890727, Int.ofNat 685203505907, Int.ofNat 1587874328242, Int.negSucc 1223103850372, Int.negSucc 502460238124,
    Int.ofNat 340775081891, Int.negSucc 1242284795014, Int.negSucc 799183496040, Int.ofNat 1212352353913, Int.ofNat 1401024360574, Int.negSucc 12326783902, Int.negSucc 907661532441, Int.negSucc 507395264012,
    Int.ofNat 142298947316, Int.ofNat 263635377903, Int.ofNat 104649615476, Int.negSucc 22911276212, Int.negSucc 44542478987, Int.negSucc 15861261581, Int.ofNat 888585318, Int.ofNat 3745550727,
    Int.ofNat 2016284146, Int.ofNat 281877760, Int.negSucc 116582498, Int.negSucc 125971253, Int.negSucc 53902885, Int.negSucc 15843942, Int.negSucc 3781309, Int.negSucc 628838,
    Int.negSucc 95196, Int.negSucc 8772, Int.negSucc 775, Int.negSucc 27, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 264464543729926, Int.negSucc 540832473453795, Int.ofNat 571309024945417, Int.negSucc 615171928923000, Int.ofNat 656023034604205, Int.negSucc 678326350464945, Int.ofNat 657691519779455, Int.negSucc 579636125303968,
    Int.ofNat 433091379416174, Int.negSucc 233630247137401, Int.ofNat 7621401339823, Int.ofNat 196787879224057, Int.negSucc 341086844087992, Int.ofNat 382486538405750, Int.negSucc 302493918874404, Int.ofNat 109617425158873,
    Int.ofNat 111757130308938, Int.negSucc 239056174653638, Int.ofNat 193562713329910, Int.negSucc 32829270850536, Int.negSucc 94477271328247, Int.ofNat 101975742428335, Int.negSucc 27084604871985, Int.negSucc 26620941505806,
    Int.ofNat 30103825772575, Int.negSucc 9693013064160, Int.negSucc 1097853807856, Int.ofNat 3904895444791, Int.negSucc 8097539661606, Int.ofNat 4141248545952, Int.ofNat 1824960561979, Int.negSucc 6311033064862,
    Int.ofNat 2206476845230, Int.ofNat 3299998187092, Int.negSucc 2591488716792, Int.ofNat 691185927420, Int.ofNat 2863336209149, Int.negSucc 1211962004774, Int.negSucc 1443038746525, Int.ofNat 718432461121,
    Int.negSucc 321332464665, Int.negSucc 1441634821825, Int.negSucc 30008505290, Int.ofNat 1617329009257, Int.ofNat 1032791670138, Int.negSucc 603619350634, Int.negSucc 917909749370, Int.negSucc 206509448307,
    Int.ofNat 259393593021, Int.ofNat 239309303684, Int.ofNat 41545068289, Int.negSucc 51866195849, Int.negSucc 35161435771, Int.negSucc 7894912275, Int.ofNat 3916869731, Int.ofNat 3808582927,
    Int.ofNat 1065358371, Int.ofNat 44917352, Int.negSucc 183914750, Int.negSucc 100782016, Int.negSucc 34578790, Int.negSucc 9110958, Int.negSucc 1644442, Int.negSucc 266123,
    Int.negSucc 25847, Int.negSucc 2396, Int.negSucc 86, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 222150419906601, Int.ofNat 435586102610428, Int.negSucc 413203900813710, Int.ofNat 368955573425127, Int.negSucc 303946538627420, Int.ofNat 209930100871448, Int.negSucc 93508834747947, Int.negSucc 43276431905129,
    Int.ofNat 177734302349992, Int.negSucc 291886891198724, Int.ofNat 352430009883573, Int.negSucc 344593808412632, Int.ofNat 255579754928346, Int.negSucc 106038721116985, Int.negSucc 67457057227157, Int.ofNat 196997037190165,
    Int.negSucc 222668663563428, Int.ofNat 130854609960814, Int.ofNat 15397915005469, Int.negSucc 108511620170915, Int.ofNat 99279031603346, Int.negSucc 23467179337266, Int.negSucc 30093728472507, Int.ofNat 33431974171259,
    Int.negSucc 11213238857641, Int.negSucc 648484594328, Int.ofNat 2025880871810, Int.negSucc 6010063278729, Int.ofNat 6339909364908, Int.negSucc 2355360612998, Int.negSucc 5420251614154, Int.ofNat 4000215910357,
    Int.ofNat 991326358348, Int.negSucc 2003638217494, Int.ofNat 1773721876101, Int.ofNat 1789911520911, Int.negSucc 749352588369, Int.negSucc 835476932199, Int.negSucc 23000717464, Int.ofNat 43289270490,
    Int.negSucc 842135084586, Int.negSucc 1058479763593, Int.ofNat 803657527310, Int.ofNat 1743747091848, Int.ofNat 273791356951, Int.negSucc 954741102212, Int.negSucc 707289182542, Int.ofNat 40454382174,
    Int.ofNat 344953055886, Int.ofNat 163726003382, Int.negSucc 23542082255, Int.negSucc 54733628384, Int.negSucc 25968332306, Int.ofNat 345166035, Int.ofNat 5600356183, Int.ofNat 2540549410,
    Int.ofNat 561081595, Int.negSucc 200527326, Int.negSucc 167979560, Int.negSucc 70063355, Int.negSucc 20577989, Int.negSucc 4050910, Int.negSucc 701385, Int.negSucc 71786,
    Int.negSucc 6966, Int.negSucc 255, Int.negSucc 6, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 55765050925778, Int.ofNat 117152727853872, Int.negSucc 139351813701653, Int.ofNat 170284270999586, Int.negSucc 212074280598449, Int.ofNat 252619483083626, Int.negSucc 288790672439377, Int.ofNat 303748371740853,
    Int.negSucc 291689719875737, Int.ofNat 239372002045706, Int.negSucc 151440699248922, Int.ofNat 35050218029001, Int.ofNat 82334146682303, Int.negSucc 170725875722359, Int.ofNat 197123247958639, Int.negSucc 147814799775149,
    Int.ofNat 43287483130375, Int.ofNat 63942363436778, Int.negSucc 110336642233559, Int.ofNat 80678103688773, Int.negSucc 10080620407634, Int.negSucc 34862513015550, Int.ofNat 35621330866491, Int.negSucc 12486451742248,
    Int.negSucc 291415520347, Int.ofNat 2301657758329, Int.negSucc 6420170741180, Int.ofNat 8688751838350, Int.negSucc 6248278520769, Int.negSucc 5080477507689, Int.ofNat 7609301405853, Int.negSucc 2256286368461,
    Int.negSucc 2230765606228, Int.ofNat 4364065212618, Int.negSucc 287681823818, Int.negSucc 1161168732860, Int.ofNat 1437463707572, Int.negSucc 761622343453, Int.negSucc 1021334704476, Int.ofNat 272595955277,
    Int.negSucc 933519042185, Int.negSucc 512834345137, Int.ofNat 1497904875724, Int.ofNat 1309236959586, Int.negSucc 371876058401, Int.negSucc 1094775315825, Int.negSucc 417760369397, Int.ofNat 308985244069,
    Int.ofNat 313420999053, Int.ofNat 65367610149, Int.negSucc 57417567031, Int.negSucc 52770639492, Int.negSucc 10556966661, Int.ofNat 5677772169, Int.ofNat 4732184056, Int.ofNat 1725869178,
    Int.negSucc 65560841, Int.negSucc 239909197, Int.negSucc 131285817, Int.negSucc 43576476, Int.negSucc 9413837, Int.negSucc 1745632, Int.negSucc 188228, Int.negSucc 19102,
    Int.negSucc 718, Int.negSucc 19, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 116843508796766, Int.negSucc 233809236960872, Int.ofNat 228665406116484, Int.negSucc 221300527937963, Int.ofNat 204105753055245, Int.negSucc 178671794812084, Int.ofNat 137586440028544, Int.negSucc 84536238914855,
    Int.ofNat 17660483287183, Int.ofNat 51725424219188, Int.negSucc 115267567440038, Int.ofNat 154749810897481, Int.negSucc 159190437781931, Int.ofNat 121244282587073, Int.negSucc 49962539671804, Int.negSucc 29607368549447,
    Int.ofNat 85725713693414, Int.negSucc 89975599046226, Int.ofNat 49982628535705, Int.ofNat 7022326910900, Int.negSucc 35994505280658, Int.ofNat 32244793258254, Int.negSucc 10473168346432, Int.negSucc 1678510728991,
    Int.ofNat 3345862629927, Int.negSucc 7121485275732, Int.ofNat 8952913995275, Int.negSucc 7119625881235, Int.negSucc 4931754454674, Int.ofNat 9891053600167, Int.negSucc 4190343724877, Int.negSucc 3439916589493,
    Int.ofNat 6473068769628, Int.negSucc 1074075062692, Int.negSucc 2138107204873, Int.ofNat 3288580468805, Int.negSucc 650421371049, Int.negSucc 2515281975718, Int.ofNat 744461396471, Int.ofNat 83342070707,
    Int.negSucc 1326815413573, Int.ofNat 378403550193, Int.ofNat 1828143513863, Int.ofNat 693662883355, Int.negSucc 1036701077113, Int.negSucc 968715795771, Int.ofNat 31437843003, Int.ofNat 406424869727,
    Int.ofNat 220540958575, Int.negSucc 16982449842, Int.negSucc 79770809732, Int.negSucc 31904919876, Int.ofNat 829963367, Int.ofNat 7088329038, Int.ofNat 3849872589, Int.ofNat 426760189,
    Int.negSucc 262430398, Int.negSucc 225919544, Int.negSucc 86495986, Int.negSucc 20664928, Int.negSucc 4108861, Int.negSucc 466637, Int.negSucc 49471, Int.negSucc 1902,
    Int.negSucc 53, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10363496417564, Int.ofNat 16086796469647, Int.negSucc 7595157158318, Int.negSucc 9848867043494, Int.ofNat 30387662520328, Int.negSucc 57574451439956, Int.ofNat 84028868191492, Int.negSucc 109956530722519,
    Int.ofNat 126152441499163, Int.negSucc 129840518315649, Int.ofNat 114180180199831, Int.negSucc 79309144233024, Int.ofNat 30104848363255, Int.ofNat 23535326744277, Int.negSucc 62884711222693, Int.ofNat 78101072394172,
    Int.negSucc 58804346566585, Int.ofNat 22262272592590, Int.ofNat 16571316496270, Int.negSucc 31146210615632, Int.ofNat 25110413517957, Int.negSucc 8922121820843, Int.negSucc 697251731512, Int.ofNat 2332800048787,
    Int.negSucc 6575134495499, Int.ofNat 8967537056529, Int.negSucc 7695222783976, Int.negSucc 3425680323191, Int.ofNat 9508577854440, Int.negSucc 5671684228198, Int.negSucc 3008900774388, Int.ofNat 6826658504913,
    Int.negSucc 1031884078082, Int.negSucc 1995790316172, Int.ofNat 3222637347536, Int.negSucc 421032569285, Int.negSucc 2597880193115, Int.ofNat 369928334617, Int.ofNat 615183341531, Int.negSucc 1096519327721,
    Int.negSucc 708671174271, Int.ofNat 1414957517301, Int.ofNat 1666380381335, Int.negSucc 373025828439, Int.negSucc 1300341078695, Int.negSucc 487105671818, Int.ofNat 322646304633, Int.ofNat 405437149691,
    Int.ofNat 91754015343, Int.negSucc 87340120216, Int.negSucc 63292118807, Int.negSucc 13375545859, Int.ofNat 7993544203, Int.ofNat 7050988531, Int.ofNat 1592027672, Int.negSucc 110669061,
    Int.negSucc 352451984, Int.negSucc 160786799, Int.negSucc 42902622, Int.negSucc 9159296, Int.negSucc 1095217, Int.negSucc 121166, Int.negSucc 4766, Int.negSucc 135,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 50603409942275, Int.ofNat 101297582248055, Int.negSucc 103118199579359, Int.ofNat 104200762723030, Int.negSucc 104731485984377, Int.ofNat 101891947807616, Int.negSucc 94410233784939, Int.ofNat 80470594622010,
    Int.negSucc 58505146812403, Int.ofNat 30546358743288, Int.ofNat 2804791162200, Int.negSucc 33089267548946, Int.ofNat 57427863615229, Int.negSucc 64497577893223, Int.ofNat 56676527028860, Int.negSucc 31077378953424,
    Int.ofNat 3037222980038, Int.ofNat 20957954086910, Int.negSucc 27707487063622, Int.ofNat 22378452162296, Int.negSucc 10916059716461, Int.ofNat 2290360381916, Int.ofNat 2651032196398, Int.negSucc 8978027354592,
    Int.ofNat 11650686192048, Int.negSucc 9614290614753, Int.negSucc 2640197184410, Int.ofNat 9856679407656, Int.negSucc 8273817897082, Int.negSucc 558362626333, Int.ofNat 7011590763436, Int.negSucc 2545398538081,
    Int.negSucc 395372806209, Int.ofNat 2504079105602, Int.negSucc 1318361907937, Int.negSucc 921541797222, Int.ofNat 108901577883, Int.negSucc 397375846871, Int.negSucc 292770064507, Int.negSucc 738689194185,
    Int.ofNat 320620476594, Int.ofNat 1861475255068, Int.ofNat 690398333512, Int.negSucc 1085882458950, Int.negSucc 1084991603871, Int.negSucc 32918919051, Int.ofNat 532379694032, Int.ofNat 273896005867,
    Int.negSucc 46682931824, Int.negSucc 96799781954, Int.negSucc 41118173420, Int.ofNat 4369230720, Int.ofNat 10882421781, Int.ofNat 3821468808, Int.ofNat 448502911, Int.negSucc 485723796,
    Int.negSucc 279423050, Int.negSucc 84335650, Int.negSucc 19361020, Int.negSucc 2436498, Int.negSucc 281006, Int.negSucc 11308, Int.negSucc 327, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22832804550621, Int.negSucc 44242762273671, Int.ofNat 40637181272902, Int.negSucc 33884000162592, Int.ofNat 24778294674169, Int.negSucc 12133153386987, Int.negSucc 2199436538531, Int.ofNat 19098316872440,
    Int.negSucc 34554215205305, Int.ofNat 48824295027540, Int.negSucc 55743496814102, Int.ofNat 56490182647076, Int.negSucc 45540195967840, Int.ofNat 28832847680954, Int.negSucc 5244548526093, Int.negSucc 13755010332805,
    Int.ofNat 27697852277406, Int.negSucc 28463063167082, Int.ofNat 22292646868110, Int.negSucc 10521420537414, Int.negSucc 311249545285, Int.ofNat 8398355928032, Int.negSucc 15373352723500, Int.ofNat 14199414186499,
    Int.negSucc 8711080811409, Int.negSucc 5665535274559, Int.ofNat 12950070170111, Int.negSucc 10314813908170, Int.ofNat 430238633388, Int.ofNat 8745127749122, Int.negSucc 5650116502741, Int.ofNat 836348113423,
    Int.ofNat 3362312294504, Int.negSucc 3133964460464, Int.ofNat 739702591573, Int.ofNat 773387956361, Int.negSucc 2400240108509, Int.ofNat 119043351154, Int.ofNat 436152558215, Int.negSucc 682729799859,
    Int.ofNat 1033681078176, Int.ofNat 1632619199837, Int.negSucc 225055382028, Int.negSucc 1474386410493, Int.negSucc 646800937557, Int.ofNat 485121472007, Int.ofNat 493538984811, Int.ofNat 70177486821,
    Int.negSucc 113916131897, Int.negSucc 83448096644, Int.negSucc 8307820842, Int.ofNat 13843602384, Int.ofNat 7466586293, Int.ofNat 1786006465, Int.negSucc 555543997, Int.negSucc 452619953,
    Int.negSucc 157139249, Int.negSucc 38853659, Int.negSucc 5143384, Int.negSucc 617801, Int.negSucc 25428, Int.negSucc 752, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16894044512012, Int.negSucc 33893138095523, Int.ofNat 36592858774758, Int.negSucc 39048490122447, Int.ofNat 43564224034727, Int.negSucc 46349679841943, Int.ofNat 49944313394689, Int.negSucc 49263727265878,
    Int.ofNat 47704414098460, Int.negSucc 39277430079389, Int.ofNat 29506913912977, Int.negSucc 12879902763560, Int.negSucc 1816990634403, Int.ofNat 18592518444335, Int.negSucc 27115257808045, Int.ofNat 31492551642361,
    Int.negSucc 25565905435533, Int.ofNat 15441324081596, Int.negSucc 2471007089885, Int.negSucc 9769279229727, Int.ofNat 15824759907184, Int.negSucc 19032812720954, Int.ofNat 11656797204127, Int.negSucc 2270863695020,
    Int.negSucc 10906133289329, Int.ofNat 15283198143383, Int.negSucc 9000253976655, Int.negSucc 2126381566416, Int.ofNat 10874064723176, Int.negSucc 7351370251043, Int.ofNat 285555053763, Int.ofNat 5663601605323,
    Int.negSucc 4284964363390, Int.ofNat 610332097472, Int.ofNat 1877722160218, Int.negSucc 3657376256327, Int.negSucc 237285141219, Int.ofNat 1794371964506, Int.negSucc 959148976179, Int.negSucc 299235615699,
    Int.ofNat 1947003140941, Int.ofNat 987981058724, Int.negSucc 1388034076078, Int.negSucc 1342446516020, Int.ofNat 175167814760, Int.ofNat 664220859216, Int.ofNat 273309024235, Int.negSucc 85989579280,
    Int.negSucc 134621792997, Int.negSucc 35236198606, Int.ofNat 12934600643, Int.ofNat 12629950754, Int.ofNat 4411070241, Int.negSucc 421542881, Int.negSucc 679984194, Int.negSucc 277815400,
    Int.negSucc 74105172, Int.negSucc 10312774, Int.negSucc 1288915, Int.negSucc 54245, Int.negSucc 1639, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 18979153135835, Int.ofNat 39323499226671, Int.negSucc 36560868985485, Int.ofNat 36348925893972, Int.negSucc 31458122505826, Int.ofNat 28709261873753, Int.negSucc 20582604670411, Int.ofNat 14436066918939,
    Int.negSucc 2989985393370, Int.negSucc 5578094927784, Int.ofNat 17444858955355, Int.negSucc 24103547008520, Int.ofNat 30156707627756, Int.negSucc 28946905139843, Int.ofNat 24056438422901, Int.negSucc 13929914737267,
    Int.ofNat 1385089858703, Int.ofNat 9224531798141, Int.negSucc 18049041346664, Int.ofNat 18393037525685, Int.negSucc 15405671177420, Int.ofNat 4401735368829, Int.ofNat 5597566075891, Int.negSucc 14116730915561,
    Int.ofNat 13440247824280, Int.negSucc 4881925797445, Int.negSucc 5605946668471, Int.ofNat 11230991862326, Int.negSucc 5936616693722, Int.negSucc 1076515617818, Int.ofNat 6972989391167, Int.negSucc 3946200578013,
    Int.negSucc 835487546143, Int.ofNat 2216453266728, Int.negSucc 3119108987160, Int.negSucc 725882497256, Int.ofNat 1998311674049, Int.negSucc 588199407445, Int.negSucc 1119997542837, Int.ofNat 1526991840951,
    Int.ofNat 1935571494443, Int.negSucc 763081748602, Int.negSucc 1808574846754, Int.negSucc 392033359798, Int.ofNat 663647236642, Int.ofNat 537613120143, Int.ofNat 19787899066, Int.negSucc 179281878415,
    Int.negSucc 80670798503, Int.ofNat 3521303838, Int.ofNat 18896612186, Int.ofNat 8920197657, Int.ofNat 147555161, Int.negSucc 939456391, Int.negSucc 466521500, Int.negSucc 134468370,
    Int.negSucc 19657686, Int.negSucc 2554149, Int.negSucc 109901, Int.negSucc 3391, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1187079812665, Int.ofNat 4394709296337, Int.negSucc 4489906000608, Int.ofNat 8513039870510, Int.negSucc 10515082978443, Int.ofNat 15964615892667, Int.negSucc 19016247051670, Int.ofNat 24349096586748,
    Int.negSucc 26462652716816, Int.ofNat 28897200944489, Int.negSucc 27197266822442, Int.ofNat 23804552484563, Int.negSucc 16590253250828, Int.ofNat 7336900018019, Int.ofNat 2635728959001, Int.negSucc 12294539890498,
    Int.ofNat 17518948914185, Int.negSucc 19646324629994, Int.ofNat 14444391393599, Int.negSucc 7408687231534, Int.negSucc 3736283691523, Int.ofNat 10411303036677, Int.negSucc 14074934417535, Int.ofNat 9147937075879,
    Int.negSucc 649433169314, Int.negSucc 6983107674549, Int.ofNat 10018540384177, Int.negSucc 3441440936449, Int.negSucc 1610237630212, Int.ofNat 6046808215485, Int.negSucc 3155584899737, Int.negSucc 1490537727012,
    Int.ofNat 1461295569981, Int.negSucc 1656359630039, Int.negSucc 460767513692, Int.ofNat 682460941784, Int.negSucc 277027869126, Int.negSucc 657298063445, Int.ofNat 779893663151, Int.ofNat 2006296575158,
    Int.ofNat 171357364866, Int.negSucc 1724844301461, Int.negSucc 1084263945637, Int.ofNat 375398980466, Int.ofNat 796667990216, Int.ofNat 229247308868, Int.negSucc 192714612481, Int.negSucc 145812820579,
    Int.negSucc 20200599127, Int.ofNat 25103967304, Int.ofNat 15882525424, Int.ofNat 1477284521, Int.negSucc 1175496651, Int.negSucc 744870605, Int.negSucc 232358579, Int.negSucc 35650787,
    Int.negSucc 4811478, Int.negSucc 211645, Int.negSucc 6668, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 13607967314438, Int.negSucc 26142550874772, Int.ofNat 27283871652525, Int.negSucc 26154609225850, Int.ofNat 26846228538014, Int.negSucc 24934480484105, Int.ofNat 24108077196112, Int.negSucc 20333760112327,
    Int.ofNat 16818162158493, Int.negSucc 10519077647991, Int.ofNat 4128753584877, Int.ofNat 3581820088016, Int.negSucc 10688551817301, Int.ofNat 16025915115224, Int.negSucc 19459788015417, Int.ofNat 17776772142533,
    Int.negSucc 14435899624580, Int.ofNat 5372436650062, Int.ofNat 1562841439264, Int.negSucc 10553021199658, Int.ofNat 12379968722988, Int.negSucc 11792044335771, Int.ofNat 5080968925150, Int.ofNat 3032025298162,
    Int.negSucc 7165789111914, Int.ofNat 8945800557365, Int.negSucc 2293666115745, Int.negSucc 1591368293298, Int.ofNat 4644337657444, Int.negSucc 3270298779622, Int.negSucc 399735122184, Int.ofNat 669046620419,
    Int.negSucc 1162664335744, Int.ofNat 612507404328, Int.negSucc 1089015750225, Int.negSucc 657580615332, Int.ofNat 958068886322, Int.ofNat 333484721670, Int.ofNat 998211782011, Int.ofNat 994237612556,
    Int.negSucc 933998783204, Int.negSucc 1678552140388, Int.negSucc 255959541552, Int.ofNat 957197012686, Int.ofNat 548576479986, Int.negSucc 145905864530, Int.negSucc 227055401183, Int.negSucc 63987441419,
    Int.ofNat 29296122160, Int.ofNat 25673278654, Int.ofNat 3958968839, Int.negSucc 1291437287, Int.negSucc 1132011242, Int.negSucc 382691023, Int.negSucc 61560323, Int.negSucc 8622842,
    Int.negSucc 387719, Int.negSucc 12477, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4017970205172, Int.ofNat 8630289919770, Int.negSucc 6758650818808, Int.ofNat 5950730952365, Int.negSucc 2866551736715, Int.ofNat 529574954609, Int.ofNat 3519436596991, Int.negSucc 7160985838527,
    Int.ofNat 11270156238232, Int.negSucc 15138361457313, Int.ofNat 17373855697085, Int.negSucc 19404511986837, Int.ofNat 17307136352689, Int.negSucc 15533714717274, Int.ofNat 8211604300583, Int.negSucc 3182232400088,
    Int.negSucc 6028599942308, Int.ofNat 9836460488044, Int.negSucc 13968101786052, Int.ofNat 11618684536397, Int.negSucc 6836326364198, Int.ofNat 365724878944, Int.ofNat 6954995419381, Int.negSucc 8060731215085,
    Int.ofNat 7924238810248, Int.negSucc 1578063410224, Int.negSucc 2581300550430, Int.ofNat 4939837148194, Int.negSucc 4003950248901, Int.ofNat 902149314756, Int.ofNat 1013073611161, Int.negSucc 2449986536927,
    Int.ofNat 1574708258901, Int.negSucc 1726095258188, Int.negSucc 1659928029866, Int.ofNat 2701758555377, Int.ofNat 555225639830, Int.negSucc 686215664830, Int.ofNat 1338333931915, Int.ofNat 435998557382,
    Int.negSucc 1962479561129, Int.negSucc 1182382308226, Int.ofNat 934240285097, Int.ofNat 955881323942, Int.negSucc 15237278039, Int.negSucc 315618821114, Int.negSucc 131708180073, Int.ofNat 28999565211,
    Int.ofNat 38297217686, Int.ofNat 7979904262, Int.negSucc 1152553420, Int.negSucc 1639374747, Int.negSucc 601238460, Int.negSucc 101277058, Int.negSucc 14711523, Int.negSucc 676152,
    Int.negSucc 22225, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7826147676284, Int.ofNat 15155762347065, Int.negSucc 16186790416870, Int.ofNat 15995843772736, Int.negSucc 17426130936118, Int.ofNat 16948742803372, Int.negSucc 18237062359471, Int.ofNat 16538765403804,
    Int.negSucc 16786598627093, Int.ofNat 12866942067023, Int.negSucc 11234497753407, Int.ofNat 4826800452414, Int.negSucc 1471437003438, Int.negSucc 5807809527420, Int.ofNat 8837691402350, Int.negSucc 13230628957366,
    Int.ofNat 12742971602533, Int.negSucc 10815177274336, Int.ofNat 5914580413506, Int.ofNat 830728618643, Int.negSucc 5570505882978, Int.ofNat 9807626531902, Int.negSucc 8083204027452, Int.ofNat 5166988203929,
    Int.ofNat 1082944675211, Int.negSucc 4705344722232, Int.ofNat 6266035765619, Int.negSucc 3798274999391, Int.ofNat 276327725669, Int.ofNat 2364448227096, Int.negSucc 4296824018280, Int.ofNat 1481552604616,
    Int.negSucc 561714906593, Int.negSucc 2581227502886, Int.ofNat 3379977149823, Int.ofNat 1288117442578, Int.negSucc 2220520679300, Int.ofNat 1115648585145, Int.ofNat 1982893175685, Int.negSucc 1848956325699,
    Int.negSucc 2247197651508, Int.ofNat 693807604497, Int.ofNat 1401945447691, Int.ofNat 205979309234, Int.negSucc 399227209159, Int.negSucc 223364156445, Int.ofNat 21861997962, Int.ofNat 53265720609,
    Int.ofNat 13815260555, Int.negSucc 605596479, Int.negSucc 2265185927, Int.negSucc 901752016, Int.negSucc 158837594, Int.negSucc 23909205, Int.negSucc 1123223, Int.negSucc 37715,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4607947513937, Int.negSucc 10502083623506, Int.ofNat 8540492721337, Int.negSucc 9142971228467, Int.ofNat 6374426273432, Int.negSucc 6159842960602, Int.ofNat 2456717091705, Int.negSucc 1349331475673,
    Int.negSucc 3098812549742, Int.ofNat 4769164745706, Int.negSucc 9055070310237, Int.ofNat 10220699214966, Int.negSucc 12605464850191, Int.ofNat 11666353658849, Int.negSucc 10410964109912, Int.ofNat 6558386782069,
    Int.negSucc 1886284836527, Int.negSucc 2979322682600, Int.ofNat 7493374562014, Int.negSucc 8910391959679, Int.ofNat 8818984138048, Int.negSucc 4406428749774, Int.ofNat 479671258891, Int.ofNat 5101305579189,
    Int.negSucc 6078090087716, Int.ofNat 5882319014275, Int.negSucc 1897915579147, Int.negSucc 2303795840129, Int.ofNat 3452963334909, Int.negSucc 4715892433902, Int.ofNat 304506039238, Int.ofNat 1534318047802,
    Int.negSucc 2746015634093, Int.ofNat 2511605125814, Int.ofNat 2021620103185, Int.negSucc 2819153976505, Int.ofNat 554604509429, Int.ofNat 3185105614161, Int.negSucc 1431882113568, Int.negSucc 3225402651265,
    Int.ofNat 280933053609, Int.ofNat 1821234618869, Int.ofNat 498964960025, Int.negSucc 465559693772, Int.negSucc 333684178453, Int.ofNat 6529546005, Int.ofNat 69588204680, Int.ofNat 21502507843,
    Int.ofNat 483803282, Int.negSucc 2990369630, Int.negSucc 1292046095, Int.negSucc 237603737, Int.negSucc 37034715, Int.negSucc 1778405, Int.negSucc 61009, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3191635455801, Int.negSucc 7664684266961, Int.ofNat 6839432677264, Int.negSucc 8535997133039, Int.ofNat 8042462467256, Int.negSucc 9921492783974, Int.ofNat 9433850357775, Int.negSucc 11006283805291,
    Int.ofNat 9969331892865, Int.negSucc 10507911974455, Int.ofNat 8287485015044, Int.negSucc 7128701539333, Int.ofNat 3532950086545, Int.negSucc 761472977305, Int.negSucc 3171157955178, Int.ofNat 6079598557001,
    Int.negSucc 7877320702504, Int.ofNat 8608301726286, Int.negSucc 6058207018254, Int.ofNat 3923704954361, Int.ofNat 1693198949479, Int.negSucc 3664710430674, Int.ofNat 6989273361199, Int.negSucc 5107939950780,
    Int.ofNat 2682335952333, Int.ofNat 695404384944, Int.negSucc 4600688971235, Int.ofNat 3259108936627, Int.negSucc 3018643390345, Int.negSucc 1129871065438, Int.ofNat 2940810946961, Int.negSucc 2069209385088,
    Int.ofNat 668714963301, Int.ofNat 2323821337467, Int.negSucc 2190363468027, Int.ofNat 19630267711, Int.ofNat 3626263589120, Int.negSucc 939479753668, Int.negSucc 3894529189706, Int.negSucc 185802585744,
    Int.ofNat 2149143519286, Int.ofNat 818748504342, Int.negSucc 506182298636, Int.negSucc 451976572152, Int.negSucc 16533075460, Int.ofNat 85904134830, Int.ofNat 30735451665, Int.ofNat 2181910216,
    Int.negSucc 3777513644, Int.negSucc 1769716700, Int.negSucc 339164463, Int.negSucc 54701366, Int.negSucc 2685094, Int.negSucc 94129, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3887878204605, Int.ofNat 6232669897721, Int.negSucc 7500107679549, Int.ofNat 5677484010939, Int.negSucc 6553411624249, Int.ofNat 4366240580840, Int.negSucc 4644175175725, Int.ofNat 2042119017580,
    Int.negSucc 1546164411223, Int.negSucc 1271658805720, Int.ofNat 2461242726747, Int.negSucc 4790272130823, Int.ofNat 6118457050412, Int.negSucc 6721442304670, Int.ofNat 7272797601821, Int.negSucc 5037769156033,
    Int.ofNat 4314000935058, Int.ofNat 315764544288, Int.negSucc 1366417782997, Int.ofNat 5463618356777, Int.negSucc 4826551699887, Int.ofNat 4895342276723, Int.negSucc 2326284541540, Int.negSucc 1246399740568,
    Int.ofNat 2375776852443, Int.negSucc 4612269648129, Int.ofNat 1912238517800, Int.negSucc 455047569819, Int.negSucc 1980763558527, Int.ofNat 2690573838890, Int.negSucc 1008074307640, Int.negSucc 972509907289,
    Int.ofNat 2141363789353, Int.negSucc 686967559742, Int.negSucc 246300427783, Int.ofNat 3173238081984, Int.negSucc 607242112000, Int.negSucc 4105978965903, Int.negSucc 556334111633, Int.ofNat 2338407863055,
    Int.ofNat 1103443320759, Int.negSucc 519168974755, Int.negSucc 563570018887, Int.negSucc 44651474032, Int.ofNat 100726694910, Int.ofNat 40821177622, Int.ofNat 4439933406, Int.negSucc 4573880997,
    Int.negSucc 2318589810, Int.negSucc 462166944, Int.negSucc 77075406, Int.negSucc 3867650, Int.negSucc 138579, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1332131501987, Int.ofNat 2040875737048, Int.negSucc 2916473927062, Int.ofNat 2670378544593, Int.negSucc 3609599166685, Int.ofNat 3802335916997, Int.negSucc 4512641566455, Int.ofNat 5097446098491,
    Int.negSucc 5143384146428, Int.ofNat 5912559412432, Int.negSucc 4772322134403, Int.ofNat 5388217242984, Int.negSucc 2735260725326, Int.ofNat 2951027562614, Int.ofNat 817729143731, Int.negSucc 800910137791,
    Int.ofNat 4168574246983, Int.negSucc 3638957991033, Int.ofNat 4560338541046, Int.negSucc 3091667465839, Int.ofNat 979283311500, Int.ofNat 384602182228, Int.negSucc 3109281286586, Int.ofNat 2454353354240,
    Int.negSucc 2637614518532, Int.ofNat 289179885696, Int.ofNat 1116237635072, Int.negSucc 2017879465881, Int.ofNat 1197916126618, Int.negSucc 69334119629, Int.negSucc 1482409490911, Int.ofNat 1732950449283,
    Int.ofNat 925294430360, Int.negSucc 259393411755, Int.ofNat 2019943149533, Int.negSucc 548014276495, Int.negSucc 3827975860782, Int.negSucc 710374720763, Int.ofNat 2368485976194, Int.ofNat 1291414778029,
    Int.negSucc 509082539957, Int.negSucc 652626207737, Int.negSucc 73259525671, Int.ofNat 112719811258, Int.ofNat 50732994521, Int.ofNat 7068092374, Int.negSucc 5318235518, Int.negSucc 2907183242,
    Int.negSucc 601408219, Int.negSucc 103638392, Int.negSucc 5316956, Int.negSucc 194760, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2290897866590, Int.negSucc 3385761838946, Int.ofNat 4537757709817, Int.negSucc 3179167118184, Int.ofNat 4334043519746, Int.negSucc 2654816408964, Int.ofNat 3775803548652, Int.negSucc 1643121328611,
    Int.ofNat 2628228828678, Int.negSucc 54566255286, Int.ofNat 809107444979, Int.ofNat 1884182778308, Int.negSucc 1327709120460, Int.ofNat 3421662135713, Int.negSucc 2838470708866, Int.ofNat 3453824806984,
    Int.negSucc 2604184830983, Int.ofNat 1432655650930, Int.negSucc 503459579400, Int.negSucc 1427639484090, Int.ofNat 1643192807727, Int.negSucc 2460846604032, Int.ofNat 1391251155607, Int.negSucc 649161996131,
    Int.negSucc 871484424415, Int.ofNat 982469008856, Int.negSucc 1509123468982, Int.negSucc 250748559072, Int.ofNat 561092610844, Int.negSucc 767062625942, Int.ofNat 1362415574404, Int.ofNat 1911789110643,
    Int.negSucc 222149617357, Int.ofNat 585198347989, Int.negSucc 700395593070, Int.negSucc 3146624289071, Int.negSucc 608110191276, Int.ofNat 2245853829715, Int.ofNat 1340327467082, Int.negSucc 484275771584,
    Int.negSucc 705589735147, Int.negSucc 96949937557, Int.ofNat 120914940692, Int.ofNat 59265863121, Int.ofNat 9746952725, Int.negSucc 5949921826, Int.negSucc 3490245917, Int.negSucc 747565647,
    Int.negSucc 133029504, Int.negSucc 6978357, Int.negSucc 261388, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r2_e0_p5 : List (List Int) := [
  [
    Int.ofNat 343358815534, Int.ofNat 565982384897, Int.ofNat 823357038399, Int.ofNat 262295850753, Int.ofNat 1217058476255, Int.negSucc 325040620247, Int.ofNat 1798526364060, Int.negSucc 1108808449308,
    Int.ofNat 2394897057276, Int.negSucc 1864039905007, Int.ofNat 2694743254788, Int.negSucc 2204545891759, Int.ofNat 2321168455754, Int.negSucc 1728218291703, Int.ofNat 1105055449833, Int.negSucc 402323838431,
    Int.negSucc 529148537732, Int.ofNat 1039697310775, Int.negSucc 1533844994142, Int.ofNat 1345224690394, Int.negSucc 1125776587072, Int.ofNat 57240767077, Int.negSucc 51899816438, Int.negSucc 1319308424235,
    Int.negSucc 8943997366, Int.negSucc 770080055261, Int.negSucc 642781098356, Int.ofNat 956738093011, Int.ofNat 493331926406, Int.ofNat 1073849610507, Int.ofNat 1941720577485, Int.negSucc 322237684241,
    Int.negSucc 673078205571, Int.negSucc 883917998856, Int.negSucc 2230428669820, Int.negSucc 304768685723, Int.ofNat 1997664116091, Int.ofNat 1240673410712, Int.negSucc 452885407696, Int.negSucc 714279104942,
    Int.negSucc 110961561856, Int.ofNat 124804476093, Int.ofNat 65265865463, Int.ofNat 12081630581, Int.negSucc 6417831398, Int.negSucc 4013773892, Int.negSucc 887859469, Int.negSucc 163046110,
    Int.negSucc 8746628, Int.negSucc 335113, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 741372018261, Int.ofNat 2017902325919, Int.negSucc 1502347511099, Int.ofNat 2029122152114, Int.negSucc 1531481213367, Int.ofNat 1997973027964, Int.negSucc 1483709038215, Int.ofNat 1826470228168,
    Int.negSucc 1234976987185, Int.ofNat 1407264341863, Int.negSucc 686786162235, Int.ofNat 702800799681, Int.ofNat 111998963766, Int.negSucc 150597671678, Int.ofNat 844478277348, Int.negSucc 818061501082,
    Int.ofNat 988440402946, Int.negSucc 973352306917, Int.ofNat 248246590988, Int.negSucc 690658198179, Int.negSucc 855207864389, Int.negSucc 492763054815, Int.negSucc 1102244030157, Int.negSucc 537359498476,
    Int.ofNat 21525942646, Int.ofNat 33024756447, Int.ofNat 1170559745134, Int.ofNat 1413479994949, Int.ofNat 736449585209, Int.ofNat 1187484930454, Int.negSucc 576488263807, Int.negSucc 1433675252355,
    Int.negSucc 918756415174, Int.negSucc 1275874522828, Int.ofNat 77501568345, Int.ofNat 1663234391315, Int.ofNat 1018396900399, Int.negSucc 419569962778, Int.negSucc 677721622480, Int.negSucc 112581273364,
    Int.ofNat 124309499638, Int.ofNat 67875529880, Int.ofNat 13688686695, Int.negSucc 6687005365, Int.negSucc 4422935250, Int.negSucc 1007715546, Int.negSucc 190852969, Int.negSucc 10471923,
    Int.negSucc 410514, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 611988737982, Int.negSucc 332090826340, Int.ofNat 1177191193616, Int.negSucc 235746559175, Int.ofNat 1028986813533, Int.negSucc 41094261022, Int.ofNat 763028463459, Int.ofNat 236629019436,
    Int.ofNat 375518623510, Int.ofNat 531686870156, Int.negSucc 96083363500, Int.ofNat 702250462302, Int.negSucc 557369578047, Int.ofNat 562174126417, Int.negSucc 886721904765, Int.ofNat 23726053641,
    Int.negSucc 1014485585787, Int.negSucc 687900725626, Int.negSucc 963955588301, Int.negSucc 993357608681, Int.negSucc 723364764356, Int.negSucc 410572539644, Int.negSucc 83789589537, Int.ofNat 693828895569,
    Int.ofNat 988714181272, Int.ofNat 1120955107782, Int.ofNat 1497729064438, Int.ofNat 258279214873, Int.ofNat 142101968954, Int.negSucc 834361127497, Int.negSucc 1603913323412, Int.negSucc 730077027586,
    Int.negSucc 453905833684, Int.ofNat 404614484148, Int.ofNat 1286656451298, Int.ofNat 725750422369, Int.negSucc 384552450887, Int.negSucc 602238185676, Int.negSucc 101931664322, Int.ofNat 119676066498,
    Int.ofNat 66725338275, Int.ofNat 14291094553, Int.negSucc 6741629476, Int.negSucc 4671368358, Int.negSucc 1093184378, Int.negSucc 213394374, Int.negSucc 11978164, Int.negSucc 480602,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 218370692665, Int.ofNat 120026413031, Int.ofNat 439616601626, Int.ofNat 14452417276, Int.ofNat 437611413003, Int.negSucc 191037740675, Int.ofNat 398787040367, Int.negSucc 478058822949,
    Int.ofNat 274307962682, Int.negSucc 805268260354, Int.ofNat 19609733541, Int.negSucc 1102532116692, Int.negSucc 356064777212, Int.negSucc 1276603744078, Int.negSucc 724588675592, Int.negSucc 1226468277156,
    Int.negSucc 826946532869, Int.negSucc 859575599130, Int.negSucc 423136238287, Int.negSucc 130642887813, Int.ofNat 391158498054, Int.ofNat 814111484597, Int.ofNat 1007164105111, Int.ofNat 1409001488543,
    Int.ofNat 739775985760, Int.ofNat 855949276430, Int.negSucc 272906335159, Int.negSucc 690148960349, Int.negSucc 913153932402, Int.negSucc 1304172315419, Int.negSucc 376260730117, Int.ofNat 127699445943,
    Int.ofNat 584063843741, Int.ofNat 911183830381, Int.ofNat 424334150439, Int.negSucc 345175274260, Int.negSucc 499822207891, Int.negSucc 81848828358, Int.ofNat 111373592567, Int.ofNat 62014734590,
    Int.ofNat 13790557913, Int.negSucc 6584555190, Int.negSucc 4729706819, Int.negSucc 1133581742, Int.negSucc 227935131, Int.negSucc 13091545, Int.negSucc 537816, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 539074011928, Int.negSucc 225942972790, Int.negSucc 1112343348873, Int.negSucc 275946118617, Int.negSucc 1205311494230, Int.negSucc 374596442175, Int.negSucc 1326513135334, Int.negSucc 510982337457,
    Int.negSucc 1421246747137, Int.negSucc 649380922027, Int.negSucc 1411129499373, Int.negSucc 714454191287, Int.negSucc 1206162618418, Int.negSucc 597858026118, Int.negSucc 736969983201, Int.negSucc 217337613088,
    Int.negSucc 13687407272, Int.ofNat 365345087674, Int.ofNat 793499857234, Int.ofNat 851531932572, Int.ofNat 1303437884028, Int.ofNat 821925724663, Int.ofNat 1054784957804, Int.ofNat 147797358627,
    Int.negSucc 13790971521, Int.negSucc 649505888627, Int.negSucc 1035652317865, Int.negSucc 740003133289, Int.negSucc 773126001300, Int.ofNat 3388322288, Int.ofNat 438459329441, Int.ofNat 592567252457,
    Int.ofNat 574388435411, Int.ofNat 167099984848, Int.negSucc 298800458359, Int.negSucc 385338333661, Int.negSucc 56921378991, Int.ofNat 100042503401, Int.ofNat 54459465600, Int.ofNat 12292458073,
    Int.negSucc 6234535000, Int.negSucc 4591194180, Int.negSucc 1123668050, Int.negSucc 232601207, Int.negSucc 13673086, Int.negSucc 575338, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 308251518037, Int.negSucc 1404151981874, Int.negSucc 612973547846, Int.negSucc 1367942844376, Int.negSucc 595553077763, Int.negSucc 1274475059591, Int.negSucc 543713151368, Int.negSucc 1086323722335,
    Int.negSucc 425268251251, Int.negSucc 762205965333, Int.negSucc 206682038876, Int.negSucc 281720172983, Int.ofNat 120713186691, Int.ofNat 316941089442, Int.ofNat 499167131205, Int.ofNat 897841116984,
    Int.ofNat 774143664333, Int.ofNat 1221499721406, Int.ofNat 735718421493, Int.ofNat 1032235472621, Int.ofNat 281726063933, Int.ofNat 280796735353, Int.negSucc 374610274313, Int.negSucc 623932967227,
    Int.negSucc 720503821248, Int.negSucc 914246449725, Int.negSucc 393698104953, Int.negSucc 250263458065, Int.ofNat 275775273142, Int.ofNat 515693903048, Int.ofNat 469755478189, Int.ofNat 303456516568,
    Int.negSucc 14220515855, Int.negSucc 245306135117, Int.negSucc 273350314251, Int.negSucc 32086760468, Int.ofNat 86486953426, Int.ofNat 45123499481, Int.ofNat 10075031173, Int.negSucc 5722618075,
    Int.negSucc 4272931866, Int.negSucc 1064756845, Int.negSucc 226773755, Int.negSucc 13646934, Int.negSucc 588414, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 174924383656, Int.negSucc 9807095125, Int.negSucc 302010672193, Int.ofNat 41019600833, Int.negSucc 157758456701, Int.ofNat 143434086082, Int.ofNat 81048392519, Int.ofNat 293699718764,
    Int.ofNat 398114177488, Int.ofNat 473113163305, Int.ofNat 745581860039, Int.ofNat 635075342926, Int.ofNat 1029730515497, Int.ofNat 699686737435, Int.ofNat 1116686997662, Int.ofNat 575024412022,
    Int.ofNat 881700641537, Int.ofNat 222004543795, Int.ofNat 312416246705, Int.negSucc 256415548683, Int.negSucc 379092124574, Int.negSucc 591595115949, Int.negSucc 772762756326, Int.negSucc 508827669081,
    Int.negSucc 538446990633, Int.negSucc 35589160202, Int.ofNat 110210070999, Int.ofNat 378793105342, Int.ofNat 437940193195, Int.ofNat 287703436719, Int.ofNat 111502261773, Int.negSucc 112800920404,
    Int.negSucc 187895157639, Int.negSucc 175412872635, Int.negSucc 11314713140, Int.ofNat 71667859004, Int.ofNat 35187458341, Int.ofNat 7514172692, Int.negSucc 5088640287, Int.negSucc 3812454021,
    Int.negSucc 964430979, Int.negSucc 211222964, Int.negSucc 13016501, Int.negSucc 575338, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 279582461062, Int.ofNat 783400093113, Int.ofNat 567722155471, Int.ofNat 830543040073, Int.ofNat 588409719013, Int.ofNat 908470147103, Int.ofNat 605582583335, Int.ofNat 982375292683,
    Int.ofNat 592072474310, Int.ofNat 998497107607, Int.ofNat 511966332269, Int.ofNat 892420904756, Int.ofNat 332972643497, Int.ofNat 614698496682, Int.ofNat 52686715877, Int.ofNat 175786339858,
    Int.negSucc 268179085237, Int.negSucc 308517219542, Int.negSucc 495051928701, Int.negSucc 621741108372, Int.negSucc 476581132528, Int.negSucc 561935689520, Int.negSucc 179700601580, Int.negSucc 150198160282,
    Int.ofNat 198669559839, Int.ofNat 266490158398, Int.ofNat 333178664396, Int.ofNat 292427132169, Int.ofNat 115455845209, Int.negSucc 3360996029, Int.negSucc 142025780473, Int.negSucc 132034099291,
    Int.negSucc 98446873710, Int.ofNat 3193684849, Int.ofNat 56647672046, Int.ofNat 25719670794, Int.ofNat 4990010014, Int.negSucc 4377932368, Int.negSucc 3260563677, Int.negSucc 834950499,
    Int.negSucc 187942042, Int.negSucc 11863735, Int.negSucc 537816, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 402976463771, Int.ofNat 366102310914, Int.ofNat 792325010616, Int.ofNat 337317965430, Int.ofNat 745566989936, Int.ofNat 274610019864, Int.ofNat 649986067565, Int.ofNat 170640002375,
    Int.ofNat 486704967014, Int.ofNat 22515745567, Int.ofNat 246597523501, Int.negSucc 157702786215, Int.negSucc 51125844194, Int.negSucc 331969348911, Int.negSucc 342374599231, Int.negSucc 434650442789,
    Int.negSucc 521755666486, Int.negSucc 395489941947, Int.negSucc 488127337842, Int.negSucc 193558888282, Int.negSucc 231405949216, Int.ofNat 86141454480, Int.ofNat 99961048780, Int.ofNat 265523489378,
    Int.ofNat 263078469790, Int.ofNat 209514423364, Int.ofNat 148417020515, Int.negSucc 4743404232, Int.negSucc 55199851785, Int.negSucc 125959765815, Int.negSucc 83349980468, Int.negSucc 44442444832,
    Int.ofNat 11124818604, Int.ofNat 42470889178, Int.ofNat 17507307886, Int.ofNat 2805140289, Int.negSucc 3637843686, Int.negSucc 2672286687, Int.negSucc 690810501, Int.negSucc 159730383,
    Int.negSucc 10331747, Int.negSucc 480602, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 66922079482, Int.ofNat 133355491620, Int.negSucc 147542211599, Int.ofNat 87739645349, Int.negSucc 186926329963, Int.negSucc 1408474157, Int.negSucc 245837451763, Int.negSucc 126313411227,
    Int.negSucc 311078952347, Int.negSucc 267588504217, Int.negSucc 360070670041, Int.negSucc 389542302521, Int.negSucc 362362025438, Int.negSucc 443210160613, Int.negSucc 289775459652, Int.negSucc 384505415111,
    Int.negSucc 137166476661, Int.negSucc 207985245318, Int.ofNat 54731808257, Int.ofNat 22191950523, Int.ofNat 198550995241, Int.ofNat 183827136500, Int.ofNat 208014050357, Int.ofNat 179702031464,
    Int.ofNat 81444867107, Int.ofNat 44146886638, Int.negSucc 62933391226, Int.negSucc 64498448082, Int.negSucc 89470381762, Int.negSucc 45680934421, Int.negSucc 11327338962, Int.ofNat 13604033706,
    Int.ofNat 30009132455, Int.ofNat 10979349690, Int.ofNat 1136640955, Int.negSucc 2913749934, Int.negSucc 2098123161, Int.negSucc 546115251, Int.negSucc 129645441, Int.negSucc 8595827,
    Int.negSucc 410514, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 150549965472, Int.negSucc 309267814920, Int.negSucc 309238897962, Int.negSucc 308822936566, Int.negSucc 330266815333, Int.negSucc 303083247167, Int.negSucc 353900176582, Int.negSucc 282997973004,
    Int.negSucc 363342946254, Int.negSucc 237469279254, Int.negSucc 338161565085, Int.negSucc 158245583625, Int.negSucc 261951287869, Int.negSucc 47857860651, Int.negSucc 134967719216, Int.ofNat 72277244751,
    Int.ofNat 13891226769, Int.ofNat 161357242193, Int.ofNat 128734442659, Int.ofNat 176027243066, Int.ofNat 154845693449, Int.ofNat 104540612346, Int.ofNat 86096414500, Int.negSucc 6200196934,
    Int.negSucc 11787810145, Int.negSucc 72462346182, Int.negSucc 51716486672, Int.negSucc 51404584163, Int.negSucc 20141243074, Int.ofNat 5466934367, Int.ofNat 12470327774, Int.ofNat 19827135952,
    Int.ofNat 6221702994, Int.ofNat 29237102, Int.negSucc 2244754525, Int.negSucc 1577448403, Int.negSucc 412414226, Int.negSucc 100470136, Int.negSucc 6830907, Int.negSucc 335113,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 68245214457, Int.negSucc 263868226931, Int.negSucc 129414215488, Int.negSucc 253739941788, Int.negSucc 107688918944, Int.negSucc 230322261143, Int.negSucc 70465873790, Int.negSucc 188843047463,
    Int.negSucc 18436174362, Int.negSucc 126198147139, Int.ofNat 43351034398, Int.negSucc 45659588836, Int.ofNat 102939808506, Int.ofNat 38856594126, Int.ofNat 141726100307, Int.ofNat 103036059268,
    Int.ofNat 140689631309, Int.ofNat 121527669748, Int.ofNat 93240885805, Int.ofNat 86026596307, Int.ofNat 17932890587, Int.ofNat 20095284306, Int.negSucc 43838875136, Int.negSucc 29766293215,
    Int.negSucc 55606209763, Int.negSucc 32537099935, Int.negSucc 22070276484, Int.negSucc 5372013419, Int.ofNat 11317013125, Int.ofNat 9583957386, Int.ofNat 12120644495, Int.ofNat 3059316285,
    Int.negSucc 577679250, Int.negSucc 1659874763, Int.negSucc 1135112598, Int.negSucc 297427593, Int.negSucc 74320498, Int.negSucc 5183699, Int.negSucc 261388, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29684498101, Int.ofNat 57109617880, Int.negSucc 53131960697, Int.ofNat 65772473597, Int.negSucc 34763182810, Int.ofNat 81343269186, Int.negSucc 5755497003, Int.ofNat 99938614128,
    Int.ofNat 30069377083, Int.ofNat 115231756207, Int.ofNat 65413342233, Int.ofNat 119046233351, Int.ofNat 89733539832, Int.ofNat 103850925961, Int.ofNat 92384460265, Int.ofNat 67415234733,
    Int.ofNat 68940345020, Int.ofNat 17725669033, Int.ofNat 27601710881, Int.negSucc 26573953382, Int.negSucc 11099858361, Int.negSucc 45101177657, Int.negSucc 26555282092, Int.negSucc 31872237826,
    Int.negSucc 16025369216, Int.negSucc 4283824385, Int.ofNat 1436353884, Int.ofNat 11073647694, Int.ofNat 6371893818, Int.ofNat 6745346104, Int.ofNat 1167962329, Int.negSucc 805419174,
    Int.negSucc 1175703368, Int.negSucc 781324885, Int.negSucc 204775588, Int.negSucc 52460348, Int.negSucc 3755288, Int.negSucc 194760, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 48744153513, Int.ofNat 54127893228, Int.ofNat 97251652272, Int.ofNat 58267999770, Int.ofNat 95841498181, Int.ofNat 64963143603, Int.ofNat 91308440940, Int.ofNat 71106550831,
    Int.ofNat 80999195601, Int.ofNat 72499771955, Int.ofNat 62685647455, Int.ofNat 65085792203, Int.ofNat 36293135508, Int.ofNat 47133451585, Int.ofNat 5651179542, Int.ofNat 21607298764,
    Int.negSucc 21169890575, Int.negSucc 3275162066, Int.negSucc 34678252421, Int.negSucc 17508150969, Int.negSucc 30046981932, Int.negSucc 16345103971, Int.negSucc 12639226955, Int.negSucc 5410832709,
    Int.ofNat 3783248323, Int.ofNat 3375097797, Int.ofNat 8323050114, Int.ofNat 3666350910, Int.ofNat 3318110375, Int.ofNat 180483565, Int.negSucc 791077222, Int.negSucc 796208242,
    Int.negSucc 514102735, Int.negSucc 134539899, Int.negSucc 35321566, Int.negSucc 2596195, Int.negSucc 138579, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26763629254, Int.ofNat 44422951636, Int.ofNat 52887868940, Int.ofNat 40650982462, Int.ofNat 50618485574, Int.ofNat 32979241470, Int.ofNat 45821285317, Int.ofNat 21470348713,
    Int.ofNat 37532030461, Int.ofNat 6935017420, Int.ofNat 25497071954, Int.negSucc 8505108378, Int.ofNat 11014623636, Int.negSucc 21308137658, Int.negSucc 2728655035, Int.negSucc 27421849020,
    Int.negSucc 11563929070, Int.negSucc 24396315665, Int.negSucc 12693714445, Int.negSucc 13759807424, Int.negSucc 7224180847, Int.negSucc 1432591355, Int.negSucc 249176658, Int.ofNat 5678354786,
    Int.ofNat 2978894899, Int.ofNat 5231864876, Int.ofNat 1772209753, Int.ofNat 1348090430, Int.negSucc 235639778, Int.negSucc 654512356, Int.negSucc 514662181, Int.negSucc 323131043,
    Int.negSucc 84314282, Int.negSucc 22674905, Int.negSucc 1712166, Int.negSucc 94129, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1919467865, Int.ofNat 26050442976, Int.negSucc 5118556710, Int.ofNat 24464107889, Int.negSucc 8736018072, Int.ofNat 21182129867, Int.negSucc 13990539863, Int.ofNat 16176988967,
    Int.negSucc 19641692646, Int.ofNat 9813726494, Int.negSucc 23965529009, Int.ofNat 3107458731, Int.negSucc 25111032483, Int.negSucc 2341152706, Int.negSucc 21852908822, Int.negSucc 4954414203,
    Int.negSucc 14531798989, Int.negSucc 4199497732, Int.negSucc 5524318451, Int.negSucc 1305105137, Int.ofNat 1585271060, Int.ofNat 1288518274, Int.ofNat 4217379164, Int.ofNat 1810758984,
    Int.ofNat 2842557872, Int.ofNat 688047684, Int.ofNat 484739727, Int.negSucc 286837589, Int.negSucc 434009230, Int.negSucc 305927854, Int.negSucc 189750057, Int.negSucc 50030272,
    Int.negSucc 13849550, Int.negSucc 1076633, Int.negSucc 61009, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r2_e0_M : List (List Int) := c2_LHB_3_r2_e0_p0 ++ c2_LHB_3_r2_e0_p1 ++ c2_LHB_3_r2_e0_p2 ++ c2_LHB_3_r2_e0_p3 ++ c2_LHB_3_r2_e0_p4 ++ c2_LHB_3_r2_e0_p5 ++ c2_LHB_3_r2_e0_p6
private def c2_LHB_3_r2_e0 : List (List Int) × Nat := (c2_LHB_3_r2_e0_M, 22246225195038494)
private def c2_LHB_3_r2 : List (List (List Int) × Nat) := [c2_LHB_3_r2_e0]

private def c2_LHB_3_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 1266308465941877301, Int.negSucc 1192919251678300577, Int.negSucc 1691283023177488359, Int.ofNat 3796395480318843245, Int.negSucc 3705855787246718435, Int.ofNat 1911780250821306105, Int.ofNat 19361039474738743, Int.negSucc 949100429838466309,
    Int.ofNat 840916682481935810, Int.negSucc 322399985562459101, Int.negSucc 62395735894185388, Int.ofNat 172437395259143455, Int.negSucc 125559379302876687, Int.ofNat 56330696486498889, Int.negSucc 17085387694129647, Int.ofNat 3557304851405409,
    Int.negSucc 600351397037014, Int.ofNat 155494022161306, Int.negSucc 40693753816522, Int.negSucc 14328620814052, Int.ofNat 15910561844748, Int.ofNat 175086181817, Int.negSucc 6215060008466, Int.ofNat 1111795621104,
    Int.ofNat 2270949223652, Int.negSucc 935832949832, Int.negSucc 699486217243, Int.ofNat 1341812438657, Int.ofNat 231189272099, Int.negSucc 382998250951, Int.ofNat 539283224016, Int.negSucc 76532289171,
    Int.negSucc 337600855452, Int.ofNat 3352083741, Int.negSucc 410004093636, Int.negSucc 203533147236, Int.ofNat 179784066522, Int.negSucc 148679273045, Int.ofNat 44426803170, Int.ofNat 485115196171,
    Int.ofNat 134409808549, Int.negSucc 168669971677, Int.ofNat 86336393150, Int.ofNat 20038568221, Int.negSucc 401043256348, Int.negSucc 303720956936, Int.ofNat 225517227311, Int.ofNat 403814939976,
    Int.ofNat 116669020019, Int.negSucc 162920086563, Int.negSucc 171105599117, Int.negSucc 39489782962, Int.ofNat 41369618734, Int.ofNat 40897017735, Int.ofNat 13942549041, Int.negSucc 1979507669,
    Int.negSucc 3872326697, Int.negSucc 1498047978, Int.ofNat 60886400, Int.ofNat 314364939, Int.ofNat 111743050, Int.negSucc 20118334, Int.negSucc 53373428, Int.negSucc 35108229,
    Int.negSucc 16953113, Int.negSucc 6186725, Int.negSucc 1949852, Int.negSucc 510819, Int.negSucc 119761, Int.negSucc 24080, Int.negSucc 4392, Int.negSucc 696,
    Int.negSucc 100, Int.negSucc 13, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 1529307198017129683, Int.negSucc 4603118990684594278, Int.ofNat 7612945855687935478, Int.negSucc 8890350576172576116, Int.ofNat 6829881183118967758, Int.negSucc 2731589649057266764, Int.negSucc 766379653129741977, Int.ofNat 2089045879263598611,
    Int.negSucc 1570655849019267986, Int.ofNat 494319932345586574, Int.ofNat 200685088575555192, Int.negSucc 354583843320153345, Int.ofNat 236898942479421273, Int.negSucc 100083489594944484, Int.ofNat 28418225232058325, Int.negSucc 5416589706320838,
    Int.ofNat 865081710475191, Int.negSucc 258304990968500, Int.ofNat 65208419441033, Int.ofNat 32156255007926, Int.negSucc 31004430661289, Int.negSucc 4131970749522, Int.ofNat 13226247195092, Int.negSucc 2947052303341,
    Int.negSucc 4475650316483, Int.ofNat 3003179066160, Int.ofNat 1054367746496, Int.negSucc 383980228592, Int.ofNat 221154728666, Int.ofNat 869787953912, Int.ofNat 695331092913, Int.negSucc 920140344622,
    Int.negSucc 185762368500, Int.ofNat 265709607499, Int.negSucc 1214203013184, Int.negSucc 433631071788, Int.ofNat 610037933489, Int.negSucc 343073278324, Int.negSucc 32436996709, Int.ofNat 1031447722589,
    Int.ofNat 297968249528, Int.negSucc 368760217965, Int.ofNat 174876990640, Int.ofNat 32954906930, Int.negSucc 798702389780, Int.negSucc 598640814161, Int.ofNat 448920157448, Int.ofNat 813296876716,
    Int.ofNat 227553857053, Int.negSucc 332212281744, Int.negSucc 338172584862, Int.negSucc 77961798665, Int.ofNat 83480678337, Int.ofNat 81916530677, Int.ofNat 27109530860, Int.negSucc 3863052463,
    Int.negSucc 7866278946, Int.negSucc 2928891995, Int.ofNat 150716931, Int.ofNat 604732166, Int.ofNat 239919861, Int.negSucc 52653391, Int.negSucc 101689385, Int.negSucc 71977565,
    Int.negSucc 32975787, Int.negSucc 12471429, Int.negSucc 3799732, Int.negSucc 1021764, Int.negSucc 233015, Int.negSucc 47904, Int.negSucc 8519, Int.negSucc 1378,
    Int.negSucc 194, Int.negSucc 25, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 7974857071893835522, Int.ofNat 15170624326073236994, Int.negSucc 12659112363840102380, Int.ofNat 8413796354971194728, Int.negSucc 3390023496187013625, Int.negSucc 705030563545454555, Int.ofNat 2599227481943023416, Int.negSucc 2362724242218853498,
    Int.ofNat 1126476767165366809, Int.negSucc 50432558686930563, Int.negSucc 393539703085839272, Int.ofNat 362943426393297343, Int.negSucc 189350916522777804, Int.ofNat 63899130072057780, Int.negSucc 13107876599156848, Int.ofNat 1242852393654050,
    Int.negSucc 130690850999474, Int.ofNat 151043228527949, Int.negSucc 30244853305069, Int.negSucc 44743259076904, Int.ofNat 26741930414166, Int.ofNat 6669819955024, Int.negSucc 12407555561761, Int.negSucc 53618039850,
    Int.ofNat 5208386775674, Int.negSucc 1191629619354, Int.negSucc 1834726640890, Int.ofNat 2552966469375, Int.ofNat 675134177921, Int.negSucc 754542542431, Int.ofNat 938806830679, Int.negSucc 153336151372,
    Int.negSucc 606078862204, Int.negSucc 51237493516, Int.negSucc 848976154820, Int.negSucc 336526135243, Int.ofNat 361551684116, Int.negSucc 324770311866, Int.ofNat 127839213272, Int.ofNat 982559738027,
    Int.ofNat 231498478463, Int.negSucc 340999350353, Int.ofNat 182815957015, Int.ofNat 17463195469, Int.negSucc 816079067058, Int.negSucc 579839155491, Int.ofNat 481660619578, Int.ofNat 802841875991,
    Int.ofNat 209222451209, Int.negSucc 337185145485, Int.negSucc 336978391055, Int.negSucc 70776505322, Int.ofNat 85796603955, Int.ofNat 80701806120, Int.ofNat 26296095944, Int.negSucc 4583049305,
    Int.negSucc 7728485509, Int.negSucc 2852805332, Int.ofNat 181124912, Int.ofNat 630029752, Int.ofNat 212722692, Int.negSucc 46023317, Int.negSucc 106886671, Int.negSucc 69191276,
    Int.negSucc 32950456, Int.negSucc 11937363, Int.negSucc 3724742, Int.negSucc 969798, Int.negSucc 225194, Int.negSucc 44998, Int.negSucc 8124, Int.negSucc 1278,
    Int.negSucc 182, Int.negSucc 23, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 7241714315242603062, Int.negSucc 12287776480271726430, Int.ofNat 6754250216519997740, Int.negSucc 442267102852995598, Int.negSucc 4030927084074942449, Int.ofNat 5390552003008822226, Int.negSucc 4155731895459987379, Int.ofNat 1922390384043666658,
    Int.negSucc 148189869896292074, Int.negSucc 606719636842803092, Int.ofNat 593446115397092059, Int.negSucc 316964628314328832, Int.ofNat 100370026316135811, Int.negSucc 10649755942399650, Int.negSucc 6071018773844920, Int.ofNat 3050604752467405,
    Int.negSucc 409644451060507, Int.negSucc 80634410874822, Int.negSucc 18565316154418, Int.ofNat 57240185675552, Int.negSucc 18213275531168, Int.negSucc 16044402051759, Int.ofNat 12286850286073, Int.ofNat 1627888587949,
    Int.negSucc 5284390092291, Int.ofNat 1477969175862, Int.ofNat 1922190732368, Int.ofNat 25551603658, Int.negSucc 345976870606, Int.ofNat 885610475761, Int.ofNat 895211349373, Int.negSucc 1069373838646,
    Int.negSucc 245313468027, Int.ofNat 301569696443, Int.negSucc 1210407572848, Int.negSucc 400411701965, Int.ofNat 609034034366, Int.negSucc 334611172347, Int.ofNat 31787663455, Int.ofNat 1027092166533,
    Int.ofNat 236022456535, Int.negSucc 368662946681, Int.ofNat 190338287485, Int.negSucc 14121502613, Int.negSucc 825434995712, Int.negSucc 539727593432, Int.ofNat 508468842373, Int.ofNat 800695210357,
    Int.ofNat 180417757041, Int.negSucc 354308177279, Int.negSucc 327420873631, Int.negSucc 61295741913, Int.ofNat 89162445203, Int.ofNat 79640806744, Int.ofNat 23960485475, Int.negSucc 5094904757,
    Int.negSucc 7789755190, Int.negSucc 2655887333, Int.ofNat 271511461, Int.ofNat 605038959, Int.ofNat 216880618, Int.negSucc 62585236, Int.negSucc 102670600, Int.negSucc 69481977,
    Int.negSucc 31247780, Int.negSucc 11558635, Int.negSucc 3476169, Int.negSucc 916907, Int.negSucc 206541, Int.negSucc 41629, Int.negSucc 7306, Int.negSucc 1156,
    Int.negSucc 161, Int.negSucc 20, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 1533647108449804105, Int.negSucc 4770830060252895731, Int.ofNat 8512188044614275888, Int.negSucc 11324827229923943123, Int.ofNat 11023897147239552087, Int.negSucc 7729165869093572082, Int.ofNat 3400189698517598615, Int.negSucc 116437691645046601,
    Int.negSucc 1271507761959353610, Int.ofNat 1211332285048384709, Int.negSucc 629061127987963644, Int.ofNat 164586432318312509, Int.ofNat 24362599071047421, Int.negSucc 44728537460202589, Int.ofNat 20820307771108147, Int.negSucc 4849496529181191,
    Int.ofNat 292987446880285, Int.ofNat 71299856511845, Int.ofNat 73290654434640, Int.negSucc 66753771522833, Int.ofNat 1864511690178, Int.ofNat 22527537795025, Int.negSucc 8560625718016, Int.negSucc 6918516286621,
    Int.ofNat 5944722833655, Int.ofNat 1204908666227, Int.negSucc 2781975557535, Int.ofNat 1900367615158, Int.ofNat 1247006008501, Int.negSucc 590074528670, Int.ofNat 498302211999, Int.negSucc 201102172266,
    Int.negSucc 371969237732, Int.negSucc 211439210094, Int.negSucc 943748484432, Int.negSucc 127222811700, Int.ofNat 370193303845, Int.negSucc 401953984181, Int.ofNat 241355169038, Int.ofNat 1010520382222,
    Int.ofNat 120779782925, Int.negSucc 346740992311, Int.ofNat 209655334506, Int.negSucc 53181049798, Int.negSucc 850703886449, Int.negSucc 491344486464, Int.ofNat 568728722624, Int.ofNat 781727744272,
    Int.ofNat 136357705970, Int.negSucc 367692420663, Int.negSucc 318960934653, Int.negSucc 46479654812, Int.ofNat 93869154513, Int.ofNat 76933976338, Int.ofNat 21589072784, Int.negSucc 6278934176,
    Int.negSucc 7599896521, Int.negSucc 2421341976, Int.ofNat 345270730, Int.ofNat 626554729, Int.ofNat 179986105, Int.negSucc 62285147, Int.negSucc 106724085, Int.negSucc 65978491,
    Int.negSucc 30163663, Int.negSucc 10691508, Int.negSucc 3237177, Int.negSucc 827221, Int.negSucc 186580, Int.negSucc 36577, Int.negSucc 6399, Int.negSucc 986,
    Int.negSucc 136, Int.negSucc 16, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 9641362231413347695, Int.ofNat 19419790216697327909, Int.negSucc 18956533738693268176, Int.ofNat 16292420119354309124, Int.negSucc 11033861473532635448, Int.ofNat 4741057935280968310, Int.ofNat 231192162850823465, Int.negSucc 2515810916709764599,
    Int.ofNat 2447373389440205477, Int.negSucc 1346761687195483021, Int.ofNat 363545615639875184, Int.ofNat 88752952772759895, Int.negSucc 149505581290082508, Int.ofNat 80239946460656270, Int.negSucc 23799494140906978, Int.ofNat 3055363476931282,
    Int.ofNat 313021226171027, Int.negSucc 19498432530251, Int.negSucc 145129654287053, Int.ofNat 60491401675386, Int.ofNat 21656011749552, Int.negSucc 31479521577783, Int.ofNat 3354207300110, Int.ofNat 10118189530442,
    Int.negSucc 4340839236102, Int.negSucc 2087382321983, Int.ofNat 2891457325946, Int.ofNat 1256245740254, Int.negSucc 1301137736006, Int.ofNat 677654788119, Int.ofNat 1270212406492, Int.negSucc 1235556426896,
    Int.negSucc 395354283715, Int.ofNat 316647642016, Int.negSucc 1144543502202, Int.negSucc 318040963914, Int.ofNat 565890892326, Int.negSucc 306040565326, Int.ofNat 175792194788, Int.ofNat 994146718634,
    Int.ofNat 107295724594, Int.negSucc 354311318874, Int.ofNat 215329448106, Int.negSucc 114020110163, Int.negSucc 864492661889, Int.negSucc 411222913091, Int.ofNat 618057408050, Int.ofNat 761852804759,
    Int.ofNat 85426093947, Int.negSucc 390990095253, Int.negSucc 301596556033, Int.negSucc 28782453531, Int.ofNat 98377226434, Int.ofNat 74129309581, Int.ofNat 17824249828, Int.negSucc 7207116757,
    Int.negSucc 7486808537, Int.negSucc 2107554732, Int.ofNat 482561092, Int.ofNat 592654918, Int.ofNat 169959741, Int.negSucc 80301329, Int.negSucc 103353513, Int.negSucc 64351146,
    Int.negSucc 27905174, Int.negSucc 9878712, Int.negSucc 2893963, Int.negSucc 734227, Int.negSucc 161277, Int.negSucc 31219, Int.negSucc 5333, Int.negSucc 806,
    Int.negSucc 109, Int.negSucc 13, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 9593986414604850517, Int.negSucc 18186570929277383753, Int.ofNat 15009865953291914362, Int.negSucc 9702460819184706191, Int.ofNat 3396534281210012145, Int.ofNat 1864168093061260447, Int.negSucc 4437239123059682399, Int.ofNat 4219191463123446854,
    Int.negSucc 2492370357900103236, Int.ofNat 776304697524641098, Int.ofNat 148124399931177320, Int.negSucc 342770785169022850, Int.ofNat 217652961076585154, Int.negSucc 78417497632855791, Int.ofNat 14015184916078368, Int.ofNat 685286828340562,
    Int.negSucc 660102124081879, Int.negSucc 190306454778926, Int.ofNat 203509332630041, Int.negSucc 28613641839181, Int.negSucc 52203856168813, Int.ofNat 31244264991467, Int.ofNat 7701476559056, Int.negSucc 15524218688343,
    Int.ofNat 2965207133466, Int.ofNat 5458807532021, Int.negSucc 2899390411872, Int.ofNat 185650305465, Int.ofNat 1811350011605, Int.ofNat 72432519850, Int.negSucc 220443852482, Int.negSucc 441507148224,
    Int.ofNat 68140743580, Int.negSucc 414713308728, Int.negSucc 1114185568030, Int.ofNat 196247356877, Int.ofNat 392442247943, Int.negSucc 504230174706, Int.ofNat 414154500942, Int.ofNat 1023652881929,
    Int.negSucc 54556793851, Int.negSucc 338779717781, Int.ofNat 239960056737, Int.negSucc 177933845103, Int.negSucc 882048654991, Int.negSucc 327546983542, Int.ofNat 695176483019, Int.ofNat 724976512964,
    Int.ofNat 15405246254, Int.negSucc 406277682724, Int.negSucc 282047569293, Int.negSucc 7653081188, Int.ofNat 103648824669, Int.ofNat 69234943221, Int.ofNat 14064988255, Int.negSucc 8520054142,
    Int.negSucc 7149804803, Int.negSucc 1712626865, Int.ofNat 571202962, Int.ofNat 598744499, Int.ofNat 125169362, Int.negSucc 85552826, Int.negSucc 104676316, Int.negSucc 60278032,
    Int.negSucc 25807901, Int.negSucc 8819944, Int.negSucc 2539689, Int.negSucc 628590, Int.negSucc 134934, Int.negSucc 25593, Int.negSucc 4240, Int.negSucc 629,
    Int.negSucc 81, Int.negSucc 10, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.negSucc 2965734494275638072, Int.ofNat 4893545850831018078, Int.negSucc 2014566456732572754, Int.negSucc 1864157172695189340, Int.ofNat 5283739804854005297, Int.negSucc 6807515883744669452, Int.ofNat 5978235681506833349, Int.negSucc 3640182033981889173,
    Int.ofNat 1240234680239140855, Int.ofNat 215838368063554226, Int.negSucc 622786894177533377, Int.ofNat 453791546650824715, Int.negSucc 191427527670223998, Int.ofNat 42956592438936750, Int.ofNat 504282949370980, Int.negSucc 2897883068111119,
    Int.ofNat 114323258403033, Int.ofNat 489912389063528, Int.negSucc 194692275404634, Int.negSucc 36746078400138, Int.ofNat 78280462348637, Int.negSucc 23713862521971, Int.negSucc 20225555946315, Int.ofNat 15944149665905,
    Int.ofNat 2724463802955, Int.negSucc 6826201050545, Int.ofNat 2103580321171, Int.ofNat 3571140928337, Int.negSucc 1976442035818, Int.negSucc 120616276904, Int.ofNat 1613944386422, Int.negSucc 1144899018305,
    Int.negSucc 635577604024, Int.ofNat 178314435946, Int.negSucc 922989646970, Int.negSucc 144707352778, Int.ofNat 408771361375, Int.negSucc 241829483426, Int.ofNat 421306824261, Int.ofNat 889861271638,
    Int.negSucc 90639207328, Int.negSucc 301449353205, Int.ofNat 234717248341, Int.negSucc 272368464208, Int.negSucc 883968420183, Int.negSucc 197892054996, Int.ofNat 753782850849, Int.ofNat 672031186837,
    Int.negSucc 54666258209, Int.negSucc 426491778269, Int.negSucc 253725865840, Int.ofNat 16700186327, Int.ofNat 106864156727, Int.ofNat 63917045314, Int.ofNat 9244062378, Int.negSucc 9506865607,
    Int.negSucc 6721717415, Int.negSucc 1308821898, Int.ofNat 721808830, Int.ofNat 546352595, Int.ofNat 100078046, Int.negSucc 101331564, Int.negSucc 101518631, Int.negSucc 56498078,
    Int.negSucc 23228180, Int.negSucc 7705317, Int.negSucc 2168460, Int.negSucc 518470, Int.negSucc 109496, Int.negSucc 19903, Int.negSucc 3257, Int.negSucc 458,
    Int.negSucc 58, Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]
]

private def c2_LHB_3_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 3187013180993336813, Int.ofNat 6784359311549619835, Int.negSucc 7752638147541916832, Int.ofNat 8560713716959163386, Int.negSucc 8349498278968130523, Int.ofNat 6690161910461728547, Int.negSucc 3998651366980163237, Int.ofNat 1317896268346479408,
    Int.ofNat 418984524847151185, Int.negSucc 975373002865172936, Int.ofNat 765281711271570300, Int.negSucc 362489584702950016, Int.ofNat 95832141122204274, Int.negSucc 1344481753118895, Int.negSucc 8240155156371104, Int.ofNat 1538792524813308,
    Int.ofNat 958870671298597, Int.negSucc 591132981484572, Int.ofNat 63916194024810, Int.ofNat 116266783395917, Int.negSucc 88650943708970, Int.ofNat 215678187070, Int.ofNat 35073134310208, Int.negSucc 14397187047014,
    Int.negSucc 7318749015166, Int.ofNat 8826024037345, Int.ofNat 73600042836, Int.negSucc 2465781058118, Int.ofNat 1411649076773, Int.ofNat 1510845724788, Int.negSucc 922974508131, Int.negSucc 1066140458211,
    Int.ofNat 643353964873, Int.negSucc 525196099678, Int.negSucc 1321897393314, Int.ofNat 542548807074, Int.ofNat 430690537142, Int.negSucc 562796798008, Int.ofNat 607927801040, Int.ofNat 962832566704,
    Int.negSucc 265188061860, Int.negSucc 292240807882, Int.ofNat 245259791631, Int.negSucc 358179186566, Int.negSucc 866033224389, Int.negSucc 74474822563, Int.ofNat 825146766680, Int.ofNat 604873682880,
    Int.negSucc 145428541157, Int.negSucc 433627855603, Int.negSucc 219145084997, Int.ofNat 41240791704, Int.ofNat 109819105799, Int.ofNat 56260793585, Int.ofNat 4568022478, Int.negSucc 10471218086,
    Int.negSucc 6135940817, Int.negSucc 789372879, Int.ofNat 787097514, Int.ofNat 522944886, Int.ofNat 51668392, Int.negSucc 109801308, Int.negSucc 98687941, Int.negSucc 51930057,
    Int.negSucc 20365636, Int.negSucc 6611510, Int.negSucc 1773503, Int.negSucc 419040, Int.negSucc 83721, Int.negSucc 15120, Int.negSucc 2311, Int.negSucc 324,
    Int.negSucc 38, Int.negSucc 4, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 4558598122271893121, Int.negSucc 8983475269080954025, Int.ofNat 8468423397865582160, Int.negSucc 7321299579944543886, Int.ofNat 5405992733838699412, Int.negSucc 2968590207583402775, Int.ofNat 648583312017220759, Int.ofNat 879787020629317538,
    Int.negSucc 1359032831087139905, Int.ofNat 1071798871933337886, Int.negSucc 545577222019563436, Int.ofNat 161065806884712067, Int.negSucc 4165357609413761, Int.negSucc 17582562116923880, Int.ofNat 4961238411756353, Int.ofNat 1612042855630776,
    Int.negSucc 1432309337829510, Int.ofNat 307875180574463, Int.ofNat 123047923152952, Int.negSucc 167693230639678, Int.ofNat 66414217308264, Int.ofNat 32194752492086, Int.negSucc 42759382514717, Int.ofNat 4215951440543,
    Int.ofNat 16024536429110, Int.negSucc 7681183930616, Int.negSucc 2378725286840, Int.ofNat 5761917001680, Int.negSucc 1089630464747, Int.negSucc 1540729265660, Int.ofNat 1338522638891, Int.negSucc 500916536888,
    Int.negSucc 810547701808, Int.negSucc 299437151326, Int.negSucc 489643309086, Int.ofNat 187958552000, Int.ofNat 77999649130, Int.negSucc 138118315464, Int.ofNat 767554808711, Int.ofNat 670432382872,
    Int.negSucc 341096042328, Int.negSucc 188325594435, Int.ofNat 219442273587, Int.negSucc 480815010079, Int.negSucc 831797538710, Int.ofNat 105638618378, Int.ofNat 870196828057, Int.ofNat 503072901498,
    Int.negSucc 225866879900, Int.negSucc 437056024580, Int.negSucc 177968957870, Int.ofNat 68281173287, Int.ofNat 108741590422, Int.ofNat 47967038044, Int.negSucc 539186115, Int.negSucc 11048980726,
    Int.negSucc 5301208738, Int.negSucc 355435490, Int.ofNat 901464396, Int.ofNat 446741246, Int.ofNat 13898670, Int.negSucc 119095985, Int.negSucc 94767616, Int.negSucc 46200918,
    Int.negSucc 17723203, Int.negSucc 5395481, Int.negSucc 1436869, Int.negSucc 316649, Int.negSucc 63258, Int.negSucc 10519, Int.negSucc 1617, Int.negSucc 204,
    Int.negSucc 24, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0
],
  [
    Int.negSucc 2399061763942267544, Int.ofNat 4523369465792848665, Int.negSucc 3707509137524618628, Int.ofNat 2417080270791076826, Int.negSucc 863443438420482830, Int.negSucc 572396932559341237, Int.ofNat 1477319800396192548, Int.negSucc 1652459956015070971,
    Int.ofNat 1251656237993261580, Int.negSucc 658151684996434541, Int.ofNat 206357366778530584, Int.negSucc 3584603749934225, Int.negSucc 29635693052567765, Int.ofNat 10176202515178158, Int.ofNat 2454958643462950, Int.negSucc 2940619845739968,
    Int.ofNat 758556061615621, Int.ofNat 137309595763792, Int.negSucc 242928768864886, Int.ofNat 161197776552122, Int.negSucc 17458593925810, Int.negSucc 66439005974395, Int.ofNat 40239776007972, Int.ofNat 9987359272289,
    Int.negSucc 18802524813032, Int.ofNat 4389559967277, Int.ofNat 6686227714491, Int.negSucc 3832213003369, Int.negSucc 1089093751191, Int.ofNat 3204723056373, Int.negSucc 902245293709, Int.negSucc 2049684362079,
    Int.ofNat 999617949074, Int.negSucc 367072257255, Int.negSucc 1392062220006, Int.ofNat 722584190734, Int.ofNat 455957029657, Int.negSucc 446610332374, Int.ofNat 755493304390, Int.ofNat 741278902887,
    Int.negSucc 449058561740, Int.negSucc 181498270711, Int.ofNat 179904699546, Int.negSucc 575115181047, Int.negSucc 739784405122, Int.ofNat 263287917510, Int.ofNat 898510667066, Int.ofNat 396073154720,
    Int.negSucc 321536253427, Int.negSucc 423819457996, Int.negSucc 127352942771, Int.ofNat 91029507067, Int.ofNat 106057030964, Int.ofNat 37690699936, Int.negSucc 5228067349, Int.negSucc 11157247864,
    Int.negSucc 4436657193, Int.ofNat 195626671, Int.ofNat 904131460, Int.ofNat 384867064, Int.negSucc 30278826, Int.negSucc 127105040, Int.negSucc 87147837, Int.negSucc 41295467,
    Int.negSucc 14538048, Int.negSucc 4413526, Int.negSucc 1078797, Int.negSucc 239301, Int.negSucc 43360, Int.negSucc 7311, Int.negSucc 997, Int.negSucc 129,
    Int.negSucc 13, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 36414789055979644, Int.ofNat 84090097209265543, Int.negSucc 512593428115820602, Int.ofNat 1084092992200353272, Int.negSucc 1595705671200315735, Int.ofNat 1831792685919986994, Int.negSucc 1676333760744345786, Int.ofNat 1201110626238421351,
    Int.negSucc 632518820278604861, Int.ofNat 200061697306662913, Int.ofNat 4784459805725972, Int.negSucc 40078150692020490, Int.ofNat 14817636307287331, Int.ofNat 3666748755217434, Int.negSucc 5071604401624996, Int.ofNat 1437534533050218,
    Int.ofNat 231997925359145, Int.negSucc 336654164169543, Int.ofNat 233127480429233, Int.negSucc 105934630239445, Int.negSucc 50023169611774, Int.ofNat 87482449543445, Int.negSucc 19886951062428, Int.negSucc 27959636508344,
    Int.ofNat 20976942421792, Int.ofNat 2081287502458, Int.negSucc 8333456620755, Int.ofNat 4342579408199, Int.ofNat 2089152596019, Int.negSucc 2493897705471, Int.negSucc 331539234624, Int.ofNat 602883268432,
    Int.negSucc 538043928586, Int.negSucc 1176992712480, Int.ofNat 47738769209, Int.ofNat 718476180113, Int.negSucc 376982251548, Int.negSucc 16160448701, Int.ofNat 1134073178376, Int.ofNat 324825089362,
    Int.negSucc 582740860649, Int.negSucc 20948560838, Int.ofNat 125994952842, Int.negSucc 694727821405, Int.negSucc 641817650891, Int.ofNat 470924783375, Int.ofNat 897704924938, Int.ofNat 239766497975,
    Int.negSucc 394339379057, Int.negSucc 395452181504, Int.negSucc 75640376122, Int.ofNat 113809989247, Int.ofNat 98095204480, Int.ofNat 26945012943, Int.negSucc 9436718063, Int.negSucc 10897326752,
    Int.negSucc 3242814115, Int.ofNat 560794086, Int.ofNat 930965936, Int.ofNat 290259086, Int.negSucc 73460626, Int.negSucc 126298638, Int.negSucc 81677627, Int.negSucc 34374192,
    Int.negSucc 12111028, Int.negSucc 3311273, Int.negSucc 820254, Int.negSucc 162379, Int.negSucc 30076, Int.negSucc 4428, Int.negSucc 624, Int.negSucc 67,
    Int.negSucc 7, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 865695897565685228, Int.negSucc 1753742461991481487, Int.ofNat 1795223680895337234, Int.negSucc 1788564176379393466, Int.ofNat 1655030340238992838, Int.negSucc 1352913411098387448, Int.ofNat 920778218611033207, Int.negSucc 474525386772387299,
    Int.ofNat 142165638683054861, Int.ofNat 18024325194617213, Int.negSucc 43061759523328625, Int.ofNat 15419406512148438, Int.ofNat 5446817176803354, Int.negSucc 7215802452553271, Int.ofNat 2144803462967891, Int.ofNat 458928789319504,
    Int.negSucc 505057413641989, Int.ofNat 252438422067592, Int.negSucc 187251213126937, Int.ofNat 27408848465552, Int.ofNat 112592488727029, Int.negSucc 79778133883078, Int.negSucc 14335734780740, Int.ofNat 40379730456898,
    Int.negSucc 10833643539692, Int.negSucc 10265952096311, Int.ofNat 10838633899677, Int.negSucc 372378468771, Int.negSucc 4935923270043, Int.ofNat 3214213363413, Int.ofNat 430206743831, Int.negSucc 2681267623608,
    Int.ofNat 532895337491, Int.ofNat 71218784255, Int.negSucc 972016805859, Int.ofNat 521652876847, Int.ofNat 373761423288, Int.negSucc 5635992874, Int.ofNat 777996765622, Int.ofNat 280662215282,
    Int.negSucc 518770702539, Int.negSucc 3375325930, Int.negSucc 3502820656, Int.negSucc 767968722902, Int.negSucc 440367494205, Int.ofNat 636200120506, Int.ofNat 836680129100, Int.ofNat 95869900106,
    Int.negSucc 465598289024, Int.negSucc 351708243294, Int.negSucc 14785789826, Int.ofNat 127569646614, Int.ofNat 87425936524, Int.ofNat 15468405126, Int.negSucc 12881268856, Int.negSucc 9828001132,
    Int.negSucc 2215171086, Int.ofNat 1001370051, Int.ofNat 848022050, Int.ofNat 194521913, Int.negSucc 103026889, Int.negSucc 129909356, Int.negSucc 69989770, Int.negSucc 29498586,
    Int.negSucc 9139403, Int.negSucc 2549695, Int.negSucc 553671, Int.negSucc 112959, Int.negSucc 17964, Int.negSucc 2755, Int.negSucc 321, Int.negSucc 36,
    Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 683384925835686715, Int.ofNat 1336786477647364874, Int.negSucc 1241652915101765688, Int.ofNat 1071858819578347409, Int.negSucc 829065228397437540, Int.ofNat 541997469138278061, Int.negSucc 267754892388795527, Int.ofNat 68345466366264933,
    Int.ofNat 26053899813286144, Int.negSucc 35550243533241841, Int.ofNat 10677343821692370, Int.ofNat 7367226511108602, Int.negSucc 8332267427812370, Int.ofNat 2457324079180841, Int.ofNat 772791059061058, Int.negSucc 722825310415057,
    Int.ofNat 218970041462225, Int.negSucc 208090275332368, Int.ofNat 143106084828753, Int.ofNat 83983856988781, Int.negSucc 153037250899779, Int.ofNat 36597543161292, Int.ofNat 53217258630912, Int.negSucc 38605654607048,
    Int.negSucc 1907965230034, Int.ofNat 16282224217501, Int.negSucc 6669348336116, Int.negSucc 2852186646347, Int.ofNat 5159586496360, Int.negSucc 932602775479, Int.negSucc 3186439375240, Int.ofNat 1210915071185,
    Int.ofNat 490665042156, Int.negSucc 2030618023252, Int.ofNat 357409005933, Int.ofNat 1297919116039, Int.negSucc 689262245027, Int.ofNat 93287205030, Int.ofNat 1299246877319, Int.negSucc 87022773708,
    Int.negSucc 691784333295, Int.ofNat 137168508999, Int.negSucc 87681021390, Int.negSucc 812510716607, Int.negSucc 261445447896, Int.ofNat 809053577297, Int.ofNat 756581642922, Int.negSucc 95137959657,
    Int.negSucc 503833648856, Int.negSucc 282919467248, Int.ofNat 38257156459, Int.ofNat 137389619280, Int.ofNat 71996185411, Int.ofNat 4274611614, Int.negSucc 14881232822, Int.negSucc 8579331475,
    Int.negSucc 904246049, Int.ofNat 1185915816, Int.ofNat 759586108, Int.ofNat 100809290, Int.negSucc 140432291, Int.negSucc 117800674, Int.negSucc 62955299, Int.negSucc 22572331,
    Int.negSucc 7182099, Int.negSucc 1720916, Int.negSucc 388310, Int.negSucc 66840, Int.negSucc 11175, Int.negSucc 1391, Int.negSucc 173, Int.negSucc 15,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 289184106500541428, Int.negSucc 552650987051437853, Int.ofNat 478270132264644178, Int.negSucc 364963048210452369, Int.ofNat 231914775418638474, Int.negSucc 106803921073992067, Int.ofNat 17389388385119255, Int.ofNat 22323303331395064,
    Int.negSucc 20968719778341792, Int.ofNat 3328136684240724, Int.ofNat 8264403972079946, Int.negSucc 7711444672036526, Int.ofNat 2119559857010767, Int.ofNat 1005058220717007, Int.negSucc 849595411556879, Int.ofNat 159157706845291,
    Int.negSucc 183598501533407, Int.ofNat 267037639865533, Int.negSucc 7579120700142, Int.negSucc 207126795594560, Int.ofNat 123483310044045, Int.ofNat 42123566539275, Int.negSucc 75217592702127, Int.ofNat 19146177668571,
    Int.ofNat 20856588922900, Int.negSucc 17597461277437, Int.ofNat 3057123992311, Int.ofNat 6529237911248, Int.negSucc 5637547015163, Int.negSucc 340768878641, Int.ofNat 2123738850983, Int.negSucc 1592233736884,
    Int.negSucc 967817159364, Int.ofNat 366673850058, Int.ofNat 234615750610, Int.negSucc 53499687445, Int.ofNat 56457407849, Int.ofNat 757503285244, Int.ofNat 629268871610, Int.negSucc 387974001091,
    Int.negSucc 409370604779, Int.ofNat 183029386361, Int.negSucc 306637239881, Int.negSucc 818516371424, Int.ofNat 46254788985, Int.ofNat 926958062758, Int.ofNat 573405281948, Int.negSucc 249457061074,
    Int.negSucc 513443616803, Int.negSucc 208155064374, Int.ofNat 94444357600, Int.ofNat 135297377272, Int.ofNat 53972575522, Int.negSucc 5628422119, Int.negSucc 15922229506, Int.negSucc 6454998404,
    Int.ofNat 14770580, Int.ofNat 1376051386, Int.ofNat 604456690, Int.negSucc 6906188, Int.negSucc 146543281, Int.negSucc 114668201, Int.negSucc 49394109, Int.negSucc 18281735,
    Int.negSucc 4875244, Int.negSucc 1223805, Int.negSucc 228628, Int.negSucc 41740, Int.negSucc 5563, Int.negSucc 747, Int.negSucc 69, Int.negSucc 7,
    Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 73099079942194907, Int.ofNat 135627030496033972, Int.negSucc 106605773577786288, Int.ofNat 66831653996690382, Int.negSucc 27436988135565093, Int.negSucc 543375565934145, Int.ofNat 11147993306559997, Int.negSucc 7026954598508236,
    Int.negSucc 2271244037991749, Int.ofNat 7365743239045845, Int.negSucc 5707227654911544, Int.ofNat 1380987084375879, Int.ofNat 980716075994372, Int.negSucc 784815608399712, Int.ofNat 135025620498221, Int.negSucc 200114131996436,
    Int.ofNat 384699842872137, Int.negSucc 120929302959880, Int.negSucc 236986948934018, Int.ofNat 234951944860496, Int.negSucc 5422088912911, Int.negSucc 109373653776503, Int.ofNat 57412788994087, Int.ofNat 16523986791889,
    Int.negSucc 29119032621609, Int.ofNat 10648590549354, Int.ofNat 6200144550638, Int.negSucc 9326871438307, Int.ofNat 3003528262983, Int.ofNat 3183309726333, Int.negSucc 4648296772847, Int.ofNat 49362244253,
    Int.ofNat 1694040559978, Int.negSucc 1827969415874, Int.ofNat 140183585021, Int.ofNat 1437859390248, Int.negSucc 435584294637, Int.ofNat 207290668116, Int.ofNat 938872691334, Int.negSucc 430488266903,
    Int.negSucc 519800775947, Int.ofNat 165159899544, Int.negSucc 413578437264, Int.negSucc 687353595646, Int.ofNat 289225178903, Int.ofNat 965486356917, Int.ofNat 400366809619, Int.negSucc 418485827893,
    Int.negSucc 490026824008, Int.negSucc 107627558825, Int.ofNat 132936922294, Int.ofNat 125697018353, Int.ofNat 34079025590, Int.negSucc 14080468577, Int.negSucc 14926308493, Int.negSucc 4556355248,
    Int.ofNat 1055967897, Int.ofNat 1316695491, Int.ofNat 420985229, Int.negSucc 71749394, Int.negSucc 167578396, Int.negSucc 93911311, Int.negSucc 41800361, Int.negSucc 12565984,
    Int.negSucc 3538664, Int.negSucc 720272, Int.negSucc 143962, Int.negSucc 20572, Int.negSucc 2984, Int.negSucc 291, Int.negSucc 30, Int.negSucc 2,
    Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r3_e0_p2 : List (List Int) := [
  [
    Int.ofNat 10900252323823018, Int.negSucc 19288408568153351, Int.ofNat 12831581212321709, Int.negSucc 5242239936307016, Int.negSucc 196419900236109, Int.ofNat 1442857957870460, Int.ofNat 972611481238273, Int.negSucc 4213304794949131,
    Int.ofNat 5274673946418464, Int.negSucc 3470642211961867, Int.ofNat 721909838051489, Int.ofNat 740624409113956, Int.negSucc 638282436680435, Int.ofNat 237192848350034, Int.negSucc 329078762842607, Int.ofNat 479963020979190,
    Int.negSucc 182491028327815, Int.negSucc 270637257099076, Int.ofNat 346400707737340, Int.negSucc 73418601360371, Int.negSucc 137579595465428, Int.ofNat 112963635420487, Int.negSucc 1428750620978, Int.negSucc 41876715240184,
    Int.ofNat 24247921057028, Int.ofNat 1384724017041, Int.negSucc 10041611292508, Int.ofNat 6923308492109, Int.ofNat 477540159846, Int.negSucc 5199180839535, Int.ofNat 1371856152909, Int.ofNat 1546324547812,
    Int.negSucc 2314052300054, Int.negSucc 115674265489, Int.ofNat 1828047198299, Int.negSucc 522821233951, Int.negSucc 451277790017, Int.ofNat 1439117681738, Int.ofNat 329230750156, Int.negSucc 989151807116,
    Int.negSucc 157518794625, Int.ofNat 229064609539, Int.negSucc 615509128157, Int.negSucc 575476882294, Int.ofNat 612325227762, Int.ofNat 962330227581, Int.ofNat 115773342059, Int.negSucc 529839699685,
    Int.negSucc 412445061190, Int.negSucc 18753837940, Int.ofNat 163726091290, Int.ofNat 105659399488, Int.ofNat 13649827978, Int.negSucc 19211413827, Int.negSucc 13254184917, Int.negSucc 2061657842,
    Int.ofNat 1550493404, Int.ofNat 1201520776, Int.ofNat 250065042, Int.negSucc 159432548, Int.negSucc 148655457, Int.negSucc 84862682, Int.negSucc 29346639, Int.negSucc 9384392,
    Int.negSucc 2092359, Int.negSucc 459507, Int.negSucc 70522, Int.negSucc 11060, Int.negSucc 1145, Int.negSucc 126, Int.negSucc 8, Int.negSucc 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2208109505608085, Int.ofNat 4086161904685247, Int.negSucc 3342424650175099, Int.ofNat 2739838148416306, Int.negSucc 2726730235622085, Int.ofNat 3222500137166482, Int.negSucc 3589375331887409, Int.ofNat 3119044825598644,
    Int.negSucc 1749258558184425, Int.ofNat 219993193124467, Int.ofNat 615761118407859, Int.negSucc 661268945661865, Int.ofNat 498593850365163, Int.negSucc 523350537702203, Int.ofNat 494002800665484, Int.negSucc 121757406131250,
    Int.negSucc 344633700384626, Int.ofNat 433659972111875, Int.negSucc 127908187535766, Int.negSucc 161164518539565, Int.ofNat 173037798814392, Int.negSucc 28106453464684, Int.negSucc 55908734599512, Int.ofNat 43853745609618,
    Int.negSucc 5294159756681, Int.negSucc 11871737526351, Int.ofNat 12164243998876, Int.negSucc 4755277327952, Int.negSucc 4216551138204, Int.ofNat 4871991390002, Int.negSucc 1536469846914, Int.negSucc 2246219299824,
    Int.ofNat 1336006229794, Int.ofNat 128975482177, Int.negSucc 312068309083, Int.ofNat 569773076279, Int.ofNat 520067554810, Int.ofNat 404353109096, Int.negSucc 82391460917, Int.negSucc 565109712243,
    Int.negSucc 45433750765, Int.negSucc 34502712133, Int.negSucc 714525460745, Int.negSucc 216150417869, Int.ofNat 843211108394, Int.ofNat 777105320384, Int.negSucc 114664279859, Int.negSucc 594384545155,
    Int.negSucc 319348808441, Int.ofNat 80856970666, Int.ofNat 171286570938, Int.ofNat 78172113194, Int.negSucc 4053777700, Int.negSucc 22071871142, Int.negSucc 9726141261, Int.negSucc 305488519,
    Int.ofNat 1979115554, Int.ofNat 947418389, Int.ofNat 41334895, Int.negSucc 173767767, Int.negSucc 149509205, Int.negSucc 61599743, Int.negSucc 22783871, Int.negSucc 5606399,
    Int.negSucc 1359627, Int.negSucc 224616, Int.negSucc 38139, Int.negSucc 4190, Int.negSucc 492, Int.negSucc 33, Int.negSucc 2, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1506435450822246, Int.negSucc 2953093007930283, Int.ofNat 2797583217137566, Int.negSucc 2596263163503943, Int.ofNat 2334418252362210, Int.negSucc 1921445947362185, Int.ofNat 1259207302933187, Int.negSucc 408870089862214,
    Int.negSucc 377685363354636, Int.ofNat 817207006532453, Int.negSucc 870450853469578, Int.ofNat 736344534992846, Int.negSucc 578572050066636, Int.ofNat 326144409419695, Int.ofNat 88388982541164, Int.negSucc 458169771631337,
    Int.ofNat 467999304754088, Int.negSucc 129083280861606, Int.negSucc 193153664530098, Int.ofNat 225714872895549, Int.negSucc 56500547039696, Int.negSucc 67292847214356, Int.ofNat 65196333128410, Int.negSucc 12849412216997,
    Int.negSucc 14332664624109, Int.ofNat 15901383387026, Int.negSucc 7883593406239, Int.negSucc 2724842680547, Int.ofNat 7392387309194, Int.negSucc 4761786532887, Int.negSucc 2638144493246, Int.ofNat 3726291336609,
    Int.negSucc 1399032848731, Int.negSucc 1088796412769, Int.ofNat 2334038862019, Int.negSucc 203632899259, Int.negSucc 672165074852, Int.ofNat 1265389452096, Int.negSucc 67251758564, Int.negSucc 1024684320468,
    Int.ofNat 63718486489, Int.negSucc 32577797871, Int.negSucc 679747368503, Int.ofNat 33710023261, Int.ofNat 988923615015, Int.ofNat 602043813578, Int.negSucc 392442666042, Int.negSucc 600911143343,
    Int.negSucc 170193176527, Int.ofNat 149373961467, Int.ofNat 161733865183, Int.ofNat 47159398271, Int.negSucc 18937636380, Int.negSucc 20760817632, Int.negSucc 6435070168, Int.ofNat 1555926292,
    Int.ofNat 1904131526, Int.ofNat 616649153, Int.negSucc 70209636, Int.negSucc 217007418, Int.negSucc 114431775, Int.negSucc 50441656, Int.negSucc 13846120, Int.negSucc 3733652,
    Int.negSucc 665998, Int.negSucc 122634, Int.negSucc 14309, Int.negSucc 1796, Int.negSucc 124, Int.negSucc 10, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 447265274543799, Int.ofNat 841090115487720, Int.negSucc 689133183092245, Int.ofNat 444186809652059, Int.negSucc 121538656546355, Int.negSucc 259461873480195, Int.ofNat 637971564320017, Int.negSucc 922403062376974,
    Int.ofNat 1016930590577659, Int.negSucc 903659301670670, Int.ofNat 644463691945542, Int.negSucc 323259891906866, Int.negSucc 26708857793241, Int.ofNat 356836580024546, Int.negSucc 528927754349314, Int.ofNat 402669526828863,
    Int.negSucc 48916447434349, Int.negSucc 242852722408994, Int.ofNat 257422466451834, Int.negSucc 70216676273371, Int.negSucc 79952131655845, Int.ofNat 87821276244995, Int.negSucc 23179797888053, Int.negSucc 15661286101073,
    Int.ofNat 18897150353662, Int.negSucc 10313724367198, Int.ofNat 774113339163, Int.ofNat 5935500192850, Int.negSucc 7012313777095, Int.negSucc 658465109257, Int.ofNat 4052934415349, Int.negSucc 2184162266908,
    Int.negSucc 1250374181721, Int.ofNat 2452375504675, Int.negSucc 115975612147, Int.negSucc 1000949572076, Int.ofNat 1442752206334, Int.ofNat 628189683545, Int.negSucc 1239140710623, Int.negSucc 450609044572,
    Int.ofNat 416822366398, Int.negSucc 378502221905, Int.negSucc 689498998739, Int.ofNat 491605322925, Int.ofNat 1073213489961, Int.ofNat 213570277673, Int.negSucc 580360924586, Int.negSucc 503147402700,
    Int.negSucc 39532333842, Int.ofNat 201643046006, Int.ofNat 133578108639, Int.ofNat 14354386803, Int.negSucc 27127618178, Int.negSucc 17752826940, Int.negSucc 2243769777, Int.ofNat 2362908095,
    Int.ofNat 1664767519, Int.ofNat 330237861, Int.negSucc 220777553, Int.negSucc 182188258, Int.negSucc 101075590, Int.negSucc 31451379, Int.negSucc 9520752, Int.negSucc 1841105,
    Int.negSucc 368521, Int.negSucc 45705, Int.negSucc 6128, Int.negSucc 442, Int.negSucc 36, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 361183937749650, Int.ofNat 740035464556562, Int.negSucc 791687630677999, Int.ofNat 858750218505890, Int.negSucc 921043573772324, Int.ofNat 942839718691308, Int.negSucc 892311960013585, Int.ofNat 740007112150521,
    Int.negSucc 491601280512290, Int.ofNat 182376023039106, Int.ofNat 124179190903014, Int.negSucc 370892822119029, Int.ofNat 499107933415495, Int.negSucc 454507352675426, Int.ofNat 224413670285874, Int.ofNat 87643403136482,
    Int.negSucc 284966363300670, Int.ofNat 246675166594116, Int.negSucc 51579344263026, Int.negSucc 98095546466264, Int.ofNat 105470773855488, Int.negSucc 30635165580528, Int.negSucc 19537733217879, Int.ofNat 24471967452018,
    Int.negSucc 13702526403373, Int.ofNat 4230309044425, Int.ofNat 3827254486250, Int.negSucc 9565133911083, Int.ofNat 4241458821945, Int.ofNat 2519908697661, Int.negSucc 4434769401228, Int.ofNat 922257723542,
    Int.ofNat 1527168303166, Int.negSucc 801584602713, Int.ofNat 549160229631, Int.ofNat 797635161748, Int.ofNat 3932637109, Int.negSucc 130185824034, Int.negSucc 502798000858, Int.negSucc 232883559772,
    Int.ofNat 59161052762, Int.negSucc 536513576821, Int.negSucc 263606119655, Int.ofNat 805527689300, Int.ofNat 852125177320, Int.negSucc 91192589686, Int.negSucc 682932714253, Int.negSucc 381620346720,
    Int.ofNat 109379010455, Int.ofNat 214403571000, Int.ofNat 89773912315, Int.negSucc 12268562847, Int.negSucc 30417410233, Int.negSucc 11679473274, Int.ofNat 558472189, Int.ofNat 2886387400,
    Int.ofNat 1207388204, Int.negSucc 16603672, Int.negSucc 229143465, Int.negSucc 180751962, Int.negSucc 65426131, Int.negSucc 22539972, Int.negSucc 4750506, Int.negSucc 1036936,
    Int.negSucc 136866, Int.negSucc 19597, Int.negSucc 1479, Int.negSucc 127, Int.negSucc 3, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 310323151017696, Int.negSucc 610600627835476, Int.ofNat 574512828670318, Int.negSucc 510751014742705, Int.ofNat 408973971466479, Int.negSucc 268837966628039, Int.ofNat 90753137683696, Int.ofNat 105317841633824,
    Int.negSucc 290761639592966, Int.ofNat 423058984527487, Int.negSucc 467311989684288, Int.ofNat 401468164974462, Int.negSucc 230569561851948, Int.negSucc 1628555090432, Int.ofNat 207201766086532, Int.negSucc 280262126662163,
    Int.ofNat 186565879765963, Int.negSucc 5950708115196, Int.negSucc 113748306250058, Int.ofNat 107557412275314, Int.negSucc 28855895354477, Int.negSucc 25182912089806, Int.ofNat 29488980797065, Int.negSucc 14725082663329,
    Int.ofNat 4566232326690, Int.ofNat 3033779272247, Int.negSucc 10829744552743, Int.ofNat 7906998940309, Int.ofNat 963418972501, Int.negSucc 7354861209552, Int.ofNat 3815785346857, Int.ofNat 1579262863740,
    Int.negSucc 2699794363710, Int.ofNat 2161557776683, Int.ofNat 828425481188, Int.negSucc 1527722739093, Int.ofNat 1039995213809, Int.ofNat 431456421769, Int.negSucc 1371358404029, Int.negSucc 175525817771,
    Int.ofNat 294422111373, Int.negSucc 525588276937, Int.negSucc 61716381027, Int.ofNat 1002559332075, Int.ofNat 668290185082, Int.negSucc 470983434281, Int.negSucc 702912205602, Int.negSucc 161300734380,
    Int.ofNat 205952361443, Int.ofNat 191802842672, Int.ofNat 42911847979, Int.negSucc 32427864945, Int.negSucc 26523978294, Int.negSucc 6109590126, Int.ofNat 3132434249, Int.ofNat 2559372581,
    Int.ofNat 619530900, Int.negSucc 161193108, Int.negSucc 280305521, Int.negSucc 123652198, Int.negSucc 49485973, Int.negSucc 11448550, Int.negSucc 2736549, Int.negSucc 385018,
    Int.negSucc 58883, Int.negSucc 4646, Int.negSucc 418, Int.negSucc 12, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 64571158166598, Int.negSucc 140285554547207, Int.ofNat 170802264098539, Int.negSucc 219517882858219, Int.ofNat 278390688726237, Int.negSucc 338775724521884, Int.ofNat 384507842870411, Int.negSucc 399116961797703,
    Int.ofNat 365505255976297, Int.negSucc 275928790394419, Int.ofNat 137244263715734, Int.ofNat 25468168276789, Int.negSucc 168431689359069, Int.ofNat 243325337453689, Int.negSucc 213792579732241, Int.ofNat 95094380814384,
    Int.ofNat 45579729107033, Int.negSucc 118024420090107, Int.ofNat 94398934019090, Int.negSucc 20523041122605, Int.negSucc 27552457406063, Int.ofNat 30389291370462, Int.negSucc 14156158493867, Int.ofNat 4517001541548,
    Int.ofNat 882702158533, Int.negSucc 9343020772807, Int.ofNat 9473320706721, Int.negSucc 1635911179522, Int.negSucc 7525170846608, Int.ofNat 5695743556423, Int.ofNat 1342225037402, Int.negSucc 3811036350621,
    Int.ofNat 2353384856588, Int.ofNat 1278284131053, Int.negSucc 1888740740829, Int.ofNat 1161414324758, Int.ofNat 1114282485441, Int.negSucc 1627443419389, Int.negSucc 773339945580, Int.ofNat 705479196956,
    Int.negSucc 155197302853, Int.negSucc 730101256149, Int.ofNat 516183440122, Int.ofNat 1161062961475, Int.ofNat 133056978548, Int.negSucc 725140045175, Int.negSucc 532231606841, Int.ofNat 22255181651,
    Int.ofNat 261659588750, Int.ofNat 143439934316, Int.negSucc 4356749238, Int.negSucc 40216179852, Int.negSucc 19671151119, Int.ofNat 92060514, Int.ofNat 3839092835, Int.ofNat 1908932561,
    Int.ofNat 198887759, Int.negSucc 351321877, Int.negSucc 209148557, Int.negSucc 100497184, Int.negSucc 25773946, Int.negSucc 6783387, Int.negSucc 1019298, Int.negSucc 166549,
    Int.negSucc 13729, Int.negSucc 1294, Int.negSucc 39, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 153475121056137, Int.ofNat 305229722569671, Int.negSucc 300652710755141, Int.ofNat 288769294074823, Int.negSucc 266627640024825, Int.ofNat 228033050517222, Int.negSucc 170188713884726, Int.ofNat 91962623568065,
    Int.ofNat 650673937046, Int.negSucc 94303960241145, Int.ofNat 169654303340722, Int.negSucc 203592676700781, Int.ofNat 182701768403514, Int.negSucc 106220777512884, Int.ofNat 3837770809033, Int.ofNat 82476587452732,
    Int.negSucc 107449215758241, Int.ofNat 71487584019429, Int.negSucc 9021355417575, Int.negSucc 28280029113971, Int.ofNat 29976193908981, Int.negSucc 15968683421208, Int.ofNat 6566220730531, Int.negSucc 1403211292090,
    Int.negSucc 8502466006827, Int.ofNat 12193696650266, Int.negSucc 5909352542184, Int.negSucc 5766743614278, Int.ofNat 7851150638537, Int.negSucc 1530784591784, Int.negSucc 3293657638313, Int.ofNat 2859172474353,
    Int.ofNat 495872499660, Int.negSucc 736628891710, Int.ofNat 1017102455757, Int.ofNat 202810350945, Int.negSucc 763691992804, Int.negSucc 548107287478, Int.negSucc 8248686013, Int.ofNat 104903504751,
    Int.negSucc 491709523129, Int.negSucc 129098469794, Int.ofNat 921820944566, Int.ofNat 781633890272, Int.negSucc 268403536148, Int.negSucc 786495651630, Int.negSucc 345271047470, Int.ofNat 210074563621,
    Int.ofNat 258865967572, Int.ofNat 71354519294, Int.negSucc 37131586031, Int.negSucc 38616478700, Int.negSucc 9319179238, Int.ofNat 3512533855, Int.ofNat 3836393440, Int.ofNat 1100776807,
    Int.negSucc 271918046, Int.negSucc 306853213, Int.negSucc 187890323, Int.negSucc 54178044, Int.negSucc 15813320, Int.negSucc 2543736, Int.negSucc 444242, Int.negSucc 38240,
    Int.negSucc 3766, Int.negSucc 116, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 17417055213757, Int.negSucc 30116249308937, Int.ofNat 16503214320211, Int.ofNat 6281346560659, Int.negSucc 36528829862300, Int.ofNat 72952151210859, Int.negSucc 110026343823163, Int.ofNat 142965539546079,
    Int.negSucc 161337859047724, Int.ofNat 159501517509368, Int.negSucc 129081335602865, Int.ofNat 75433023309864, Int.negSucc 5709175179164, Int.negSucc 55568181670334, Int.ofNat 90706177670216, Int.negSucc 82582279433164,
    Int.ofNat 43392893294137, Int.ofNat 3800343735803, Int.negSucc 29599892195841, Int.ofNat 29786082577689, Int.negSucc 18152982720484, Int.ofNat 7817106552975, Int.negSucc 40069123168, Int.negSucc 10797583220829,
    Int.ofNat 15420788909348, Int.negSucc 8797429644291, Int.negSucc 5800966107302, Int.ofNat 11048340772006, Int.negSucc 5283339441405, Int.negSucc 2930404960661, Int.ofNat 5308887740551, Int.negSucc 1472136944645,
    Int.negSucc 199266465231, Int.ofNat 1856012660069, Int.negSucc 1486468424471, Int.ofNat 11578977183, Int.ofNat 790524249021, Int.negSucc 1229215701722, Int.negSucc 434775085786, Int.ofNat 460381551523,
    Int.negSucc 263146590957, Int.ofNat 44719347126, Int.ofNat 998646714807, Int.ofNat 530568793273, Int.negSucc 685825939887, Int.negSucc 761091840380, Int.negSucc 28720918683, Int.ofNat 314092723404,
    Int.ofNat 192404289749, Int.ofNat 4902862096, Int.negSucc 54234962215, Int.negSucc 27245304852, Int.negSucc 1153462693, Int.ofNat 5742556672, Int.ofNat 2769802974, Int.ofNat 184914112,
    Int.negSucc 360528717, Int.negSucc 320610848, Int.negSucc 106192676, Int.negSucc 34704985, Int.negSucc 5993048, Int.negSucc 1119259, Int.negSucc 100550, Int.negSucc 10337,
    Int.negSucc 326, Int.negSucc 11, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 62183046300491, Int.negSucc 124666295494238, Int.ofNat 127551573949828, Int.negSucc 129446451509342, Int.ofNat 130935068060658, Int.negSucc 126851120003400, Int.ofNat 117143025392019, Int.negSucc 96451498995001,
    Int.ofNat 66935614621017, Int.negSucc 27012831144672, Int.negSucc 14626509050636, Int.ofNat 52928672081958, Int.negSucc 74424774307327, Int.ofNat 75393962700056, Int.negSucc 52376016223934, Int.ofNat 18076860108148,
    Int.ofNat 14600589035374, Int.negSucc 30302280380295, Int.ofNat 29130580914707, Int.negSucc 18372372705414, Int.ofNat 6657979454550, Int.ofNat 3641759968041, Int.negSucc 14137453072191, Int.ofNat 16303127495982,
    Int.negSucc 8493227168252, Int.negSucc 7291709646014, Int.ofNat 13250110217510, Int.negSucc 6759449764942, Int.negSucc 3543450224588, Int.ofNat 7771912113514, Int.negSucc 2825795146281, Int.negSucc 1232442806111,
    Int.ofNat 3176527260995, Int.negSucc 1942023782752, Int.negSucc 133498646885, Int.ofNat 1859712526204, Int.negSucc 1760490840216, Int.negSucc 1325057454355, Int.ofNat 1142822474197, Int.ofNat 187297918240,
    Int.negSucc 772250198772, Int.ofNat 623946852135, Int.ofNat 1205604052622, Int.negSucc 176168568109, Int.negSucc 967483475966, Int.negSucc 423065183514, Int.ofNat 212178238939, Int.ofNat 318644352544,
    Int.ofNat 103504860160, Int.negSucc 48841622330, Int.negSucc 51714695646, Int.negSucc 13569501985, Int.ofNat 5846494149, Int.ofNat 5173438465, Int.ofNat 1350132948, Int.negSucc 241407380,
    Int.negSucc 491179864, Int.negSucc 193581595, Int.negSucc 71768613, Int.negSucc 13348468, Int.negSucc 2667587, Int.negSucc 249958, Int.negSucc 26797, Int.negSucc 863,
    Int.negSucc 30, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30992333151312, Int.ofNat 60991673356964, Int.negSucc 55270746080740, Int.ofNat 47241702372758, Int.negSucc 33864756420517, Int.ofNat 18029135634591, Int.ofNat 2758263221498, Int.negSucc 23699985063846,
    Int.ofNat 45593807426328, Int.negSucc 60980186723911, Int.ofNat 69689848518876, Int.negSucc 64469707920951, Int.ofNat 49006520992173, Int.negSucc 22504396829123, Int.negSucc 3906386435006, Int.ofNat 25363194317569,
    Int.negSucc 33097993987809, Int.ofNat 29057603582183, Int.negSucc 17315740033108, Int.ofNat 2983230378034, Int.ofNat 8519281781018, Int.negSucc 17702109834227, Int.ofNat 16166226994507, Int.negSucc 6662634693673,
    Int.negSucc 8232709655541, Int.ofNat 13777032917865, Int.negSucc 6872295156125, Int.negSucc 3689588565437, Int.ofNat 8122127742739, Int.negSucc 3188954865236, Int.negSucc 1844743536210, Int.ofNat 3566989169890,
    Int.negSucc 1064348241697, Int.negSucc 443632408507, Int.ofNat 1323637658363, Int.negSucc 1357636499112, Int.negSucc 1305518489939, Int.ofNat 826228018511, Int.ofNat 471574188532, Int.negSucc 797511172636,
    Int.ofNat 62210124189, Int.ofNat 1253758331754, Int.ofNat 485614471871, Int.negSucc 726585650700, Int.negSucc 807825694945, Int.negSucc 107086306825, Int.ofNat 370649205875, Int.ofNat 253615954602,
    Int.ofNat 557018894, Int.negSucc 73031838035, Int.negSucc 36098506817, Int.ofNat 991354191, Int.ofNat 7643119047, Int.ofNat 3578439216, Int.ofNat 281771413, Int.negSucc 652388282,
    Int.negSucc 326688394, Int.negSucc 139945248, Int.negSucc 28143762, Int.negSucc 6022389, Int.negSucc 588232, Int.negSucc 65692, Int.negSucc 2160, Int.negSucc 77,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19868926135436, Int.ofNat 41953180203043, Int.negSucc 43660946117234, Int.ofNat 49315052507209, Int.negSucc 53341841828105, Int.ofNat 59634396830283, Int.negSucc 61824140762012, Int.ofNat 63297144904405,
    Int.negSucc 57500728904770, Int.ofNat 48257999908507, Int.negSucc 30959792660471, Int.ofNat 11594293368996, Int.ofNat 10212060714141, Int.negSucc 26860461105188, Int.ofNat 36294726363783, Int.negSucc 35250938822734,
    Int.ofNat 24757081218691, Int.negSucc 9980677763091, Int.negSucc 6358587487740, Int.ofNat 16756961280433, Int.negSucc 21522535125358, Int.ofNat 15226554456311, Int.negSucc 2982901486887, Int.negSucc 10584423981467,
    Int.ofNat 14560060317620, Int.negSucc 7523320658468, Int.negSucc 3325658537646, Int.ofNat 8045293189500, Int.negSucc 4010710444861, Int.negSucc 655117383713, Int.ofNat 3204701826394, Int.negSucc 944910510115,
    Int.ofNat 125461348207, Int.negSucc 95863638039, Int.negSucc 985852936525, Int.ofNat 85070041238, Int.negSucc 149729700078, Int.negSucc 200473556624, Int.ofNat 37935588860, Int.negSucc 16721508588,
    Int.ofNat 548989361880, Int.ofNat 851503463139, Int.negSucc 11650790445, Int.negSucc 944060291348, Int.negSucc 600007277387, Int.ofNat 259167138038, Int.ofNat 411503547509, Int.ofNat 111022182214,
    Int.negSucc 72130239781, Int.negSucc 67130769822, Int.negSucc 12948009475, Int.ofNat 8438789039, Int.ofNat 7043794455, Int.ofNat 1551347336, Int.negSucc 683847392, Int.negSucc 506285392,
    Int.negSucc 257452672, Int.negSucc 56237107, Int.negSucc 12894902, Int.negSucc 1312014, Int.negSucc 152485, Int.negSucc 5117, Int.negSucc 188, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24523808611621, Int.negSucc 47626424491339, Int.ofNat 47133348942088, Int.negSucc 43491581110051, Int.ofNat 40069021616221, Int.negSucc 32842157018900, Int.ofNat 24946917477941, Int.negSucc 13170895088456,
    Int.ofNat 892513278768, Int.ofNat 13254231351137, Int.negSucc 25359049174518, Int.ofNat 34658189548519, Int.negSucc 37930343027753, Int.ofNat 34172484861541, Int.negSucc 23880243124435, Int.ofNat 8501376389610,
    Int.ofNat 6740985159207, Int.negSucc 19304138735758, Int.ofNat 23550904097951, Int.negSucc 20499524055189, Int.ofNat 8700551541829, Int.ofNat 4536113401998, Int.negSucc 15293802670067, Int.ofNat 15060982621821,
    Int.negSucc 6423389502561, Int.negSucc 4662946688162, Int.ofNat 9674844778283, Int.negSucc 5321030813599, Int.ofNat 335971764978, Int.ofNat 3612549170660, Int.negSucc 2515760730922, Int.ofNat 1127558453687,
    Int.negSucc 403664423966, Int.negSucc 1423645658402, Int.ofNat 1652934323141, Int.negSucc 792064102347, Int.negSucc 1621796513400, Int.ofNat 1044399392459, Int.ofNat 643607851931, Int.negSucc 488994206423,
    Int.ofNat 630771483989, Int.ofNat 901498901895, Int.negSucc 672949368086, Int.negSucc 1093809876410, Int.negSucc 57623447619, Int.ofNat 494774163125, Int.ofNat 277182544535, Int.negSucc 23741677592,
    Int.negSucc 97859495183, Int.negSucc 39626072059, Int.ofNat 4465356088, Int.ofNat 11400928985, Int.ofNat 3980987164, Int.negSucc 354331214, Int.negSucc 709885353, Int.negSucc 447009235,
    Int.negSucc 106622230, Int.negSucc 26215466, Int.negSucc 2776541, Int.negSucc 335522, Int.negSucc 11492, Int.negSucc 433, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3473709050903, Int.negSucc 6942942107592, Int.ofNat 9594527842785, Int.negSucc 12141257654239, Int.ofNat 17008442895984, Int.negSucc 21310468974569, Int.ofNat 26936879299880, Int.negSucc 30827518426368,
    Int.ofNat 34114427349651, Int.negSucc 33890970254715, Int.ofNat 30834946802602, Int.negSucc 23360816282643, Int.ofNat 12656503713136, Int.negSucc 29480943015, Int.negSucc 12489600256944, Int.ofNat 20813335535441,
    Int.negSucc 24415219871137, Int.ofNat 19468138840517, Int.negSucc 10530096015011, Int.negSucc 3177277060321, Int.ofNat 12608340555394, Int.negSucc 17192897234427, Int.ofNat 11846935813714, Int.negSucc 1292433089359,
    Int.negSucc 7766145818340, Int.ofNat 10989463103863, Int.negSucc 5038201533226, Int.negSucc 1013585561354, Int.ofNat 4949129270041, Int.negSucc 3839363603351, Int.ofNat 1222407285150, Int.ofNat 887763447018,
    Int.negSucc 2157400612543, Int.ofNat 1815882710737, Int.negSucc 638086636985, Int.negSucc 2572730644440, Int.ofNat 1439695762408, Int.ofNat 1488815180427, Int.negSucc 1178594419764, Int.ofNat 5919048998,
    Int.ofNat 1552881737234, Int.negSucc 73909025799, Int.negSucc 1342339621620, Int.negSucc 517599250918, Int.ofNat 407809800528, Int.ofNat 457499006308, Int.ofNat 94345682061, Int.negSucc 110571198812,
    Int.negSucc 79810063046, Int.negSucc 8574113863, Int.ofNat 15379958832, Int.ofNat 7945688822, Int.ofNat 706387300, Int.negSucc 873504705, Int.negSucc 732674210, Int.negSucc 192011833,
    Int.negSucc 50656788, Int.negSucc 5580448, Int.negSucc 700557, Int.negSucc 24486, Int.negSucc 943, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14189355274764, Int.ofNat 28997746457439, Int.negSucc 28276472570233, Int.ofNat 28524933650581, Int.negSucc 27166735395068, Int.ofNat 26013964862616, Int.negSucc 22878671155956, Int.ofNat 18933415115956,
    Int.negSucc 13025785598321, Int.ofNat 5716912331000, Int.ofNat 2227360411553, Int.negSucc 10821085047231, Int.ofNat 16860716776621, Int.negSucc 21506989278543, Int.ofNat 20058695325690, Int.negSucc 16295926286396,
    Int.ofNat 6469235671992, Int.ofNat 2448310956506, Int.negSucc 11813025188655, Int.ofNat 14865955238033, Int.negSucc 12655643832878, Int.ofNat 5017960046469, Int.ofNat 4475696087842, Int.negSucc 9400194941547,
    Int.ofNat 9065766401194, Int.negSucc 2516104285045, Int.negSucc 3145678816263, Int.ofNat 5496009149803, Int.negSucc 3036963724384, Int.ofNat 286504461468, Int.ofNat 1957169215415, Int.negSucc 2136329588704,
    Int.ofNat 596730876943, Int.negSucc 271525781765, Int.negSucc 2065587818807, Int.ofNat 1120471994622, Int.ofNat 1550747165942, Int.negSucc 1114694414897, Int.negSucc 400086116093, Int.ofNat 1580614025106,
    Int.ofNat 505590900651, Int.negSucc 1150091140184, Int.negSucc 941880626622, Int.ofNat 87131002159, Int.ofNat 574212128650, Int.ofNat 288349811171, Int.negSucc 80486412907, Int.negSucc 128761220516,
    Int.negSucc 35366465713, Int.ofNat 16479958526, Int.ofNat 13603849955, Int.ofNat 3006085928, Int.negSucc 873294742, Int.negSucc 1133732063, Int.negSucc 328790395, Int.negSucc 93125939,
    Int.negSucc 10661449, Int.negSucc 1389308, Int.negSucc 49552, Int.negSucc 1952, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3163640370516, Int.negSucc 6278662950812, Int.ofNat 4899333195758, Int.negSucc 3493947774974, Int.ofNat 599712558242, Int.ofNat 2018651288222, Int.negSucc 6233269865703, Int.ofNat 9412571037831,
    Int.negSucc 13903303464173, Int.ofNat 15982134430834, Int.negSucc 18534823534190, Int.ofNat 17085516568752, Int.negSucc 15300026229660, Int.ofNat 9115102724675, Int.negSucc 3204123410401, Int.negSucc 4735401686021,
    Int.ofNat 9819395058082, Int.negSucc 12752935481663, Int.ofNat 10993573688475, Int.negSucc 5818806564047, Int.negSucc 921724860570, Int.ofNat 6599170634210, Int.negSucc 8002099697223, Int.ofNat 5478565952983,
    Int.negSucc 34472398689, Int.negSucc 3244273769574, Int.ofNat 4408866440329, Int.negSucc 1348572549211, Int.negSucc 271379187534, Int.ofNat 1227022676767, Int.negSucc 1342132599354, Int.negSucc 261516563107,
    Int.negSucc 539162869728, Int.negSucc 548088325072, Int.ofNat 735457773287, Int.ofNat 379998736024, Int.negSucc 498594461345, Int.ofNat 32018262272, Int.ofNat 971243494578, Int.ofNat 617267738368,
    Int.negSucc 494113834886, Int.negSucc 1093973017706, Int.negSucc 456014074767, Int.ofNat 534089155013, Int.ofNat 538259094296, Int.ofNat 17864467031, Int.negSucc 174863789315, Int.negSucc 79544049506,
    Int.ofNat 10996801834, Int.ofNat 20695373884, Int.ofNat 7138753459, Int.negSucc 515379661, Int.negSucc 1656095727, Int.negSucc 535879092, Int.negSucc 163017497, Int.negSucc 19377218,
    Int.negSucc 2619098, Int.negSucc 95321, Int.negSucc 3840, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 6823785416102, Int.negSucc 14395952748540, Int.ofNat 14118379190750, Int.negSucc 15257537002257, Int.ofNat 15138263735506, Int.negSucc 16175470326582, Int.ofNat 15503059565346, Int.negSucc 15550587773904,
    Int.ofNat 13360376192054, Int.negSucc 11474793238346, Int.ofNat 7167761192805, Int.negSucc 3278249868451, Int.negSucc 2261458757123, Int.ofNat 6256909218326, Int.negSucc 10090732547282, Int.ofNat 10763361670683,
    Int.negSucc 9826516845749, Int.ofNat 5692217703028, Int.negSucc 1003149918364, Int.negSucc 3846488639921, Int.ofNat 6463592072531, Int.negSucc 5905685777978, Int.ofNat 3689011396427, Int.ofNat 701680478732,
    Int.negSucc 1978083771927, Int.ofNat 3239829850085, Int.negSucc 1322987995117, Int.ofNat 400806418136, Int.negSucc 268476292894, Int.negSucc 967269884995, Int.ofNat 591860995554, Int.negSucc 1430845722695,
    Int.ofNat 381899822201, Int.ofNat 988827629793, Int.negSucc 1378346303482, Int.ofNat 35858129856, Int.ofNat 1379170694247, Int.ofNat 84282217056, Int.negSucc 136451614, Int.ofNat 440373000934,
    Int.negSucc 796167376922, Int.negSucc 1124112074304, Int.ofNat 266494580215, Int.ofNat 797847975597, Int.ofNat 200948185925, Int.negSucc 201042093568, Int.negSucc 142000690403, Int.negSucc 5405021196,
    Int.ofNat 28402830670, Int.ofNat 13673360704, Int.ofNat 455326953, Int.negSucc 2283284218, Int.negSucc 832171398, Int.negSucc 271940141, Int.negSucc 33527894, Int.negSucc 4697134,
    Int.negSucc 174442, Int.negSucc 7184, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5277093255260, Int.ofNat 9813285728915, Int.negSucc 9940931113996, Int.ofNat 8511046495019, Int.negSucc 7933743524031, Int.ofNat 5617844410690, Int.negSucc 4208547799233, Int.ofNat 923779745870,
    Int.ofNat 1159049928391, Int.negSucc 4970815230450, Int.ofNat 6883515218961, Int.negSucc 9922803992915, Int.ofNat 10117802182531, Int.negSucc 10609484272004, Int.ofNat 7888004363063, Int.negSucc 5166378162760,
    Int.ofNat 623037275707, Int.ofNat 3202949978610, Int.negSucc 5747048347862, Int.ofNat 7048559904864, Int.negSucc 4811670246385, Int.ofNat 3047939915276, Int.ofNat 1167537086675, Int.negSucc 2361801710761,
    Int.ofNat 3595783506845, Int.negSucc 2803474872492, Int.ofNat 1170147286743, Int.negSucc 164795101343, Int.negSucc 1892675948453, Int.ofNat 2352125580618, Int.negSucc 1975297040837, Int.negSucc 413440004336,
    Int.ofNat 1902295302926, Int.negSucc 2409941823209, Int.negSucc 57824379243, Int.ofNat 3006798140392, Int.negSucc 572612971177, Int.negSucc 1205390724701, Int.ofNat 1342569623545, Int.negSucc 43253812307,
    Int.negSucc 1766486311441, Int.negSucc 236760927752, Int.ofNat 1008623738118, Int.ofNat 466748089954, Int.negSucc 189615893023, Int.negSucc 219654726611, Int.negSucc 36528470685, Int.ofNat 35379196491,
    Int.ofNat 22993532627, Int.ofNat 2318113054, Int.negSucc 2970561315, Int.negSucc 1232537380, Int.negSucc 432615769, Int.negSucc 55263797, Int.negSucc 8019341, Int.negSucc 303917,
    Int.negSucc 12797, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2989015209606, Int.ofNat 4957841168444, Int.negSucc 6533979408334, Int.ofNat 6024401709824, Int.negSucc 8034481162532, Int.ofNat 7818401624582, Int.negSucc 9892802412934, Int.ofNat 9520366113375,
    Int.negSucc 10960302024588, Int.ofNat 9773795856569, Int.negSucc 9678054906049, Int.ofNat 7153701448995, Int.negSucc 4992386985890, Int.ofNat 1479910572169, Int.ofNat 2014684946206, Int.negSucc 4726874800748,
    Int.ofNat 7329321799706, Int.negSucc 6914169901506, Int.ofNat 6573629943596, Int.negSucc 2857441573676, Int.ofNat 360727912060, Int.ofNat 3230356767853, Int.negSucc 4530755447801, Int.ofNat 4493371101901,
    Int.negSucc 2955600385251, Int.ofNat 312484456910, Int.ofNat 1981322921109, Int.negSucc 3429123890021, Int.ofNat 2894425389081, Int.negSucc 1269568002610, Int.negSucc 2388310591534, Int.ofNat 2763959760921,
    Int.negSucc 1836782972781, Int.negSucc 822400662673, Int.ofNat 3962791856826, Int.negSucc 648649422973, Int.negSucc 2483290648976, Int.ofNat 1925953006701, Int.ofNat 958839243672, Int.negSucc 2242306999005,
    Int.negSucc 900751881807, Int.ofNat 1123462722481, Int.ofNat 789953628022, Int.negSucc 129510626362, Int.negSucc 305342461014, Int.negSucc 84110517852, Int.ofNat 40009700293, Int.ofNat 35124015058,
    Int.ofNat 5309287420, Int.negSucc 3646354164, Int.negSucc 1742920420, Int.negSucc 656759839, Int.negSucc 86825044, Int.negSucc 13041715, Int.negSucc 504399, Int.negSucc 21717,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4368631898504, Int.negSucc 9374550118595, Int.ofNat 8540409216911, Int.negSucc 8866745056416, Int.ofNat 7790883953508, Int.negSucc 7543023654587, Int.ofNat 6080428817962, Int.negSucc 4947082587668,
    Int.ofNat 3010103366223, Int.negSucc 879233386800, Int.negSucc 1287363148576, Int.ofNat 3963022875073, Int.negSucc 5530973723682, Int.ofNat 7543974943415, Int.negSucc 7292991170163, Int.ofNat 7226081180479,
    Int.negSucc 4578853119915, Int.ofNat 2262751999729, Int.ofNat 1400894518742, Int.negSucc 3809933048565, Int.ofNat 5543849028422, Int.negSucc 5129401818040, Int.ofNat 3527929824470, Int.negSucc 378087436771,
    Int.negSucc 2112723786084, Int.ofNat 3930748787857, Int.negSucc 3923338224322, Int.ofNat 1218773830988, Int.ofNat 520348008219, Int.negSucc 3812460242381, Int.ofNat 2760720313086, Int.ofNat 17122952588,
    Int.negSucc 1798105434272, Int.ofNat 3651628566435, Int.negSucc 121992768234, Int.negSucc 3225440668063, Int.ofNat 2048766187478, Int.ofNat 1865381438999, Int.negSucc 2476951308666, Int.negSucc 1580457897273,
    Int.ofNat 1128341007387, Int.ofNat 1124889017654, Int.negSucc 22972896423, Int.negSucc 389126594428, Int.negSucc 146413571817, Int.ofNat 40883101241, Int.ofNat 49597968860, Int.ofNat 9535046522,
    Int.negSucc 4223707307, Int.negSucc 2355606374, Int.negSucc 952014193, Int.negSucc 130089296, Int.negSucc 20214258, Int.negSucc 797915, Int.negSucc 35131, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 647380110715, Int.negSucc 1287404508665, Int.ofNat 1723420312767, Int.negSucc 2097629195746, Int.ofNat 2954883273144, Int.negSucc 3600927538732, Int.ofNat 4754672059733, Int.negSucc 5431514902675,
    Int.ofNat 6539363632164, Int.negSucc 6806079278303, Int.ofNat 7278634459239, Int.negSucc 6563301722501, Int.ofNat 5796320214077, Int.negSucc 3765798975104, Int.ofNat 1747959567147, Int.ofNat 1086798254307,
    Int.negSucc 3147574606672, Int.ofNat 5222091826789, Int.negSucc 5282347751909, Int.ofNat 5060030080162, Int.negSucc 2324967884278, Int.ofNat 265220300328, Int.ofNat 2778251393916, Int.negSucc 4059187211908,
    Int.ofNat 3467442107758, Int.negSucc 2512285230104, Int.negSucc 1429198256133, Int.ofNat 2228236281890, Int.negSucc 3442137223190, Int.ofNat 1664780427802, Int.ofNat 1908052428390, Int.negSucc 2373613372973,
    Int.ofNat 2254002393162, Int.ofNat 744090322057, Int.negSucc 3086001563942, Int.ofNat 1738635091602, Int.ofNat 2346204526631, Int.negSucc 2478212221968, Int.negSucc 2105923937120, Int.ofNat 1049359040758,
    Int.ofNat 1415993043024, Int.ofNat 111714759687, Int.negSucc 460656464742, Int.negSucc 217557692034, Int.ofNat 37331413801, Int.ofNat 65419138463, Int.ofNat 14887817621, Int.negSucc 4621068308,
    Int.negSucc 3046091158, Int.negSucc 1318387932, Int.negSucc 185962992, Int.negSucc 29875668, Int.negSucc 1203712, Int.negSucc 54202, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3055605445518, Int.ofNat 6038063214638, Int.negSucc 6073461158111, Int.ofNat 5948709375240, Int.negSucc 5852358239242, Int.ofNat 5563647607766, Int.negSucc 5145335019827, Int.ofNat 4525158831362,
    Int.negSucc 3558563424112, Int.ofNat 2504992759028, Int.negSucc 882104267029, Int.negSucc 422554555669, Int.ofNat 2451983407792, Int.negSucc 3340926056754, Int.ofNat 5026427748070, Int.negSucc 4511196589437,
    Int.ofNat 4913835163733, Int.negSucc 2560285414414, Int.ofNat 1453117977180, Int.ofNat 1445411530829, Int.negSucc 2883950176038, Int.ofNat 3563251809430, Int.negSucc 3711003789503, Int.ofNat 944811470659,
    Int.negSucc 46774405589, Int.negSucc 2953944899689, Int.ofNat 2686880930238, Int.negSucc 1601305225172, Int.ofNat 2988295638, Int.ofNat 2705938757344, Int.negSucc 2176134106828, Int.ofNat 567601676364,
    Int.ofNat 1577616311876, Int.negSucc 2175235623373, Int.ofNat 1132030137834, Int.ofNat 2238629955803, Int.negSucc 2306712292628, Int.negSucc 2341349224972, Int.ofNat 939432906011, Int.ofNat 1612257268378,
    Int.ofNat 243820000253, Int.negSucc 511672885819, Int.negSucc 288067839957, Int.ofNat 29817414097, Int.ofNat 81150562030, Int.ofNat 20997429912, Int.negSucc 4787137836, Int.negSucc 3772883185,
    Int.negSucc 1745058406, Int.negSucc 253729585, Int.negSucc 42120932, Int.negSucc 1732465, Int.negSucc 79797, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 343857161705, Int.negSucc 262424793945, Int.ofNat 460635715323, Int.ofNat 254621216003, Int.negSucc 213821826233, Int.ofNat 1264299172581, Int.negSucc 1275085976045, Int.ofNat 2633604488617,
    Int.negSucc 2501477564454, Int.ofNat 3985242011068, Int.negSucc 3401582772851, Int.ofNat 4623578713928, Int.negSucc 3268763657592, Int.ofNat 3744968354909, Int.negSucc 1616414866264, Int.ofNat 1115928404992,
    Int.ofNat 1039105840160, Int.negSucc 2085712710379, Int.ofNat 2806780055615, Int.negSucc 3421645786351, Int.ofNat 1735810734814, Int.negSucc 1418641068800, Int.negSucc 1385314801274, Int.ofNat 1720626557755,
    Int.negSucc 2515639468990, Int.ofNat 1672268058453, Int.ofNat 318988764362, Int.negSucc 1338380364239, Int.ofNat 2216448076623, Int.negSucc 1251894899109, Int.negSucc 575112888507, Int.ofNat 2067868054145,
    Int.negSucc 968850229985, Int.ofNat 394214720586, Int.ofNat 1616915498895, Int.negSucc 2026721223335, Int.negSucc 2232452127829, Int.ofNat 850924423544, Int.ofNat 1680377136170, Int.ofNat 339561923473,
    Int.negSucc 537658342265, Int.negSucc 346710427079, Int.ofNat 19964564186, Int.ofNat 95123300011, Int.ofNat 27245226963, Int.negSucc 4720933791, Int.negSucc 4480969914, Int.negSucc 2208623472,
    Int.negSucc 330539018, Int.negSucc 56670643, Int.negSucc 2379856, Int.negSucc 112148, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1816529417145, Int.negSucc 2483991830229, Int.ofNat 3663351524164, Int.negSucc 2518254050308, Int.ofNat 3695151029512, Int.negSucc 2488872292304, Int.ofNat 3553974911750, Int.negSucc 2212174060245,
    Int.ofNat 2980763368949, Int.negSucc 1480947805064, Int.ofNat 1748455773307, Int.negSucc 226971193125, Int.negSucc 93530890604, Int.ofNat 1234583467984, Int.negSucc 1942219048756, Int.ofNat 2093804894176,
    Int.negSucc 2687295358016, Int.ofNat 1474194163154, Int.negSucc 1519137604462, Int.negSucc 488820867240, Int.ofNat 773242905573, Int.negSucc 1967069011545, Int.ofNat 1732907189320, Int.negSucc 1016324221615,
    Int.ofNat 9590054270, Int.ofNat 1219985539376, Int.negSucc 1704393021118, Int.ofNat 1127562470310, Int.ofNat 2750014061, Int.negSucc 836671575360, Int.ofNat 2056718552125, Int.negSucc 10032694119,
    Int.negSucc 324988027456, Int.ofNat 744450922365, Int.negSucc 1674338129784, Int.negSucc 1822301298941, Int.ofNat 809414631842, Int.ofNat 1612259222678, Int.ofNat 373834365822, Int.negSucc 538085313471,
    Int.negSucc 383181295022, Int.ofNat 10150620557, Int.ofNat 105719849055, Int.ofNat 32852894606, Int.negSucc 4477899970, Int.negSucc 5108695021, Int.negSucc 2673810498, Int.negSucc 411250054,
    Int.negSucc 72783673, Int.negSucc 3121234, Int.negSucc 150514, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 242082252491, Int.ofNat 1069429346575, Int.negSucc 396070184488, Int.ofNat 827268367001, Int.negSucc 127992416593, Int.ofNat 334055421947, Int.ofNat 314308421647, Int.negSucc 386912688797,
    Int.ofNat 866650459723, Int.negSucc 1206172595547, Int.ofNat 1345609435152, Int.negSucc 1823382766061, Int.ofNat 1439550904195, Int.negSucc 1815973558055, Int.ofNat 858973280615, Int.negSucc 925658827464,
    Int.negSucc 312585544941, Int.ofNat 475705130519, Int.negSucc 1329304642006, Int.ofNat 1253079008131, Int.negSucc 1172319907939, Int.ofNat 440485776679, Int.ofNat 179078482619, Int.negSucc 1133659406817,
    Int.ofNat 1080626319712, Int.negSucc 1048785515873, Int.ofNat 283689084864, Int.ofNat 1062074753642, Int.negSucc 475077913837, Int.ofNat 1562128737482, Int.ofNat 388593936541, Int.negSucc 897611924338,
    Int.negSucc 58303036974, Int.negSucc 1261855828926, Int.negSucc 1230972668114, Int.ofNat 803453125017, Int.ofNat 1425179553235, Int.ofNat 339247655006, Int.negSucc 515450480183, Int.negSucc 390811882777,
    Int.ofNat 2776962779, Int.ofNat 111663464148, Int.ofNat 37032562418, Int.negSucc 4156958131, Int.negSucc 5596770939, Int.negSucc 3097157870, Int.negSucc 488791156, Int.negSucc 89256258,
    Int.negSucc 3909428, Int.negSucc 192967, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 531868563167, Int.ofNat 947143384680, Int.negSucc 1095224838787, Int.ofNat 975622027668, Int.negSucc 1166984365890, Int.ofNat 995299836922, Int.negSucc 1209612773002, Int.ofNat 931769536406,
    Int.negSucc 1112746965207, Int.ofNat 689314508015, Int.negSucc 764187008434, Int.ofNat 206909105237, Int.negSucc 148274231524, Int.negSucc 439384817245, Int.ofNat 521915529327, Int.negSucc 954395313347,
    Int.ofNat 783815683243, Int.negSucc 928134756842, Int.ofNat 243489194663, Int.negSucc 240028110242, Int.negSucc 793114050331, Int.ofNat 548783990369, Int.negSucc 1122924753936, Int.ofNat 597849142474,
    Int.ofNat 99140950834, Int.ofNat 28807773959, Int.ofNat 1524491059366, Int.negSucc 22448633122, Int.ofNat 760751704591, Int.ofNat 261765143632, Int.negSucc 1221557927840, Int.negSucc 555121294290,
    Int.negSucc 806273428645, Int.negSucc 610228793734, Int.ofNat 795346587285, Int.ofNat 1155662810340, Int.ofNat 248473938307, Int.negSucc 473844589297, Int.negSucc 368378371056, Int.negSucc 513300827,
    Int.ofNat 112244767860, Int.ofNat 39160218601, Int.negSucc 3870789646, Int.negSucc 5897478195, Int.negSucc 3433370138, Int.negSucc 555080473, Int.negSucc 104535455, Int.negSucc 4677477,
    Int.negSucc 236385, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 136276337482, Int.negSucc 248511292119, Int.ofNat 238418579521, Int.negSucc 186230107775, Int.ofNat 131933761706, Int.negSucc 58248788735, Int.negSucc 53108717063, Int.ofNat 127672773452,
    Int.negSucc 306620150572, Int.ofNat 325667116505, Int.negSucc 574970139779, Int.ofNat 427469110386, Int.negSucc 743654557553, Int.ofNat 281490314574, Int.negSucc 670030321985, Int.negSucc 190191135428,
    Int.negSucc 298937977787, Int.negSucc 789363438065, Int.ofNat 197960802424, Int.negSucc 964920678400, Int.ofNat 465985657917, Int.negSucc 225248764265, Int.ofNat 338050163698, Int.ofNat 1012477022440,
    Int.ofNat 133173101030, Int.ofNat 1293758345513, Int.ofNat 138296597212, Int.negSucc 71949915141, Int.negSucc 110255176029, Int.negSucc 1245749443488, Int.negSucc 674433456952, Int.negSucc 352105033875,
    Int.negSucc 93268487523, Int.ofNat 745367070647, Int.ofNat 849768984666, Int.ofNat 128954312182, Int.negSucc 417860978651, Int.negSucc 320388216711, Int.ofNat 646260436, Int.ofNat 107437697143,
    Int.ofNat 38921558550, Int.negSucc 3709183391, Int.negSucc 5982030654, Int.negSucc 3643152344, Int.negSucc 602370896, Int.negSucc 116944236, Int.negSucc 5346878, Int.negSucc 276744,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 93780426051, Int.negSucc 462190578858, Int.ofNat 178904720336, Int.negSucc 493955580918, Int.ofNat 145666728046, Int.negSucc 544788526714, Int.ofNat 66706891272, Int.negSucc 586581544290,
    Int.negSucc 87531902950, Int.negSucc 575486455700, Int.negSucc 335480470930, Int.negSucc 463662670110, Int.negSucc 642472529708, Int.negSucc 231200031140, Int.negSucc 869275310513, Int.ofNat 72335458423,
    Int.negSucc 774456055985, Int.ofNat 322438988564, Int.negSucc 174037109234, Int.ofNat 402231522941, Int.ofNat 736499200424, Int.ofNat 324344512475, Int.ofNat 1226504242830, Int.ofNat 194013343483,
    Int.ofNat 602154259163, Int.negSucc 24363500344, Int.negSucc 667643818038, Int.negSucc 415731388054, Int.negSucc 1000672056383, Int.negSucc 501117067705, Int.ofNat 33177868867, Int.ofNat 241354836319,
    Int.ofNat 634535788050, Int.ofNat 552712304916, Int.ofNat 12543627120, Int.negSucc 352209644874, Int.negSucc 255763994469, Int.ofNat 5297198804, Int.ofNat 97887147127, Int.ofNat 36384898112,
    Int.negSucc 3709205055, Int.negSucc 5844612786, Int.negSucc 3700685548, Int.negSucc 624722357, Int.negSucc 124977964, Int.negSucc 5840329, Int.negSucc 309689, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 233111930952, Int.negSucc 619545039507, Int.negSucc 457776745870, Int.negSucc 659435562889, Int.negSucc 428071215821, Int.negSucc 730355314630, Int.negSucc 365446501951, Int.negSucc 808329820096,
    Int.negSucc 256091217429, Int.negSucc 844208202955, Int.negSucc 94263845781, Int.negSucc 758660179264, Int.ofNat 104145864497, Int.negSucc 462135140539, Int.ofNat 293776381476, Int.ofNat 75533646889,
    Int.ofNat 411739443822, Int.ofNat 712491266277, Int.ofNat 410655142926, Int.ofNat 1079799514741, Int.ofNat 281348408111, Int.ofNat 776089123290, Int.ofNat 34629613266, Int.negSucc 143311476426,
    Int.negSucc 289675494068, Int.negSucc 879512462320, Int.negSucc 485500284849, Int.negSucc 598810315397, Int.negSucc 201786792440, Int.ofNat 288101291753, Int.ofNat 381103565380, Int.ofNat 473596648117,
    Int.ofNat 300174949021, Int.negSucc 75244292280, Int.negSucc 281824787165, Int.negSucc 185412199631, Int.ofNat 11578549605, Int.ofNat 84779374453, Int.ofNat 31978669558, Int.negSucc 3843893422,
    Int.negSucc 5502483069, Int.negSucc 3598798321, Int.negSucc 619219233, Int.negSucc 127601584, Int.negSucc 6096213, Int.negSucc 331295, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 354186899389, Int.negSucc 74594144132, Int.negSucc 689501773611, Int.negSucc 40499067108, Int.negSucc 625921432376, Int.ofNat 27677795106, Int.negSucc 498315237859, Int.ofNat 126986541554,
    Int.negSucc 281627524577, Int.ofNat 246432404763, Int.ofNat 38439241154, Int.ofNat 361991209892, Int.ofNat 435315179857, Int.ofNat 436091306298, Int.ofNat 805745557165, Int.ofNat 425993775820,
    Int.ofNat 962831593553, Int.ofNat 301102062057, Int.ofNat 717721751636, Int.ofNat 64023010799, Int.ofNat 74225347486, Int.negSucc 225666422078, Int.negSucc 599481392413, Int.negSucc 424825511738,
    Int.negSucc 737533470989, Int.negSucc 336838085615, Int.negSucc 190225961835, Int.ofNat 65940906566, Int.ofNat 388174694902, Int.ofNat 366817126794, Int.ofNat 295344546715, Int.ofNat 112919117861,
    Int.negSucc 122058543394, Int.negSucc 211938722686, Int.negSucc 119517828165, Int.ofNat 17420582592, Int.ofNat 69627262506, Int.ofNat 26382400745, Int.negSucc 4033779979, Int.negSucc 4992451320,
    Int.negSucc 3350417891, Int.negSucc 586590735, Int.negSucc 124467178, Int.negSucc 6081154, Int.negSucc 338825, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 163465382392, Int.ofNat 224197672877, Int.ofNat 337170266913, Int.ofNat 287785752951, Int.ofNat 365163528854, Int.ofNat 409727892396, Int.ofNat 402125394121, Int.ofNat 573803814822,
    Int.ofNat 431971809773, Int.ofNat 742944959309, Int.ofNat 431243447600, Int.ofNat 850950551853, Int.ofNat 372956579921, Int.ofNat 808566567118, Int.ofNat 236989189326, Int.ofNat 541766619807,
    Int.ofNat 27211719321, Int.ofNat 67847153564, Int.negSucc 209513810940, Int.negSucc 432572193535, Int.negSucc 375640776189, Int.negSucc 654824618999, Int.negSucc 352818565679, Int.negSucc 406886326848,
    Int.negSucc 100371963572, Int.ofNat 103189299650, Int.ofNat 213929011180, Int.ofNat 356780737516, Int.ofNat 265705929058, Int.ofNat 137204978968, Int.negSucc 4496715376, Int.negSucc 129595783374,
    Int.negSucc 147718878978, Int.negSucc 65414954238, Int.ofNat 21216315965, Int.ofNat 54015220102, Int.ofNat 20367329316, Int.negSucc 4176173336, Int.negSucc 4364711590, Int.negSucc 2985900576,
    Int.negSucc 531053329, Int.negSucc 115989208, Int.negSucc 5797116, Int.negSucc 331295, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 378263638257, Int.ofNat 393288850768, Int.ofNat 759962789883, Int.ofNat 383352392234, Int.ofNat 763609445778, Int.ofNat 357970633349, Int.ofNat 747638399037, Int.ofNat 307287323778,
    Int.ofNat 680965919719, Int.ofNat 220246428066, Int.ofNat 529016975301, Int.ofNat 90840344410, Int.ofNat 272200877710, Int.negSucc 72420459541, Int.negSucc 64887883875, Int.negSucc 236756229710,
    Int.negSucc 388231326878, Int.negSucc 343132235033, Int.negSucc 548286381667, Int.negSucc 324753130888, Int.negSucc 428395420385, Int.negSucc 155250425579, Int.negSucc 80665041375, Int.ofNat 90518853542,
    Int.ofNat 233371381636, Int.ofNat 234607201059, Int.ofNat 250386020432, Int.ofNat 143058892049, Int.ofNat 24913867625, Int.negSucc 61046933134, Int.negSucc 109426779966, Int.negSucc 93474826586,
    Int.negSucc 26578653352, Int.ofNat 22224231166, Int.ofNat 39353645946, Int.ofNat 14635494773, Int.negSucc 4180280895, Int.negSucc 3675343138, Int.negSucc 2546995442, Int.negSucc 459421854,
    Int.negSucc 103255130, Int.negSucc 5280987, Int.negSucc 309689, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 46117989044, Int.ofNat 381996915362, Int.ofNat 79962500264, Int.ofNat 342179717031, Int.ofNat 42900612832, Int.ofNat 258769792853, Int.negSucc 18725301140, Int.ofNat 128190132176,
    Int.negSucc 101448071063, Int.negSucc 44905245086, Int.negSucc 194458321646, Int.negSucc 236996921750, Int.negSucc 275912276496, Int.negSucc 398213446493, Int.negSucc 313385555136, Int.negSucc 459514802288,
    Int.negSucc 273751875020, Int.negSucc 366465107675, Int.negSucc 145543101001, Int.negSucc 134372225251, Int.ofNat 33718527126, Int.ofNat 118476416189, Int.ofNat 171735471673, Int.ofNat 227066933931,
    Int.ofNat 173291678523, Int.ofNat 130153874020, Int.ofNat 43213023969, Int.negSucc 34881767604, Int.negSucc 73818555932, Int.negSucc 76567860551, Int.negSucc 51811161732, Int.negSucc 2824009399,
    Int.ofNat 20604108579, Int.ofNat 26689793088, Int.ofNat 9700680044, Int.negSucc 3994917440, Int.negSucc 2978819629, Int.negSucc 2079081858, Int.negSucc 379746236, Int.negSucc 87797819,
    Int.negSucc 4596760, Int.negSucc 276744, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 86199781021, Int.negSucc 207877190182, Int.negSucc 186889348890, Int.negSucc 220470342853, Int.negSucc 227789436551, Int.negSucc 241938854052, Int.negSucc 286483507937, Int.negSucc 264291818559,
    Int.negSucc 346308535530, Int.negSucc 274920447740, Int.negSucc 381798455922, Int.negSucc 258010752607, Int.negSucc 363064157054, Int.negSucc 199661498724, Int.negSucc 269028272391, Int.negSucc 97591344443,
    Int.negSucc 108134058084, Int.ofNat 27632814833, Int.ofNat 66520132247, Int.ofNat 129615532263, Int.ofNat 171580670036, Int.ofNat 155183192435, Int.ofNat 150522839861, Int.ofNat 87953835986,
    Int.ofNat 38012908294, Int.negSucc 16004600849, Int.negSucc 51896786743, Int.negSucc 61806989657, Int.negSucc 43829022843, Int.negSucc 23181247870, Int.ofNat 8613186644, Int.ofNat 17152175875,
    Int.ofNat 16608764665, Int.ofNat 5835173824, Int.negSucc 3619914895, Int.negSucc 2321685363, Int.negSucc 1623648627, Int.negSucc 299847397, Int.negSucc 71295085, Int.negSucc 3822593,
    Int.negSucc 236385, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 113220611965, Int.negSucc 318179843829, Int.negSucc 223718338544, Int.negSucc 316301911999, Int.negSucc 214123503913, Int.negSucc 307545024956, Int.negSucc 193752107026, Int.negSucc 282976663490,
    Int.negSucc 157537889616, Int.negSucc 232624791169, Int.negSucc 101925295077, Int.negSucc 151020455147, Int.negSucc 28956739130, Int.negSucc 44776242922, Int.ofNat 49493689926, Int.ofNat 61819891167,
    Int.ofNat 110809831855, Int.ofNat 130918189251, Int.ofNat 128956015380, Int.ofNat 131170870094, Int.ofNat 91855894519, Int.ofNat 66800173649, Int.ofNat 19742431868, Int.negSucc 11774781399,
    Int.negSucc 37718000539, Int.negSucc 43601584709, Int.negSucc 40919345650, Int.negSucc 18797221467, Int.negSucc 6074211148, Int.ofNat 11651212866, Int.ofNat 12903278038, Int.ofNat 9235975421,
    Int.ofNat 3082272259, Int.negSucc 3099789548, Int.negSucc 1738240120, Int.negSucc 1212685055, Int.negSucc 226113824, Int.negSucc 55276880, Int.negSucc 3036328, Int.negSucc 192967,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 72186250645, Int.negSucc 64343045017, Int.negSucc 137556912531, Int.negSucc 53277927665, Int.negSucc 116737144394, Int.negSucc 31298873310, Int.negSucc 81449345645, Int.ofNat 492657601,
    Int.negSucc 32997306015, Int.ofNat 38657558641, Int.ofNat 23017167860, Int.ofNat 76071207964, Int.ofNat 74915223063, Int.ofNat 101877785837, Int.ofNat 106361785693, Int.ofNat 104410330441,
    Int.ofNat 103227538015, Int.ofNat 77829311772, Int.ofNat 64690858066, Int.ofNat 29903997441, Int.ofNat 10660411118, Int.negSucc 16405443291, Int.negSucc 26317384740, Int.negSucc 35420047289,
    Int.negSucc 26526243350, Int.negSucc 21406500623, Int.negSucc 3667960870, Int.ofNat 2269742977, Int.ofNat 10101837974, Int.ofNat 8774782296, Int.ofNat 4326321209, Int.ofNat 1315302355,
    Int.negSucc 2505027510, Int.negSucc 1248660216, Int.negSucc 865903903, Int.negSucc 162797121, Int.negSucc 40908898, Int.negSucc 2303124, Int.negSucc 150514, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 29014230948, Int.ofNat 26118010345, Int.ofNat 60651606098, Int.ofNat 34097286165, Int.ofNat 67823776807, Int.ofNat 48447790773, Int.ofNat 77381950565, Int.ofNat 65667819467,
    Int.ofNat 85627955595, Int.ofNat 80216066229, Int.ofNat 87671304124, Int.ofNat 85275594454, Int.ofNat 78722918117, Int.ofNat 75168494100, Int.ofNat 56596695399, Int.ofNat 49252221296,
    Int.ofNat 24673462963, Int.ofNat 15148494393, Int.negSucc 6977765099, Int.negSucc 12669656316, Int.negSucc 25336598762, Int.negSucc 21440002747, Int.negSucc 23368807403, Int.negSucc 11288804021,
    Int.negSucc 7795887874, Int.ofNat 3070906203, Int.ofNat 4951000246, Int.ofNat 6883124806, Int.ofNat 5360475427, Int.ofNat 1404496437, Int.ofNat 315490414, Int.negSucc 1909712885,
    Int.negSucc 859514851, Int.negSucc 590824569, Int.negSucc 111868727, Int.negSucc 28889618, Int.negSucc 1667764, Int.negSucc 112148, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 32970510904, Int.ofNat 71165181438, Int.ofNat 66151885868, Int.ofNat 70027358967, Int.ofNat 66197940364, Int.ofNat 66902940279, Int.ofNat 64456274503, Int.ofNat 60368210083,
    Int.ofNat 58749615065, Int.ofNat 49041275233, Int.ofNat 47304314864, Int.ofNat 32560458525, Int.ofNat 30123280388, Int.ofNat 12674458619, Int.ofNat 10191978191, Int.negSucc 6264913225,
    Int.negSucc 6670371800, Int.negSucc 18421527768, Int.negSucc 14410233909, Int.negSucc 19652346226, Int.negSucc 11162115474, Int.negSucc 11241307416, Int.negSucc 1965993988, Int.negSucc 474641860,
    Int.ofNat 4457559622, Int.ofNat 4660976241, Int.ofNat 3763991923, Int.ofNat 2892808806, Int.negSucc 86967799, Int.negSucc 156433824, Int.negSucc 1373460872, Int.negSucc 566193696,
    Int.negSucc 385023144, Int.negSucc 73339590, Int.negSucc 19460380, Int.negSucc 1152521, Int.negSucc 79797, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15512905381, Int.ofNat 35776797384, Int.ofNat 29693134402, Int.ofNat 33547882515, Int.ofNat 25677973504, Int.ofNat 28929358208, Int.ofNat 19034002559, Int.ofNat 21847502262,
    Int.ofNat 10169297380, Int.ofNat 12739523432, Int.ofNat 191340842, Int.ofNat 2955112254, Int.negSucc 8927315287, Int.negSucc 5222615397, Int.negSucc 14694639424, Int.negSucc 9315985290,
    Int.negSucc 15162830808, Int.negSucc 8139794598, Int.negSucc 10387222178, Int.negSucc 3160792721, Int.negSucc 3168650779, Int.ofNat 1821952785, Int.ofNat 2239396164, Int.ofNat 3378433633,
    Int.ofNat 3289834112, Int.ofNat 1508974876, Int.ofNat 1324513117, Int.negSucc 668407349, Int.negSucc 310331258, Int.negSucc 932041289, Int.negSucc 356451122, Int.negSucc 239495260,
    Int.negSucc 45849661, Int.negSucc 12498480, Int.negSucc 759773, Int.negSucc 54202, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4634687679, Int.ofNat 714158341, Int.ofNat 8685733890, Int.negSucc 955628789, Int.ofNat 6996199647, Int.negSucc 4005566072, Int.ofNat 4424948810, Int.negSucc 7819451578,
    Int.ofNat 1444285510, Int.negSucc 11443533137, Int.negSucc 1194366803, Int.negSucc 13710296334, Int.negSucc 2616412096, Int.negSucc 13594150594, Int.negSucc 2235182489, Int.negSucc 10767710741,
    Int.negSucc 268415018, Int.negSucc 6072959825, Int.ofNat 2077216368, Int.negSucc 1404690495, Int.ofNat 3214211036, Int.ofNat 1307515413, Int.ofNat 2421937549, Int.ofNat 1505567446,
    Int.ofNat 604874613, Int.ofNat 424314527, Int.negSucc 586185481, Int.negSucc 274948715, Int.negSucc 560335264, Int.negSucc 208284580, Int.negSucc 139793452, Int.negSucc 27170789,
    Int.negSucc 7636901, Int.negSucc 477571, Int.negSucc 35131, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHB_3_r3_e0_M : List (List Int) := c2_LHB_3_r3_e0_p0 ++ c2_LHB_3_r3_e0_p1 ++ c2_LHB_3_r3_e0_p2 ++ c2_LHB_3_r3_e0_p3 ++ c2_LHB_3_r3_e0_p4 ++ c2_LHB_3_r3_e0_p5 ++ c2_LHB_3_r3_e0_p6
private def c2_LHB_3_r3_e0 : List (List Int) × Nat := (c2_LHB_3_r3_e0_M, 24908823802018481)
private def c2_LHB_3_r3 : List (List (List Int) × Nat) := [c2_LHB_3_r3_e0]

private def c2_LHB_3_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x113aa72818c59dd02644 0x24ad764c06a685ed5038d true 0x2006e35c751b8d69531fc586a9d18ea22a8af6781a4c5f3c005ba64fdeaeb54322860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004556a54879f93bef802bc60cb30ccfeba648d0b86444776c0151ddc9b8373cf1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014fea30d863754f252ed81afca772a8ead4b01c7a34ac706b9385f549e0e8f025d0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ec890b0099b0c0085222cabf117f62680a8532b617830916022f3b03f90477f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f87799f87fca32b0abb1d66eff621b5b9d2bcebcb6b1db5b334306b792422568c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f1dada7db6539d291011f076fd5db3e4172070ef478936a6d3d01e3b2b9c9b64800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057d3b4e415fe0f205eac0311d4f498376c393d16033b99ee2279d7e388da67d4c7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f707eae7cae5ff18e0be5af5cad7c072f1600e36079eacdd131f387fa8497afc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043c744b68f876e393f327fff2069325a0c70c16e38cecfabdae14b2957e43c62d820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006312f21d36013a2f4623836c7f2ec753918653de99c42e8608ab604bac996e064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ababc261e6356c24456881ef717f7b0cbee54710cbe5c1a88b38ea19da07fc6100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d09e4064e003f6075c93242d938b8f6a48778bc3da98626d5b1f6a99d405b15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a902ffe64a159ed477e100c107aaaeb6fb1b8db5f6bcd3926aacdf833498002c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018607cd506d08b8b113ae90e12401d8185790bf9f32ce872d2652df5ef2d3ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000267b96ce6d11b8c8dcb736cfee1ebea63ed82bb294052ec7bccb5f8a361383280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b056cc11d13aa2ceb1d1ce7ace05c0e33d319c742fd67f8da23da457c122000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000663781ac294fca033ce50c3d0aafd9313eb23ba8d74d2cdcbf985c1e405fc780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001502d7354a9d205a3d759a45f251fc9092ba40cc33411c6e3be0ec126a0e28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb0c28f9641c06e8689d91dc105a355de517e4965c3d4999b6b96b8f4ed5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000309f070bdf327d9b4b799bbf4818426c1784fc79153c487f400201d693ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001335bbcfa1c16108868daeb5695efc41ed1fd3c552f9d94384cc0ce3b757800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054ab21e12ae5558abf8018076539172ba62aeb6a432f25afba1a20acbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001677548afe4a07ed47045bb64bbaa3fb7c0b260359fb0acac496c3aa2d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070add4a319be51c778c293ad2d87a2c7c15c74579d0f28c5af49785690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000147ff46757da79beaf23cd8caf63d26144205e6b7f3eb091967c9fd77800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073da87dafa4a14e62928be8752df00353e48bb57a622e305bbc55ee4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb095a8b17c324df90976a83e910601da82947d2f8c3117739b5f7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cae94ee664bf9a5edfd33433dff00728cebb3ba353dc8fe2bf1cf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084bdb85bd63edeb6e6102734c9ad20b820c9f03de235414401495c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e819d4f688977963e76a2ce52fc49e74d97b74d64d51eb44a080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b2375268b14c97f26234980aea9dd0a7376bf2c0b93998f83a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c464422cadd2ad36a93ce79be3dcbe2faca207cefdcf19cc120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014bf7bf36854e6dbe86a7d45158cd113a95dcb7399a8ac979340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac3793ad3d34408ee5187f7f77026c73db888c7e5caba329000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b4ebf18f19a6c2e6cc0c22e07ce016655bda5fc55be77ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032d464992ac15ac775bfabd18779a45b74531035ce6735c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138b22d9f769b1f5693083683b188cbe1a8e506b0a1633800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b86cfed8f79ce716bd70fb660043709eb31b40fced930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003385fb4bd33d5fb54e9269815d06f813c1b8c7afe74c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb6a63e0962900b88041927a18d1df9956141e2d990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067045719521a0be9bd171978edc3b48e979bc10cfc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040f9388fe546ed656288e9d2c9aca9c1c4b6d406800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009917ec58a1c7c3a71c230057e5c8710fbad99c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060b326585ebe134ce7c5a31abade3e8c79cbea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a48d06abe3dd4aff6ef48d06d49f95ce356c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006507f79f2c8b5c6a728c8a500119b71dd8900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b26619a179e8c99d6144fd3b93170a65800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000468201f8cf210b05268e3f7c5918bfaae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c953ea7ce21ee3c67c1c4949b4dfc1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e50c1e71c2f25a28ce213fa9fa58a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ac35cf81b52017c4c42af1f749c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d59776bcb89ef8510fce14de2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027260dfa988e8097e10a1e4db000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000827bf851b271b0cbe60be08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034d28bdba333ac742ab56 0x3fb2f034b03f9131adfe953e3ea2f19dfb278edd558b9465f770e41f89c4ea4f1dc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fa33f82c9d75deb0f1d7a37aa3096d72eb742c92a73e608b553660668d9f71115b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002358d2c2496197f39711020bfe42ac778be6a18cb8bb25821cc98a17158301dee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029098f2ae1f68ea59a50c1cc4516a69d97b5de6c0fc6183fe79e52c82cebac1962460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017cc1daec7a1b57d12c90d60397faee39d96581d26d71daabca81afb451dcdfb08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000511ceb0181683f68c5fd42ba31d4ea8fa6300a06fe04f04bbef1417712b1522ed6280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049da83f342188c83396384ebbf692ad00322eaa65f42945f7a16e4a29bf8cac440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000524cbb34bf4fb1ac6da995373c0020844536ae1e4e9694cf4656ae28f804f8c1325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000688cca676ea5bc2ff8456feac88e3073e84ad253fd33f9ee5594b3535561cbbda000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031a721a2a47e063ab8c5c4b8017a71afb323bbd27724be579b2f9bbc0620fe3057800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052791a5f7442ac305f49ce0529ebbabc960f431703435ede42c0ad98ae9564a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001375f4ba133d2255b43199ed4b97c40fe6e409ee6ecc12bcd09af0691e953d21360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000288d8d5338b8fed77911ad937e23b4870a57e56e06ba02cdc1ba9d81f4f52efc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540e88ce8b5bfad294c2fe0a90796f7f0b7ef5ad718f6e5b699f23ce94e84601800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d582b0a3ceff4dc9684bddd5b69421cc310f8de3c06767aac41988856d6324000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010484ae496e3fed399c699322e51a3c44c640e0d4c0bef07d7b0ab2d90488f330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003158708fdef45460eb007a4a0941537b30ca7025897e1468e06ccdfc3db10800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000254cba1cf31c155e899be39c8e5bd7d41e7fbe291520856bebee108952eb990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084a14ea0a487e8aecb4037a562017ab8eda94b9ec42017d106abf0afa95c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408ccc9e36338c97ada1b53864da06f753f0f05230449b7476b85d381f4f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109a48c3cf492efe1c508d08a6e6a4aa5ecd67bb0b1c4156363664ee1e380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055c2cb3b22a3c21953d7a6d314157e1a0c878ec67958d55277f6613e16d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193bd9d3657a7d793ab3675067222e1d9c10d19879c6a60b1858a1b8d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000588116a45aefea711eb3eee40c9a147a5b02e7012f1c3adb999ed00138000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d7c0fa860da4281ec76403287487783a3af2928c6816bb592b10f2d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004785804786b882b885e54016f7dc62f7b074f7deaf8b0e404631734f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab905ae040b6605d2818ee04201400269f101f4b73ab7d38eb87e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d7c9293b44a66e15693f0e44cb082a3834634a2b9d5804036435b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e32c905d32894e52f2fd453a90d7a08087d337bd021cee586b780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016d15b2a9a210209fc22b1551776aa8cb94c86074cc92265f40ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6ee79e14cf5929cc684228f91980b33faf6162cf2ba3402df40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090648ccb3c8d12817e303c04bdd13b7ed7bbcc1e9c30eea7da600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048016bee3445aaeb5c0c80c66cd20755f5e7a929e548153cd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ce3209acf621c4ca09d6deaa7628b7b4f1280ad0eeb6741c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018286ec471a7d2f5cf50c1391f917b2b24c2e8a1bf720c88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae74a8af90e5bea985eb4b63abdc8917f4373110ea76eca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006422aaef83c8b62d5a00707c8d49094a5825825198aaa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d078d59e5e81c389b4d93399376fdb3790fcad83e0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013cfdfda5f60216b904bb03013453ca806760e1b01c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b805fd4ae81d7e7a95837e7727f6c2640eb076f2e3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f296cf12087c92e4ed0f42e0a80dab348a680da7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082867ea0ead8011c6bb75725016654fad26825928000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052a66b0f6e570346cc410bf1f03ae7b495c60a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a59e97820cd48ac22beead04e907649ec6d1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006795713f8676cd4198946920c49dac3df7e880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095629b9e4676ce86d5d2d28f02ff907d5140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000591fdcae77f85457fa719dc93aa66e2894000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b784bfa899dccb0b6ed28c7cf64734a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003178869aeaf3889ff704bf815dd20a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023451063a9f7ad3a248825b5e6197c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fdcb29058b79374ef7a2db375a180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076225fe20103ff8399da7c52180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000245ad77fa44efcc9e4b31663300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095e469788275cea5c7ce332000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030251081eb0ce386e64b5 0x215b19f90d1a6462636a7851a671061e6ae1f2b448254349c65f6c2f63b9c93e347efe6331bdeda8a9546736611150f60a6bbcbd50e 0x47d6a405aa09bc717fac7077e6df04bf8f1bf414e7d134d819fe0f08828339647024917130af4b987da9b64fa6853507bb7d7cd9b17,
  BSMonomPM.mk 56 0x1a4389cada2136735bfd 0x1bd6a428bb658b407bec2 true 0x31130956159e9295e6d9eb5b8a4a5612e4f8438c865c7a4f27a8cb8cf00c1cd17558000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064f534b2f64dceda9a7ab2ee53cb1607dfcb67646abae4d0eafaff4240179b24c3880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1fc3f5de9fffcefdfda2a48609f0e5637a2808219ecf2d8192711e9a210af100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021557124d7e2991c0b917c222161a6c1820f07cdca3bd6012969f04bb9ff2a00b6af00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a94fccc16af8d6b29f6193eb61310d3b4ed826c59536b280c5b02e69da28f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043adb1af49cd1964f66f653d2672c72d78a5bfaf910aab6b340290ddec4faeec55700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c07ba37597519b0a50b36dc785112c6bb059bebbab483206d2db43cefd4ab440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000468e4161c25ccc6fda8eae8d259a9892cd675573dda893de31459bf0557add059f50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d886e3cf2acbac58bd0a4aaa67ee9f94c908a41e3e6a9dfdb12600abe81ba7a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bbfeb9d2a9e2025e295594756be7078cce971f73849e4f34d33f366f75de6213380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000de31301e07a0f3fefb82fe0e3d8c99c55aff366ab184e928c4073ab657cb4ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a0e9f69f96852782ceccf281046ab53504d717980500c53f3b06c3537b7bcbed00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000872b36cdeb000093269c41a9dd180f2c1eb8bca8af67c7ea15c99daca10d4cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e4e139c7e25768fde30352987d6c2e02989e84ed8d93478bc7e1139e690e66d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000353c4214aa008b9d6754d4a803295b16ead3d2bbf74dd2010b02832e1a61ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9a8ea44eee4129a62333736d63d52b88e2bfee1c2faba696396f4fae9b17910000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e625da0c2124ea4771f62a6d36aeee5bfb46afb1e6d1b6d069abe2399fb100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c84fd7bd3b1c607433a73bec472a42f461ef84e38a4a0ee912606342c6f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c6b4646d73cc6f481333a35a2514ca4c4e311791ed2dd5e78998d3b03c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041854999c9616b1db2903af26bef03cf1996c51906ba2297bf45ad9122b3e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064d9f069fef4f35271025ef537cdf9e923d15a1207d55e4c735f3125e9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000599f928aa4363c1020f017e1e44297481d2035bc3c542f8c42454f1e50f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abeb7a1670c4f7237067b98337e2500b6126dc575d18424f84139e83800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f3d488048c63e6885533e19b009904dcca542a1e98b9c8f0fdf12b3ef800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df6094ef17ffbd517a9c1d1ec3c8eb0a78a7782091221110061c95fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f4174eadde7240451bb4c832f5d4319168e8b2933adc40a6b5e480140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df87470687b079e2536bf00e6c0244f3e584c8022d39ece2bf28fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033e64a79d3024f93d793ca745ad301b164d952c034dd486f80bb068000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad63b7df7d4e80b9d6efd7431b2bd2a947586fa6cccd07f7bc604000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001acbdb4cb740aa1ca204c864d28fcbd5f45d9c0c8ec9aa6802aa48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068925983d4c3dee37b89cc744607f989861c7ee3c69cc87aa9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae66831d7d5d332b6a52f4a3259500792aec2d6a62195b962b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003105563ddf1062704a02925defaa9018299754a7b22a55ec1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037b11700bfb35f047c85651b22394da42664ff526439b342e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011cc24c8c59a28a6dc51b48a268e8500eeb99d62d68368f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ddeb3eccda6ef087996607975c502f8efb5dd1359c279ba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f7f9592276c6d8655cbccb25e12327cb2c5afe61a089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aad6af3a8f7e60fcae79483dd3b1b483493cfd22b56000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010e06e7ffc80d27bf358f8514a239151770e527c05d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063fe50305d25fe03d03dfcbb3cf623290fa81587742000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ae52106fa20f0b550db05437a8ca8088c3789aca4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af07ed932dbe75266d2a8cc16362a2c544dd5fb9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fc60415f7ed6df0a656a292e82105bdcce6c82000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df092d07f724aa87a8f4cb7c71280503e69446000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069314a5565fd4f4440dd8e7f0e6d2dddd214800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c7958451ae078e7ddf195548d92c3ea24e300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005df6815bcbb24660587f6189f4b94353b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076f95ec40748f73fcf3d1f846a25b155800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034f45be0b6aa90a38b12ddac34363d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b593db933d8a0e082a11bf51b29e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a7a9a8e7339f09ed6cb6b7583bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000826995a0d28a22ef72e7b1978f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024d0d6a3751e4cd98414369ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007cc43d19e65e8875fb63926000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027024d27282f6b15387b9 0x19000eac830a9cdbaae6b994485496333f5cec6bbd5f4e6575d8cdf80b916d4af8b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d3ee36e2a93d9987c4bb875a97e0540ef657cfb4ccd5cee815c831311c44dd62c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000523692391673e86b75d12137dfeeac48eba493f36eb494e91cc1beb004df2d52000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000344c7ebe56d8436b7736ad3517adda6f0231df5e23f82663668d953a0093a23f641000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036d5da02c1f476ff15205d289e446c334d4cc42db8ed01b3b44c4d3cfa0f121f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a4726d848407653fb8a1fd2d5f7062c115b5db3330342404308e050f5e36f8f9880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a87639e58c2904018f3d294ee06db76e9725a0ee49bb0b95b3f821484c92fe6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ae7de26fc134becb850d463f5592f768b7f5e4686c5d56e338e15a2ab757efa8580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebdc7dca9f8dbb84f42585b879918e643e41dbc78c7d4d634e4ef1465d40a23800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d2fc943ea3a5425f81d7cdb2999d788e0841ec5665d6f40dc092b2705ef3f80cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7d25c6caf4f61fcfe48498edb6e67fdbfbc0fc308df8f3c3ca6e991bbdee3a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b407d5f57fe446bc2152d0e0e17cdc0eb70ddfbfacafb64c3592e1bc2e9309a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059320c7cd0f80bf00c48b6dfb6ed5edaa1ebf582ab885a98ef4d8fc90d98f30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000245bee58ba3487af6c30d9635d69bc294e4a7a420fdece8b4a99e2bd235d55940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ceca30e3e24ca21667ef8617f708fe18a1bf5d3e3fc8f4c8eb642c142673700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000635d328ed0dd7b0d1138e716af03cb67e5bb165a102508191983cbf92236b640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000693d095ade24ad4a94a693ddef01c87e7be3874872e46e0b7e9e9da572430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb236de6bd3c3caf4a85542b5160c314ef196c2b23cf7094d90803a8ecca200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115cec9c32c177c86e52211951bc4a436c1e9d92357ed0c54068f658f64a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c8c7b1daa5954a4ce3a4463e8d985b71fd4fe5eed339e4f50854dab18a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002215512e0e55359e3da3212d599a3c09090d5a7e09f67b1ff4253a636800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d2efd1b92c55534e48a444cc7bdb7df9c4148ff2700b27202bd129a5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032a5321ccf64b9bc471e7eea03394ae7bc288e9acfe0b46c940bcbe5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001662cb07f3c20169b29b977c323fa4cb64c0b5e7623199ce13781ff4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b04ac33be3b7592a1a9da810303140cc2d8ad9218edf8326f87298000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001084af32c3191a06b1d3efa2f2d2acb48442c4cbf8df7508fa8feb290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032cbb8e60dc0b998507eb4c17f630fc405ef277d56bead65b402cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099aa45a3f0724e547d8e67e2f4f636d3733bfd7777ee5dab18fbd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022bcbc9bb9568783cc0f13ab3f772eb2a224f4421384fecbdbbe80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004670d4de96c13a446848fa1a028ef0ae611e041437e4d65bb2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012798a2983fc51f810bb7f7eeb0d0b3d7bd51f0bd61bc8b92ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019674dc11d62ad1d7dac398a77a66281de10d32e8f519d9de8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a0722cdcb39305272d29b0c9d2508f0e750e4dc2847a74d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072bdd323805bd55ad6a96c9a2a79d6640e0808b2fbf7554c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026e4c79600089f9f738be467a95cce865d294daa64b3b160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001925ea445d6caa8d350edfaca2dbea2e029d8bd88eaf6680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097c05166f6cb48c1b70a6d13862190a3a1ef7093244b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043a92b58ea4dbe4ca681f16c373b3ff46d62c391507c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001beeebedd7d74147cc461bc59be875f61aa2c27f375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008966f20600a7d47cb5c7eb241a72c128d24e3db0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cee30c3a83a9bd04a0b193e8060ba2d87345c6d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdfb9e9110cc834fbb6466301086b19262920de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fdc83ce1aaf1a008c46a6fe9f06da93bd9d5a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd2156b1121d6fcfbe7d27d6a7d54128a57080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068c2c2c1a8f9a690aea734bcf40c195b6b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2d16bd9bea778f43a17f8921705c5cea8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b2aea145b3cd5ec04a785bebb1046bd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cf42b73ace0e001e1198ae4c6567c700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204be5061c998dae3333148675f64900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c4ae3fa5f4e70f4915ffb1c7c1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000705e3a4de048477cd37983cf49c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002731ce98ed11262481a03ab8e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008740e2f5e4d127bbc31c8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023272cd39d7a4767e352b 0x3783f6bde80dd9984338ec402b551b22c18433a138c3be82035f4c3e1088a7a283b95164fdbdb138d43af7adb0165ee61573e2a073f 0x1a109755ae5fa351e42f965afc5ed51e39046cb975b49ba1d6e06a51f1b19914f0a1423e30e8ea4adf88ea76d85e25f05d5ebb9a88b,
  BSMonomPM.mk 56 0x25ce11e73cf69bb63477 0x155934240ab346874b65c true 0x6925146dacd616f16a1740d447d3094f528fab9d142d3f0bd6f512a621b5e71dc1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007cfc4279f87179b688bbcb2abe97b5de59505ceffef06bb31f25972ce038dad3360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d057b1f5c38249e7d6f52fdd84d65013b1d0d40c950452422073d45c265a36fd54c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd50420b8bce72de55fd6c53529bde28b8d1e9c4b23b4d961fb9ade8fe98eb892900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004238927efaedf72829da2f975f7231279fb1d6879c126cad845869846ce42b5dd880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000525328857f933afc5098777410492d980a73b5b4ff34171b0f4d6a6408bd42c863c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000815da9c2d4463b76b1b8bcdb913085835f69f3344781155ad707d1618279717ff100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a45c2e881dfeeb77634895ee6beb466d89325d451f7d3daa8c78e45ecd367623c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081b879e6b4a41883c53edd36d99330cf0e38b0c97d8b191dd929174bb89a62e16d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a84e28ec8aa8783a02ffa5d2560fca02c0a0c25054e8468256ad44588bcad77d9a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d5dc404253ead27e1caea729290ba6672d5a197a68b08e195f7dcf5d33dd7d648000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006661e26e65522ca850956d25c5b99342ef26c0d2cecda45bac03ff16ca2a9e9c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00458c7c6e068cf0809bc7b0428a9c9a6d16d37999b1547efd88af6c9ebafd2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000286a6de37c70ff5fd748da429377c018353226491fdc650849182628c1a229f0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008070aebace27318723f33c50798c61ae0aca41dc24d24a2616c99aecb53e77100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af9a1b1521dcebe5b4aa45be96156f426b9f325dd79db674f54f6bd1b2135120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018bd6a5cd27d51fa8fccddb2cacb8cd0c0145950b95992f4432fdf0d6b2da4300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000222ad19cd4477b1b1b3b9eb8794eb61c28226987c82021fc95198b53d4160f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038a7496cd52f2f53530308aa31df1c1414dadf97b469e7989c6faa2e6479d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e7c8a2e4635362c8434835f1950501c0e5c91d3b863f8aecc1ef6debd7aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062cd7c54d559e6c8ec7c45b2a90b524a0a0583614ee1af4a33f01bb492c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087edd37ab17040052c12606f6ea9993badac6df67e2a4bfe05b5bc7e49e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085d901440cf6b8b5da98cbe5ae33fa91564ca7ce1a7f5a135a435c3b010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b44c99c4a49a37a38a83ccc614a7233847d7e95d8733d10f0a1a67bf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f23638581f8abb46c4bc564e263afbbe74dddfb2baab959a6ffe1bcb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b93a6485e477ba62d3b2a8c3a0a209e70c86ac4fa84db19b3d56fa80a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a6a6f19339258ef8f28ff2871f4a3e35633540bb74d369e31d2faf4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000947d48b32af8ba076d5f5f0443f4bfdf2e434d1b7201fb28c0e66b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005489e78fb99d8c79579fa8d478c5c36fd67e080156e1ad07bdb5a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d4783877f5b93e9b0ab903b2f1716dc923c9609982e1d9df9dfcc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f699882b670e983ee3ddb82520c99bddde0c362d473d916796080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002df8b9e897c0938c7a0ebea7839737d318a00a886479081ccd8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000159d554c768f200182ceb9c25fa3ee97b189301d904336e6b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011be3c4bee55fad73c2faf9e36e2291d148f4683167caddaaf400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f93db3271fe3a2a865eab6dd4f5b5cf8999102c2644fc74800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005563c51fceae090b512be1c9c5c405e2a2ad5c5cc88eb91c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025b30e37180ba2282c151e998e066dd5a51d9c3909c4bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d9c8e00f3d23368ec4799550377547752dcea7af8e458000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c93a1eb08d2e1b9b1dcb01909a857a5920e071344d5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000385ec50fca5a4e9f1886e43691b6ec1b60e11a5232b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000194e1505095a39241b785c5173e8eabbe956f8dd59900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000781eeed1fc83a6817d4c13988a34720e373741826400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036cedd5513bc6f60fb6e716bcf8811028dc61eaf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb8cb4edec91dacfac7feed295f4245f566e436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000563f92fe8936ce6b347b165a6e75f9c1b9f4520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf7dbd066654b5ac1be1b0bb826b3025a8b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e27a4f3ede6b435f7a051c3592b666161400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ae73ecf766898836e8bfbe41af39ae5740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042b87e72627727e2388385d28614ae636000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000485152fbe931cf4dc2e04fe7447ee07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ba344162d133e9311d0a3e886189a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128864fa0c1dcb18b4b75efca8ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005867df2fb160aba486e8ff8aa7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000207d5968657784389c599755e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000531f452617d500d4de6a05800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c6b45e4c1c173a3d486e 0x34928a36d66b0b78b50ba06a23e984a7a947d5ce8a169f85eb7a895310daf38ee0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f3476c50271f69ac1e75f8dd4832d1639714b8fc9995a48e10b20c0b37c0f334d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221320b1c3dd15a84f6b17613d33cc7fa1ddf79d9263ff192b968869fcb3d6c0296000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029e51d54aaae9625afe3b6ca57d00ff2eb2721ec921658b482e62219db35dd328e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065eb54ef6685b1f69a0d89b802fce438c2741ba194518b729678fdd719e0a1b1c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080194111a190cf15349bb88afebea23e6e60f23f619df230f25a402b716862a88a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b3ff824e3ada706d153a47e6bb671538c585b01765f6ffa595475167e79ec31d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2cdfdabcd967ba25429c670d72b93948e7fb704d0c5b5f3d89cbc3dd1b0cbb377800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a3638752fe8641721969db83a532676713f5d1b28c09f92e4cb21eb681d213904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b32f787cbe82725eae13dc4c2c121e5c19e3795ff35a5c8eea58931b12aa608bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032a07a67e1213392e9465bdbc01adaf69cc1b4fd6bc160afc230ea05f709608b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000439df37c75600b7d70d1cabd3a3a678519b6f34258b845d44b026cbacc6b85a02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000103524a0fc77d6c1575622c9cf9b6e3ed154367c65eae1434517942481cc9fe500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001601910ead68171c434f418bfc75d523bbdc6bf02529a1149e4284fd6ce5699c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a9b4c7e8666484fa9db9c9be41edc09fce587a93e2fe2963035f132cd10914000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005096c72d12ee1d4f7856ddb3212ff950b899bfc9c6e3493f2ea6bdb0cc39c2a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b27f10737efe51700962600bf4e0154551c0b07bf6fa7b5e8abece5957a78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6d6c0b22fb9b65d2950b122a682ac1f7b0b6c65329437f66e6117c7faefb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013537dc232e83c48e5470a865ef458c013e7aab392e22ed1fa9a89218ef1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab883495dd4a41f490b2f63bf820000f2db19966f376c65e7a097fcac206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da3b8fddd19b5dfd3e040ab7623d11b3d685fecb11db80d77eb3d58f46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000286ea297e328630974ad045ff0ca8ace2f75703d03139ddab0cb56f2b4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000239c426d3ac2d35561914ab445d3d06e7f98cdf305799e090876fb5d4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f24c91c09bf350fe212238a9c9b6869f3f2329fe4b4d06ea209075aed800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002201d77eb9035d3adad52390dce0ad4ce41a94d31fd8727e610a4455c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ac0a07d158861402cd8c0380a78e4c6b8d5f63d25372521a5b10ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1bf8c704dcf1de0e3d794cb7ccbb4f0e412bb70612c5635304dc100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e542e0d4301074999772e0773ebe1baf5d43dc4b2e1a92a24a4ccb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000103de602857cfe3018b0fe33b773561c585c81e3fa2bb44301b6100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010e03ffb8af7796ddc4344629e28e3b35f10ffc6c94dc922cbd7680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000836df834988044f5b50c79fe47a2e29f4f607208d1f598d60680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075cfe6cacbd4434162f4d813e8ed09a6674bacffce1d2fc29c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035f297e02caf5575a236449159f49f5ca9e00049febc38b740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000282c74281a937b933910877ab4284570f4b340b80e80e80b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d728f9e479dee6a9fd5a505a37cbb7181c0f7a014194d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa2fc5b8108704a5751a22970f8b81f45fecf82b3f1467e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b1471528c002579c4914848390b105a18eb887413e720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022a1c243d2b446b00df04648fd352ed597dd6a03d56ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6c651a1961ce1e7c3bae68199049ecfeba947cea480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000556810f0439e1954757ce6cfab228728eb1b2c2da700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026aab838dfc3024053756b496bb501ae83019fd8d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c545eda76493c51d92b4cdd87e8327f54fa81930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047bcb18815634f904133ab04a18c0584f303ac8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce7bff1c0d65e045502048352d802c16290b9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ea9f3ad01709983a21081448062480dc7f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd0d35b4843c6e14aecff01abb7ea55bf610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000541afcf6ba8740f0cec73b92f7921721e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070f4ed432125fa44d0b58750e5e2a6b740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e55de9d5e26db827aea446e01fa47d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027eb6e58f8295604e04ace2db4cb6b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc982ea0339fd7d6e285a5806b7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006fcb266936984db5ef7961c54800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a90f81db244f5c1ba206a5d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000699ec71473c140924c1c044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019243c54d2ab9b88d1ecf 0x7f3f8debb960463c48b335397f6c02c38cdc95b9b6cc5b6cd01c5e819e48783f68df4cc99b6e351aa161008d1791011db7ecdb6666 0x3ad7d1082707eccfba9378691249f1ef363c117189dafcdf009020a8d3ba21dd72213c592025b12fc9e532365075624c233bd1b073,
  BSMonomPM.mk 56 0x2e68e9fed0cbfd8b9b30 0x1096311fdc2285989c386 true 0x385bbb47b4c560690413b84226e6f3d6d9202ecb7fb7db8cf99f15d9282bb97009980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048421166734d56bb45fd0851917755c95d61fb863c4d0af2cc5b152bb6c5d4c81c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024874eb7f52a988feaf0563dd6d80fd25d527d251526930ac7b7b4163b38c8c89dec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f154e76ca276f15dc9a24261fcd9e523d82202aef78f8298df5ed4eb8730b7ec60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d41915d516a2d4aa4a20ba66d0e0546eee94d8b591e25fce095327fb5441cb094a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f114a97c46953eea7fc728b0ea7e773e583e05bed08b06bff7de8d4287f50707e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000953fe10be88a6304ab49d2cdd66cbec6f7438612f17f828e231379c4435353e70860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019665d447f210364bfb3ec84bd119922def1ffd5e6ffff1122732e1fc2d3756aee800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071c65ba0f662d21aa441c555d451b39e86a1f7034c72cd77f9b70db31959c61662c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000174f517a07dbad2dbf4164d270c6adabf432191f9c3f3cda36825ff245c98a0c44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036277d0017562946c6e042f454b52f496255e136f030ab6456ab4306c2e2f39b650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d1c6382d979047cbfa8240123c6f7f20c970abf74efb5fd6dde1d51af61e4b3d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011489fd8ebc19df940543303d4f8e1a4508bf89b50d016146898e6b6ca213d79cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004df9152382635ad66d5663bc60ee4a2c7d55f77abfa66bfd94f4d316f85ab3300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e216c01493c320f2389ccb8546bd87d001ffb1da8130d2975f08e83bb2edabc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001429b0c51fc6133c4b296510602316ae7baf17e4ba8ab0fd677d54a0c6cef9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2c64bcb7b279938a60a7c1307bbf5fcf97337444785b7f3dd13cffe56b12bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c3303edcde6f70d996b6b6b8d993c67234da8c78dc5ae7eb6b7d2fd0f6f200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013ec9e093d70c2da1d4e195d6be743e16de471a16a0774cc12e4923b0dbe0a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085360a93a5e07b8bf834541f7393f7b55ffae6d7068372933781f04ec65c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001db8c5053befbaea0373bd52cd339c45458b39b91fd603fe55a7f31a5f7e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dece7d44481bc5005554b21f98b3489d9ffa74e38165c603592ad23e81000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000223cfef1cf94632718b170b5e0365db277f3c42ece20d04607210aef63c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011dbb3ab8c175d1cf0c4ed133d81c66cf674778cd7a7fea09b7c643ca600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec1c004a7b2e87ac11e515f0827a919b62175097ff1ca71d2992553320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011bc5d871e3908e4367d5f5bd7ce533771caaed723936038670023cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015af869f0baecdfebf61fc7439221513580096bfb2100825fd8fa0ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dba5dff539360e8ccc7ccfed9d7d6fb7b4832fc2e9450ae8a5b7ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0b1a0901578f3326afba2f691009050ca1b5aa29bb304df01ce5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084e981dd883d632735d9219dfd8678b9f36d0e9535b531f723a08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000545d6aeb1fa68e9f48205ba4a4c61d477be7027c34f507db4c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003edf4eff99c872de97e08432720742bcc599ed2572e3b2126a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d113cc0e6d0ca840d148d0c01fcfc40a79a6126cc73df3eeec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000172c89b22e8835a6efab71723fd881f896b33f953d6588197800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d89077830decd6e5ae586593ce2272169cb7201de4307d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069c736713592702dbdba37b19bb399f9b8cedb9f953e2680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a5909a22e09e52d258e7f7d99b3c21031c58ca651004a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171bb86efb1c485d6dcaf8e874f0e48ce37e0e4afe8db000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440a24a414c947e32ce2dd120a1d99bec0cf98ffddb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ce62d94ebb36be91542e8e1b92059036874edeea820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084ff7fa5cfbe327913613f3ef7d575a5144fac6e2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007664b6b7e35e695f9b11bd08ddcc3fb7d21c7fa100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c06a2100604f8bc2c1a5dfd797432ad2fe00ac4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4ad9089d91b9cff76be4e9cc0655ec436b76e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c762cd5132622600137358c04384088b78f88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009cdf0a08d93a422424ecb32def72821ee9900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ccabd8feef0e4eb8492d2ee14d1df4f44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fe08b7fa27316d2544f0a34599e7ef6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e90b4ff8d605c6eebd11fb1f26f1d88000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021de8a56d6913bcd9f3831c09c38870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f47d844863a1e2f122249a7c53b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b624ac6d11561453d02b74bd9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001984e925e91cf6ccd72d6f01c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004773ce5ac0799b9a3627ec20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144522e051b9a7ee943c5 0x70b7768f698ac0d2082770844dcde7adb2405d96ff6fb719f33e2bb2505772e013300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078d83fce0238a56dc859f21a019891244fa2c646bf4a86c571a8808bcea987b8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df5890d9cc63878d361542816ac2a9e1a85021be298cc4e2d3c24d1a36e62abc0018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f17010f3bb12e79fa4025dc56fc0702660b38d119e06e81bc4eb6d1dd649509800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046fd4bb2c9227a9a1ab1422ae5264f0cbf05be12ef2452e4a5f11586fa563416c8a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b4d425ce9872f2bc60405efefd5614646640241075e1df58630d04a99b68082040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008aabd6aa2da29a26d4d83b936b3b60dbcb9307b3b93a29af6a8954556a470e8fbbc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015522cbb9689a640705701400af4b31e028f245a9c91b8f9e719abe8ea5db8f35400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b01ca23f7e7260dc7eed1f86e5d70766f36ebae955d1bea42695c98599f5da84d1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a0664b40c6c77bf0cb2cdf2623cbb1ab925865fe4805d612758c92b17a3d3c274000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052d409c54b0340599861f2c7cacd01f029fd56bb9a1882d5e07f5559f37aecdf93c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000127c08a37e0462864768901251fa2b9b885a035a1947ac2c61991c8e4ca8b50b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200cfaf6143f7e390aa86570a00c980ff640e45b59c3d04d90a34fcb45bef5aa53000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086338436d56af166b9c4c2e508eea5db96e7b680f76c532008216c16dce1fe5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088a03cc5d5f6143bf130f716d19684161417fafe89188c17bcd4739e33a04d56000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002962502bd2fd7c2b726b18e015bf3bc15db258b1925e168d6e5c513cc3ac9fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a1bef08428acea673a5bf9350ba4b15e675eaefb0fb8a86f8ceda1abc30d04900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090e381e3207ba00ac7fe4cc419a61e2bdf14e0217d8baffff0c2fc046bfb34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003afb33230d2bb1d1a7e5069f7249541f7aba3064ba841188c613c5f382a6f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001735b9a42eec10efd9949f4519773025af5516045d30b589ce228e6355bc20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000649c9e79dad13893acd75efc17796ef6c80d56c37ec11bbac0ff95e3f4036000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c8f0eca893335f4e2734d84f78979b12d48eab83a750bf3d2f1bfc614880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083b2fcea0007eb14f2203d207dcf0de54e39cefe7e57d241f107ec873d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041295ee49dbfcb1d93c8567a3e227bcfac5038aec52c8e71f71d181818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085d6a421f100c2923456575ed6670360b79b32dedf767d4ee189ddcf15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004976c5ab8d4f95887e272555ae98f92cbbdb43b5531b73cb64d39777c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a72fc2ebe40c368c18f7f205867581934e882d54ae232f18b3b7c208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000405f8b950c498601184ba360df8e8665a99936aef306b8a1ee0381b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004297bdd7df4d2a295e4d0a1b6a15bc0d27320349ffec4c6bc661335000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0c23a487d825af2fd64ab60085ccd3d31b6c04d88b6bede720780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d6b6603bc999b9d5ce8894a619ea2865f403be16d0433302810800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017922112e817a3b788812aeea1a7a943ccd05f6d23e1e594cbb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc25a693f803b969a0eeac598b0d22d3bd701e036db16ed0c220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d926bbd6d5fcc7ebf20eb882534e9c72796a84cef1baff0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e4d7c3b172e8b1cb007a970d478e561df51c0db4d4bd5bc70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033269ac48e684f68979d4d71976fa011f8dc122f6a1491c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed89c1b429e450bd4e34aed443cdf0ac96b405cc8215abe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cca48599e88785a858324ed18672fc32651ddc2d70b05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bca8839205d6694ee570874ead19830491dd462d890800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026e8737ea4f68b474d1fff93758de82baf58050983580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000629dbbd62c2464668d3b87beb55ad0b7d95ffab9986000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005859be91c9b79eb37f1d8fc5e24f1c67eadf6ce970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a664da07c8c7a6e49db7a2db5741d9b6500f8d6e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091f11c8f3c17ba73c06cc5c3ce3e70599643eca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccbef30b37aac98f767a8806d9d766575bae8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9184bea4a62943acb74014c8b888203e07c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b07daa46a54485126c94fef413a4204ebde000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082529427b54e46902012f83a1bc539e1d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000641de656bc9e3b4e2cb1d7ad2ef6eeef40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d930ce3090b8b41b2791c25217e2838000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021b8447283a3d7aadc59ddf6c7e3960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f89c7b093b0d3ee8b623a555d1a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059f3ff2c18255486cd31e0d7dc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191def0b94cce346d87f1d3e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050cc00ed54b8e116c089a1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012263ccec70eb528b4911 0x3aafd1d0792a3c7c566f7f5810c4f845246e95f679bae481486d3d9a4393218bef435ead2a489e0e523ec09eebd409fc55f1d674207 0x7efd6d8522dd5f38dea18b673c8dde98474c7567d5adad6ec9bc9e9637052904f1177d56c32502cb071dbd68fec36525bcc478b857b
]

private theorem c2_LHB_3_hne :
    (bsSlice 12 4 raw_sep_bpH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LHB_3_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice 12 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_3_r0) = true := by decide +kernel

private theorem c2_LHB_3_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (12 + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_3_r1) = true := by decide +kernel

private theorem c2_LHB_3_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (12 + 2) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_3_r2) = true := by decide +kernel

private theorem c2_LHB_3_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice ((12 + 2) + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a)
      (bsT2DListOfInt c2_LHB_3_r3) = true := by decide +kernel

private theorem c2_LHB_3_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 12 4 raw_sep_bpH_cH_2a_uvs) c2_LHB_3_pms = true := by decide +kernel

private theorem c2_LHB_3_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LHB_3_pms ((c2_LHB_3_r0 ++ c2_LHB_3_r1) ++ (c2_LHB_3_r2 ++ c2_LHB_3_r3)) st_LHB_ccc3.1 1736634951841997184 = true := by decide +kernel

private theorem c2_LHB_3_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LHB_3_pms ((c2_LHB_3_r0 ++ c2_LHB_3_r1) ++ (c2_LHB_3_r2 ++ c2_LHB_3_r3)) st_LHB_ccc3.1 104663813044174507 = true := by decide +kernel

private theorem c2_LHB_3_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LHB_3_pms ((c2_LHB_3_r0 ++ c2_LHB_3_r1) ++ (c2_LHB_3_r2 ++ c2_LHB_3_r3)) st_LHB_ccc3.1 110653508844710 = true := by decide +kernel

private theorem c2_LHB_3_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LHB_3_pms ((c2_LHB_3_r0 ++ c2_LHB_3_r1) ++ (c2_LHB_3_r2 ++ c2_LHB_3_r3)) st_LHB_ccc3.1 4937699488768 = true := by decide +kernel

private theorem c2_LHB_3_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LHB_3_pms ((c2_LHB_3_r0 ++ c2_LHB_3_r1) ++ (c2_LHB_3_r2 ++ c2_LHB_3_r3)) st_LHB_ccc3.1 1144260279740 = true := by decide +kernel

private theorem c2_LHB_3_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LHB_3_pms ((c2_LHB_3_r0 ++ c2_LHB_3_r1) ++ (c2_LHB_3_r2 ++ c2_LHB_3_r3)) st_LHB_ccc3.1 566838448441 = true := by decide +kernel

private theorem c2_LHB_3_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LHB_3_pms ((c2_LHB_3_r0 ++ c2_LHB_3_r1) ++ (c2_LHB_3_r2 ++ c2_LHB_3_r3)) st_LHB_ccc3.1 68572823331 = true := by decide +kernel

private theorem c2_LHB_3_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LHB_3_pms ((c2_LHB_3_r0 ++ c2_LHB_3_r1) ++ (c2_LHB_3_r2 ++ c2_LHB_3_r3)) st_LHB_ccc3.1 525479265 = true := by decide +kernel

private theorem c2_LHB_3_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LHB_3_pms ((c2_LHB_3_r0 ++ c2_LHB_3_r1) ++ (c2_LHB_3_r2 ++ c2_LHB_3_r3)) st_LHB_ccc3.1 915126 = true := by decide +kernel

private theorem c2_LHB_3_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LHB_3_pms ((c2_LHB_3_r0 ++ c2_LHB_3_r1) ++ (c2_LHB_3_r2 ++ c2_LHB_3_r3)) st_LHB_ccc3.1 295 = true := by decide +kernel

private theorem c2_LHB_3_hj :
    bsCheckConv80JoinFast c2_LHB_3_pms ((c2_LHB_3_r0 ++ c2_LHB_3_r1) ++ (c2_LHB_3_r2 ++ c2_LHB_3_r3)) st_LHB_ccc3 (1736634951841997184 + 104663813044174507) (110653508844710 + 4937699488768) (1144260279740 + 566838448441) (68572823331 + 525479265) (915126 + 295) = true := by decide +kernel

theorem cert_LHB_ccc3 :
    bTube2DEq (fStageC2Chunk false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_ccc3 = true :=
  cert_fStageC2Chunk_v10 false 12 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs lit_pURev_bpL_cH_2a
    c2_LHB_3_r0 c2_LHB_3_r1 c2_LHB_3_r2 c2_LHB_3_r3 c2_LHB_3_pms st_LHB_ccc3 1736634951841997184 104663813044174507 110653508844710 4937699488768 1144260279740 566838448441 68572823331 525479265 915126 295
    eq_pURev_bpL_cH_2a c2_LHB_3_hne c2_LHB_3_hp0 c2_LHB_3_hp1 c2_LHB_3_hp2 c2_LHB_3_hp3 c2_LHB_3_hpm c2_LHB_3_hs0 c2_LHB_3_hs1 c2_LHB_3_hs2 c2_LHB_3_hs3 c2_LHB_3_hs4 c2_LHB_3_hs5 c2_LHB_3_hs6 c2_LHB_3_hs7 c2_LHB_3_hs8 c2_LHB_3_hs9 c2_LHB_3_hj

end TruthMines.UnconditionalPrimeGaps
