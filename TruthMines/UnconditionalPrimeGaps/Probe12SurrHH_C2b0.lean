import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_HH_ccc4_p0 : List (List Int) := [
  [
    Int.negSucc 60100726314529, Int.ofNat 115177408222442, Int.negSucc 101089261949999, Int.ofNat 80627782715661, Int.negSucc 57484840507888, Int.ofNat 35418596043232, Int.negSucc 17371002092558, Int.ofNat 4897825985106,
    Int.ofNat 1945002326351, Int.negSucc 4276402210445, Int.ofNat 3797010389030, Int.negSucc 2168934915395, Int.ofNat 581631273094, Int.ofNat 397262486075, Int.negSucc 716977444677, Int.ofNat 607419462926,
    Int.negSucc 347294042025, Int.ofNat 124717964808, Int.negSucc 5650278640, Int.negSucc 27615934759, Int.ofNat 19981669235, Int.negSucc 6040153331, Int.negSucc 890066728, Int.ofNat 1406437418,
    Int.negSucc 128411370, Int.negSucc 453666636, Int.ofNat 227098866, Int.ofNat 97556779, Int.negSucc 102083433, Int.ofNat 26471542, Int.ofNat 48438978, Int.ofNat 13916098,
    Int.negSucc 59270558, Int.ofNat 30564180, Int.ofNat 4589491, Int.negSucc 88655262, Int.ofNat 83440834, Int.negSucc 59692677, Int.negSucc 1982567, Int.ofNat 80717012,
    Int.negSucc 117384613, Int.ofNat 86486598, Int.ofNat 208633, Int.negSucc 90602488, Int.ofNat 152141750, Int.negSucc 47963861, Int.negSucc 93088518, Int.ofNat 67882794,
    Int.negSucc 114885619, Int.negSucc 96712615, Int.ofNat 203834696, Int.ofNat 182392064, Int.negSucc 69159750, Int.negSucc 100227589, Int.negSucc 8016779, Int.negSucc 6135702,
    Int.negSucc 23688272, Int.ofNat 15590130, Int.ofNat 45023159, Int.ofNat 16687962, Int.negSucc 22012807, Int.negSucc 25083109, Int.negSucc 6505977, Int.ofNat 7707785,
    Int.ofNat 11067878, Int.ofNat 5775810, Int.negSucc 860074, Int.negSucc 2969376, Int.negSucc 2474039, Int.negSucc 1390731, Int.negSucc 149030, Int.ofNat 245857,
    Int.ofNat 220873, Int.ofNat 176752, Int.ofNat 55491, Int.ofNat 18169, Int.ofNat 3041, Int.negSucc 3794, Int.negSucc 646, Int.negSucc 1196
],
  [
    Int.ofNat 22626773913058, Int.negSucc 43133123264188, Int.ofNat 37198055270531, Int.negSucc 28617541040678, Int.ofNat 19006499871449, Int.negSucc 10018372850666, Int.ofNat 2946441981846, Int.ofNat 1550051089985,
    Int.negSucc 3512058901385, Int.ofNat 3534635020788, Int.negSucc 2477299839718, Int.ofNat 1153422522266, Int.negSucc 109802637851, Int.negSucc 441780011812, Int.ofNat 557364948246, Int.negSucc 422634476934,
    Int.ofNat 223066232496, Int.negSucc 70898659356, Int.negSucc 3468420586, Int.ofNat 20147799762, Int.negSucc 12400020713, Int.ofNat 2701800670, Int.ofNat 1159623009, Int.negSucc 980337482,
    Int.negSucc 95270020, Int.ofNat 365512730, Int.negSucc 73973965, Int.negSucc 127117826, Int.ofNat 163497870, Int.ofNat 38797849, Int.negSucc 67983193, Int.ofNat 107091755,
    Int.negSucc 71480604, Int.ofNat 1037878, Int.ofNat 7465955, Int.negSucc 138863429, Int.ofNat 145981294, Int.negSucc 132205798, Int.ofNat 17878056, Int.ofNat 154026056,
    Int.negSucc 241076722, Int.ofNat 180621633, Int.negSucc 61436, Int.negSucc 183761843, Int.ofNat 303668179, Int.negSucc 93528997, Int.negSucc 188254203, Int.ofNat 132841331,
    Int.negSucc 225050677, Int.negSucc 193161860, Int.ofNat 406751142, Int.ofNat 368998486, Int.negSucc 143803951, Int.negSucc 203131050, Int.negSucc 9562849, Int.negSucc 15610245,
    Int.negSucc 49211577, Int.ofNat 37117166, Int.ofNat 87186389, Int.ofNat 30317893, Int.negSucc 40114003, Int.negSucc 51159774, Int.negSucc 15018037, Int.ofNat 17871561,
    Int.ofNat 21947900, Int.ofNat 10192996, Int.negSucc 763653, Int.negSucc 6040343, Int.negSucc 5385453, Int.negSucc 2361745, Int.negSucc 417526, Int.ofNat 437269,
    Int.ofNat 539878, Int.ofNat 288304, Int.ofNat 132722, Int.ofNat 35547, Int.ofNat 164, Int.negSucc 2704, Int.negSucc 4003, Int.negSucc 1191
],
  [
    Int.ofNat 112840738393913, Int.negSucc 216258398591076, Int.ofNat 189866234930728, Int.negSucc 151617838053515, Int.ofNat 108477846750291, Int.negSucc 67457397182916, Int.ofNat 33958931985501, Int.negSucc 10758267948343,
    Int.negSucc 2133192828639, Int.ofNat 6810445530933, Int.negSucc 6364166793287, Int.ofNat 3769589780165, Int.negSucc 1137032668453, Int.negSucc 522042083931, Int.ofNat 1094596951546, Int.negSucc 950603047558,
    Int.ofNat 547538231539, Int.negSucc 195909694849, Int.ofNat 6481848593, Int.ofNat 46405159070, Int.negSucc 33966952319, Int.ofNat 10972693967, Int.ofNat 663997665, Int.negSucc 2088086192,
    Int.ofNat 222275128, Int.ofNat 631247676, Int.negSucc 264879751, Int.negSucc 172488817, Int.ofNat 271618537, Int.ofNat 3641895, Int.negSucc 93645852, Int.ofNat 128250103,
    Int.negSucc 69117954, Int.negSucc 4866769, Int.negSucc 1839643, Int.negSucc 119503097, Int.ofNat 133652649, Int.negSucc 134765992, Int.ofNat 30083971, Int.ofNat 140497124,
    Int.negSucc 233776520, Int.ofNat 181415375, Int.negSucc 4039228, Int.negSucc 176952511, Int.ofNat 300195883, Int.negSucc 97631728, Int.negSucc 187863581, Int.ofNat 131094385,
    Int.negSucc 226398231, Int.negSucc 183942468, Int.ofNat 414192512, Int.ofNat 362685895, Int.negSucc 153043594, Int.negSucc 201783529, Int.negSucc 5400533, Int.negSucc 17337039,
    Int.negSucc 48721232, Int.ofNat 40320172, Int.ofNat 85976051, Int.ofNat 28346603, Int.negSucc 39936444, Int.negSucc 51437402, Int.negSucc 14609175, Int.ofNat 19008488,
    Int.ofNat 21631819, Int.ofNat 9662485, Int.negSucc 619071, Int.negSucc 6195912, Int.negSucc 5431247, Int.negSucc 2183969, Int.negSucc 453734, Int.ofNat 452215,
    Int.ofNat 559519, Int.ofNat 263489, Int.ofNat 141579, Int.ofNat 30185, Int.ofNat 381, Int.negSucc 2362, Int.negSucc 4378, Int.negSucc 944
],
  [
    Int.negSucc 71093640373336, Int.ofNat 135015403307446, Int.negSucc 115112305932506, Int.ofNat 86824913661917, Int.negSucc 55936710634475, Int.ofNat 28026048741775, Int.negSucc 7041421093911, Int.negSucc 5455393208197,
    Int.ofNat 10212327257028, Int.negSucc 9526264307563, Int.ofNat 6181676018885, Int.negSucc 2513086900854, Int.negSucc 111201842372, Int.ofNat 1319769642935, Int.negSucc 1420213298590, Int.ofNat 971083808488,
    Int.negSucc 447325395382, Int.ofNat 94234899964, Int.ofNat 52391538698, Int.negSucc 66235050000, Int.ofNat 33836335633, Int.negSucc 6523631582, Int.negSucc 3306982742, Int.ofNat 2417185949,
    Int.ofNat 122959354, Int.negSucc 858439511, Int.ofNat 318079659, Int.ofNat 194354731, Int.negSucc 109850769, Int.negSucc 20922078, Int.ofNat 111367141, Int.ofNat 36440312,
    Int.negSucc 131573633, Int.ofNat 79412020, Int.negSucc 24157258, Int.negSucc 135395594, Int.ofNat 140018482, Int.negSucc 120889450, Int.ofNat 21427517, Int.ofNat 123932206,
    Int.negSucc 207982465, Int.ofNat 169508987, Int.negSucc 9635548, Int.negSucc 158986169, Int.ofNat 292821826, Int.negSucc 109510672, Int.negSucc 184312795, Int.ofNat 132358172,
    Int.negSucc 237200224, Int.negSucc 163193661, Int.ofNat 431772666, Int.ofNat 340025721, Int.negSucc 162711509, Int.negSucc 194323518, Int.negSucc 8028850, Int.negSucc 14226652,
    Int.negSucc 45296180, Int.ofNat 36932806, Int.ofNat 89458191, Int.ofNat 28212071, Int.negSucc 46658664, Int.negSucc 49167744, Int.negSucc 10748924, Int.ofNat 16865559,
    Int.ofNat 21884488, Int.ofNat 10625499, Int.negSucc 2197961, Int.negSucc 6057132, Int.negSucc 4878354, Int.negSucc 2591484, Int.negSucc 204855, Int.ofNat 503257,
    Int.ofNat 449836, Int.ofNat 336419, Int.ofNat 102272, Int.ofNat 35217, Int.ofNat 2690, Int.negSucc 6340, Int.negSucc 1891, Int.negSucc 2038
],
  [
    Int.negSucc 77403906334097, Int.ofNat 149475541354849, Int.negSucc 134348350882221, Int.ofNat 111849733817975, Int.negSucc 85437595130143, Int.ofNat 58868554193826, Int.negSucc 35420309716040, Int.ofNat 17275363008491,
    Int.negSucc 5226763050538, Int.negSucc 1227866650521, Int.ofNat 3472838307398, Int.negSucc 3209816084965, Int.ofNat 1947872548325, Int.negSucc 696687277201, Int.negSucc 89704763804, Int.ofNat 378918996946,
    Int.negSucc 348305250463, Int.ofNat 201967738979, Int.negSucc 72248592095, Int.ofNat 3771878458, Int.ofNat 14328119194, Int.negSucc 9770507903, Int.ofNat 2284788902, Int.ofNat 879923553,
    Int.negSucc 808635409, Int.negSucc 26767710, Int.ofNat 344472275, Int.negSucc 164886002, Int.ofNat 60252179, Int.ofNat 34290122, Int.ofNat 28041883, Int.ofNat 34042390,
    Int.negSucc 91622793, Int.ofNat 75083183, Int.negSucc 67274216, Int.negSucc 83994326, Int.ofNat 119099511, Int.negSucc 133543912, Int.ofNat 48199172, Int.ofNat 96663695,
    Int.negSucc 191564234, Int.ofNat 168288771, Int.negSucc 16032128, Int.negSucc 142248998, Int.ofNat 281316098, Int.negSucc 117714804, Int.negSucc 181792947, Int.ofNat 126095284,
    Int.negSucc 238949556, Int.negSucc 139072650, Int.ofNat 445519713, Int.ofNat 323245311, Int.negSucc 181503017, Int.negSucc 191181151, Int.ofNat 1245624, Int.negSucc 17298744,
    Int.negSucc 45066306, Int.ofNat 44352202, Int.ofNat 87401629, Int.ofNat 22590842, Int.negSucc 46278608, Int.negSucc 48762675, Int.negSucc 10216581, Int.ofNat 19132136,
    Int.ofNat 21546151, Int.ofNat 9248956, Int.negSucc 2008165, Int.negSucc 6213212, Int.negSucc 5029221, Int.negSucc 2228208, Int.negSucc 229212, Int.ofNat 505012,
    Int.ofNat 494760, Int.ofNat 289540, Int.ofNat 113573, Int.ofNat 27754, Int.ofNat 1744, Int.negSucc 5385, Int.negSucc 2555, Int.negSucc 1634
],
  [
    Int.ofNat 96012852164541, Int.negSucc 182977578575905, Int.ofNat 157744137829335, Int.negSucc 121514380397911, Int.ofNat 81305297535141, Int.negSucc 44077868232335, Int.ofNat 15026797820156, Int.ofNat 3438144136254,
    Int.negSucc 11766332382329, Int.ofNat 12498336123293, Int.negSucc 9040201873494, Int.ofNat 4477842611809, Int.negSucc 822597870657, Int.negSucc 1161046739841, Int.ofNat 1657210048199, Int.negSucc 1292090911243,
    Int.ofNat 685770122966, Int.negSucc 213085102058, Int.negSucc 19752152887, Int.ofNat 71656085632, Int.negSucc 45329938230, Int.ofNat 12226095874, Int.ofNat 2566559009, Int.negSucc 3288371967,
    Int.ofNat 258843096, Int.ofNat 953573577, Int.negSucc 354281412, Int.negSucc 315995346, Int.ofNat 445898912, Int.negSucc 94762750, Int.negSucc 66365499, Int.ofNat 115355915,
    Int.negSucc 82934575, Int.ofNat 47484014, Int.negSucc 91591469, Int.negSucc 19455880, Int.ofNat 74762394, Int.negSucc 138647297, Int.ofNat 86005059, Int.ofNat 52954537,
    Int.negSucc 166524053, Int.ofNat 167871498, Int.negSucc 25985164, Int.negSucc 120700067, Int.ofNat 266806735, Int.negSucc 127536971, Int.negSucc 180061794, Int.ofNat 119314316,
    Int.negSucc 240197769, Int.negSucc 108863459, Int.ofNat 463334940, Int.ofNat 299156228, Int.negSucc 205554600, Int.negSucc 184171055, Int.ofNat 11867811, Int.negSucc 21951288,
    Int.negSucc 43147348, Int.ofNat 52939904, Int.ofNat 83987621, Int.ofNat 16250320, Int.negSucc 45962074, Int.negSucc 48421198, Int.negSucc 9077544, Int.ofNat 21844938,
    Int.ofNat 20886344, Int.ofNat 7644145, Int.negSucc 1797851, Int.negSucc 6417725, Int.negSucc 5175631, Int.negSucc 1793817, Int.negSucc 242656, Int.ofNat 491550,
    Int.ofNat 555663, Int.ofNat 232371, Int.ofNat 121785, Int.ofNat 24769, Int.negSucc 3978, Int.negSucc 1484, Int.negSucc 4686, Int.negSucc 579
],
  [
    Int.ofNat 33304031704063, Int.negSucc 65910888411148, Int.ofNat 63629478814461, Int.negSucc 59332058989711, Int.ofNat 52683998825942, Int.negSucc 43796935464362, Int.ofNat 33394283894270, Int.negSucc 22692500141574,
    Int.ofNat 13049652556215, Int.negSucc 5543144362666, Int.ofNat 667930938332, Int.ofNat 1729383763704, Int.negSucc 2281363993515, Int.ofNat 1803078774876, Int.negSucc 1008115028708, Int.ofNat 343604189876,
    Int.ofNat 28205567504, Int.negSucc 143465907418, Int.ofNat 117591762455, Int.negSucc 55017406103, Int.ofNat 10347599467, Int.ofNat 6021494448, Int.negSucc 5675362949, Int.ofNat 1317905233,
    Int.ofNat 847136864, Int.negSucc 741746208, Int.ofNat 110840005, Int.ofNat 133113262, Int.ofNat 100868802, Int.negSucc 187835857, Int.ofNat 166179797, Int.ofNat 27850846,
    Int.negSucc 159924397, Int.ofNat 147086956, Int.negSucc 134194654, Int.negSucc 7207181, Int.ofNat 60304340, Int.negSucc 122136172, Int.ofNat 93292749, Int.ofNat 7411588,
    Int.negSucc 116984620, Int.ofNat 149684552, Int.negSucc 38335921, Int.negSucc 83130669, Int.ofNat 244539903, Int.negSucc 145851105, Int.negSucc 171497932, Int.ofNat 113281766,
    Int.negSucc 249872191, Int.negSucc 63873063, Int.ofNat 486850272, Int.ofNat 255073266, Int.negSucc 226889119, Int.negSucc 169003849, Int.ofNat 14410270, Int.negSucc 21711330,
    Int.negSucc 37440786, Int.ofNat 53960562, Int.ofNat 84717799, Int.ofNat 12403760, Int.negSucc 52711517, Int.negSucc 45517476, Int.negSucc 3904763, Int.ofNat 20915977,
    Int.ofNat 20418367, Int.ofNat 7835552, Int.negSucc 3312908, Int.negSucc 6443577, Int.negSucc 4579367, Int.negSucc 1967388, Int.negSucc 32219, Int.ofNat 568396,
    Int.ofNat 457257, Int.ofNat 273899, Int.ofNat 93122, Int.ofNat 21312, Int.negSucc 97, Int.negSucc 5646, Int.negSucc 2327, Int.negSucc 1463
],
  [
    Int.negSucc 95943396363390, Int.ofNat 183561000794543, Int.negSucc 160215907166948, Int.ofNat 126321878204025, Int.negSucc 88030781927909, Int.ofNat 51632839242865, Int.negSucc 22081814368739, Int.ofNat 2019917834628,
    Int.ofNat 8446204642041, Int.negSucc 11228400702726, Int.ofNat 9267176068098, Int.negSucc 5468938469196, Int.ofNat 1938117384219, Int.ofNat 309749245999, Int.negSucc 1189192152617, Int.ofNat 1139414808689,
    Int.negSucc 708297672204, Int.ofNat 287416913854, Int.negSucc 38782880897, Int.negSucc 45710471286, Int.ofNat 41429442761, Int.negSucc 15789497788, Int.negSucc 111092995, Int.ofNat 3209277601,
    Int.negSucc 1095633982, Int.negSucc 588353819, Int.ofNat 700648308, Int.negSucc 182077821, Int.ofNat 47726138, Int.negSucc 92225805, Int.ofNat 185538918, Int.negSucc 52647319,
    Int.negSucc 136921713, Int.ofNat 199978721, Int.negSucc 212606152, Int.ofNat 57364379, Int.ofNat 32692376, Int.negSucc 126197774, Int.ofNat 120823918, Int.negSucc 44135368,
    Int.negSucc 68932985, Int.ofNat 131553215, Int.negSucc 47487888, Int.negSucc 42672052, Int.ofNat 212652358, Int.negSucc 159776805, Int.negSucc 161624905, Int.ofNat 99792692,
    Int.negSucc 251549189, Int.negSucc 11302288, Int.ofNat 503816044, Int.ofNat 207071118, Int.negSucc 250188696, Int.negSucc 153207143, Int.ofNat 21844214, Int.negSucc 23921795,
    Int.negSucc 33054951, Int.ofNat 59998880, Int.ofNat 82995235, Int.ofNat 4670219, Int.negSucc 56352446, Int.negSucc 42076037, Int.negSucc 330263, Int.ofNat 21520145,
    Int.ofNat 19972054, Int.ofNat 6790451, Int.negSucc 4252693, Int.negSucc 6368152, Int.negSucc 4305559, Int.negSucc 1855528, Int.ofNat 138088, Int.ofNat 583631,
    Int.ofNat 423481, Int.ofNat 276295, Int.ofNat 72873, Int.ofNat 19882, Int.negSucc 574, Int.negSucc 6805, Int.negSucc 1394, Int.negSucc 1763
]
]

private def st_HH_ccc4_p1 : List (List Int) := [
  [
    Int.negSucc 770835321549, Int.ofNat 3917337323760, Int.negSucc 10230950732178, Int.ofNat 18343813650857, Int.negSucc 25572138162056, Int.ofNat 29634975770743, Int.negSucc 29397215664635, Int.ofNat 25139370501589,
    Int.negSucc 18291026802671, Int.ofNat 10791175207228, Int.negSucc 4369441171499, Int.ofNat 38385358677, Int.ofNat 2048611103444, Int.negSucc 2397677501535, Int.ofNat 1796140065679, Int.negSucc 953714306803,
    Int.ofNat 299375334346, Int.ofNat 37250563261, Int.negSucc 122758114869, Int.ofNat 86797168227, Int.negSucc 31151327158, Int.negSucc 472571903, Int.ofNat 6981578538, Int.negSucc 2957371572,
    Int.negSucc 707176564, Int.ofNat 1154293767, Int.negSucc 52455511, Int.negSucc 595754668, Int.ofNat 574838327, Int.negSucc 194389037, Int.ofNat 32109611, Int.ofNat 27946314,
    Int.negSucc 98989933, Int.ofNat 169308591, Int.negSucc 267328216, Int.ofNat 165019546, Int.negSucc 34823517, Int.negSucc 133517331, Int.ofNat 175848585, Int.negSucc 115076265,
    Int.negSucc 19704321, Int.ofNat 120468889, Int.negSucc 59618083, Int.negSucc 308916, Int.ofNat 174317157, Int.negSucc 169441234, Int.negSucc 151554366, Int.ofNat 79335877,
    Int.negSucc 242156932, Int.ofNat 45803185, Int.ofNat 511500063, Int.ofNat 158053476, Int.negSucc 276749629, Int.negSucc 136311255, Int.ofNat 36528494, Int.negSucc 31801513,
    Int.negSucc 29075043, Int.ofNat 73548846, Int.ofNat 75133713, Int.negSucc 6717258, Int.negSucc 53814488, Int.negSucc 40104742, Int.ofNat 981882, Int.ofNat 25428694,
    Int.ofNat 18615673, Int.ofNat 3979731, Int.negSucc 3680904, Int.negSucc 6546730, Int.negSucc 4545386, Int.negSucc 1117308, Int.ofNat 68713, Int.ofNat 551359,
    Int.ofNat 518232, Int.ofNat 177429, Int.ofNat 94176, Int.ofNat 10964, Int.negSucc 5929, Int.negSucc 2190, Int.negSucc 3932, Int.negSucc 435
],
  [
    Int.ofNat 88706580719712, Int.negSucc 170456534784955, Int.ofNat 150818067912290, Int.negSucc 121907537535749, Int.ofNat 88529592664921, Int.negSucc 55792402181247, Int.ofNat 27992942406773, Int.negSucc 7778138390607,
    Int.negSucc 4191630045526, Int.ofNat 9015354516916, Int.negSucc 8887138483706, Int.ofNat 6264719792037, Int.negSucc 3165344252931, Int.ofNat 791361777474, Int.ofNat 475177849601, Int.negSucc 817692392200,
    Int.ofNat 647294741765, Int.negSucc 337271296035, Int.ofNat 99071098520, Int.ofNat 13075992544, Int.negSucc 34554908171, Int.ofNat 19634957199, Int.negSucc 3868117912, Int.negSucc 2223468008,
    Int.ofNat 1764495877, Int.negSucc 104716873, Int.negSucc 311982614, Int.negSucc 68520842, Int.ofNat 499287970, Int.negSucc 446826366, Int.ofNat 223167902, Int.ofNat 16626620,
    Int.negSucc 186991157, Int.ofNat 244726423, Int.negSucc 308024870, Int.ofNat 216304821, Int.negSucc 88489035, Int.negSucc 106049375, Int.ofNat 199972095, Int.negSucc 194512884,
    Int.ofNat 59227673, Int.ofNat 89391428, Int.negSucc 73450089, Int.ofNat 57952346, Int.ofNat 125485201, Int.negSucc 183119331, Int.negSucc 136164541, Int.ofNat 60100900,
    Int.negSucc 236284239, Int.ofNat 114414770, Int.ofNat 519487213, Int.ofNat 85730193, Int.negSucc 296159366, Int.negSucc 106048432, Int.ofNat 38965897, Int.negSucc 35333887,
    Int.negSucc 17915291, Int.ofNat 76482983, Int.ofNat 70077969, Int.negSucc 13242135, Int.negSucc 58935254, Int.negSucc 35700548, Int.ofNat 7418436, Int.ofNat 24761523,
    Int.ofNat 16998289, Int.ofNat 3602865, Int.negSucc 5039939, Int.negSucc 6570077, Int.negSucc 3831757, Int.negSucc 1138518, Int.ofNat 254711, Int.ofNat 614640,
    Int.ofNat 426390, Int.ofNat 198582, Int.ofNat 66623, Int.ofNat 9135, Int.negSucc 5205, Int.negSucc 3735, Int.negSucc 2847, Int.negSucc 686
],
  [
    Int.negSucc 30043065442407, Int.ofNat 54733038735544, Int.negSucc 40114142001041, Int.ofNat 20074310238855, Int.ofNat 389275081115, Int.negSucc 16689081323272, Int.ofNat 25956055818445, Int.negSucc 27652939726045,
    Int.ofNat 23346229070130, Int.negSucc 15822381425135, Int.ofNat 7966613323232, Int.negSucc 1853746494741, Int.negSucc 1658310724194, Int.ofNat 2800557516347, Int.negSucc 2422343508574, Int.ofNat 1460807974622,
    Int.negSucc 578971795615, Int.ofNat 55132567487, Int.ofNat 127743196714, Int.negSucc 116605108790, Int.ofNat 51165829004, Int.negSucc 5104315875, Int.negSucc 8813247554, Int.ofNat 5406661287,
    Int.ofNat 12495520, Int.negSucc 1671513094, Int.ofNat 904053981, Int.negSucc 28020577, Int.ofNat 60526023, Int.negSucc 350066663, Int.ofNat 417101413, Int.negSucc 154596528,
    Int.negSucc 202657838, Int.ofNat 364944963, Int.negSucc 405101369, Int.ofNat 275866803, Int.negSucc 118522655, Int.negSucc 92092392, Int.ofNat 215529202, Int.negSucc 264735839,
    Int.ofNat 142419127, Int.ofNat 46474342, Int.negSucc 80070825, Int.ofNat 122991226, Int.ofNat 61520733, Int.negSucc 192008738, Int.negSucc 112951171, Int.ofNat 30886868,
    Int.negSucc 221293463, Int.ofNat 194047311, Int.ofNat 508689447, Int.ofNat 4982290, Int.negSucc 304512759, Int.negSucc 75170165, Int.ofNat 40486094, Int.negSucc 36724981,
    Int.negSucc 8574528, Int.ofNat 80458585, Int.ofNat 64986613, Int.negSucc 23404764, Int.negSucc 62544838, Int.negSucc 28598311, Int.ofNat 12497303, Int.ofNat 23718817,
    Int.ofNat 15968839, Int.ofNat 2505799, Int.negSucc 6400061, Int.negSucc 6205784, Int.negSucc 3275108, Int.negSucc 1110985, Int.ofNat 480764, Int.ofNat 630455,
    Int.ofNat 344417, Int.ofNat 216846, Int.ofNat 38589, Int.ofNat 5861, Int.negSucc 1761, Int.negSucc 7343, Int.negSucc 446, Int.negSucc 1559
],
  [
    Int.negSucc 69107160656994, Int.ofNat 134243159383978, Int.negSucc 122749553269437, Int.ofNat 104988189538880, Int.negSucc 82990215638959, Int.ofNat 59363847774747, Int.negSucc 36900192195624, Int.ofNat 18039153483694,
    Int.negSucc 4355599765933, Int.negSucc 3738053381580, Int.ofNat 6949030299080, Int.negSucc 6738776522924, Int.ofNat 4788636516821, Int.negSucc 2508474101361, Int.ofNat 752967994445, Int.ofNat 201280683863,
    Int.negSucc 484704995754, Int.ofNat 393692207209, Int.negSucc 197876635120, Int.ofNat 48788070402, Int.ofNat 16017387392, Int.negSucc 22760577192, Int.ofNat 9490243342, Int.ofNat 779040289,
    Int.negSucc 2965328743, Int.ofNat 1090084680, Int.ofNat 740547400, Int.negSucc 1032468846, Int.ofNat 626444120, Int.negSucc 252405198, Int.ofNat 160467974, Int.negSucc 119984192,
    Int.negSucc 95266075, Int.ofNat 326335294, Int.negSucc 490130727, Int.ofNat 418154176, Int.negSucc 199317189, Int.negSucc 97659287, Int.ofNat 270910734, Int.negSucc 348281266,
    Int.ofNat 215255325, Int.ofNat 12792988, Int.negSucc 82558487, Int.ofNat 181822432, Int.negSucc 11892523, Int.negSucc 185468343, Int.negSucc 92847961, Int.negSucc 7513542,
    Int.negSucc 183904603, Int.ofNat 268296154, Int.ofNat 476293606, Int.negSucc 70005466, Int.negSucc 310422559, Int.negSucc 43244166, Int.ofNat 48303228, Int.negSucc 45222795,
    Int.ofNat 1618999, Int.ofNat 91841789, Int.ofNat 51073033, Int.negSucc 36331550, Int.negSucc 57727259, Int.negSucc 23582226, Int.ofNat 14630669, Int.ofNat 26225995,
    Int.ofNat 13710540, Int.negSucc 420986, Int.negSucc 5928165, Int.negSucc 6107896, Int.negSucc 3276497, Int.negSucc 431949, Int.ofNat 446246, Int.ofNat 577452,
    Int.ofNat 402899, Int.ofNat 133046, Int.ofNat 48712, Int.ofNat 1040, Int.negSucc 6880, Int.negSucc 3121, Int.negSucc 2398, Int.negSucc 503
],
  [
    Int.ofNat 50662222638033, Int.negSucc 94932799553772, Int.ofNat 77227206441839, Int.negSucc 52191774283155, Int.ofNat 25189206116694, Int.negSucc 1473634393220, Int.negSucc 15172233704709, Int.ofNat 23250794843505,
    Int.negSucc 23590364571343, Int.ofNat 18675608516557, Int.negSucc 11582995477374, Int.ofNat 4948825130888, Int.negSucc 326196574064, Int.negSucc 1926484673860, Int.ofNat 2318843852710, Int.negSucc 1713434914943,
    Int.ofNat 876884801222, Int.negSucc 251328176852, Int.negSucc 49727979346, Int.ofNat 110894378012, Int.negSucc 68286009507, Int.ofNat 17785241124, Int.ofNat 5762941619, Int.negSucc 7184997291,
    Int.ofNat 1860148547, Int.ofNat 1209330322, Int.negSucc 842302487, Int.negSucc 401944096, Int.ofNat 971742382, Int.negSucc 722268187, Int.ofNat 266169369, Int.negSucc 4217964,
    Int.negSucc 195044940, Int.ofNat 345343629, Int.negSucc 490949428, Int.ofNat 484858757, Int.negSucc 284661581, Int.negSucc 53476623, Int.ofNat 295204531, Int.negSucc 439592340,
    Int.ofNat 310303640, Int.negSucc 32988659, Int.negSucc 87427838, Int.ofNat 247265633, Int.negSucc 90741844, Int.negSucc 178076695, Int.negSucc 68318605, Int.negSucc 44157982,
    Int.negSucc 142494919, Int.ofNat 343768409, Int.ofNat 429217003, Int.negSucc 157496607, Int.negSucc 300367061, Int.negSucc 3374310, Int.ofNat 44631729, Int.negSucc 49351991,
    Int.ofNat 17170598, Int.ofNat 94703458, Int.ofNat 37338283, Int.negSucc 45500024, Int.negSucc 55926841, Int.negSucc 16951057, Int.ofNat 19280590, Int.ofNat 25833085,
    Int.ofNat 11040905, Int.negSucc 1975991, Int.negSucc 6288192, Int.negSucc 5908795, Int.negSucc 2780885, Int.negSucc 110476, Int.ofNat 492376, Int.ofNat 571872,
    Int.ofNat 376196, Int.ofNat 96512, Int.ofNat 43784, Int.negSucc 3044, Int.negSucc 8440, Int.negSucc 1374, Int.negSucc 3084, Int.ofNat 72
],
  [
    Int.ofNat 41051453803278, Int.negSucc 81369484255068, Int.ofNat 78858641705828, Int.negSucc 73841177375452, Int.ofNat 65671103546224, Int.negSucc 54322538830122, Int.ofNat 40677130725501, Int.negSucc 26401836836503,
    Int.ofNat 13461563666791, Int.negSucc 3488617211338, Int.negSucc 2709964993262, Int.ofNat 5305579200245, Int.negSucc 5234328625908, Int.ofNat 3752422913389, Int.negSucc 1980690825201, Int.ofNat 616869574541,
    Int.ofNat 112979488913, Int.negSucc 319753525000, Int.ofNat 246626880603, Int.negSucc 106755630692, Int.ofNat 11174620793, Int.ofNat 20997102386, Int.negSucc 16037247480, Int.ofNat 3487230453,
    Int.ofNat 2826353839, Int.negSucc 2585717771, Int.ofNat 641125752, Int.ofNat 234143866, Int.ofNat 142164645, Int.negSucc 650103438, Int.ofNat 604523253, Int.negSucc 226684070,
    Int.negSucc 242844852, Int.ofNat 493658971, Int.negSucc 565105875, Int.ofNat 513100894, Int.negSucc 307291783, Int.negSucc 17391805, Int.ofNat 282212661, Int.negSucc 500676970,
    Int.ofNat 408006762, Int.negSucc 99671163, Int.negSucc 79213421, Int.ofNat 314719427, Int.negSucc 183257792, Int.negSucc 160351305, Int.negSucc 37570901, Int.negSucc 85545613,
    Int.negSucc 90267082, Int.ofNat 415668775, Int.ofNat 358398320, Int.negSucc 248177912, Int.negSucc 270453951, Int.ofNat 38574888, Int.ofNat 31021932, Int.negSucc 47668132,
    Int.ofNat 35325508, Int.ofNat 89691359, Int.ofNat 24871374, Int.negSucc 52055181, Int.negSucc 56618165, Int.negSucc 7727785, Int.ofNat 25494672, Int.ofNat 22060801,
    Int.ofNat 8589331, Int.negSucc 2157211, Int.negSucc 7743903, Int.negSucc 5398407, Int.negSucc 1750420, Int.negSucc 308164, Int.ofNat 705668, Int.ofNat 615437,
    Int.ofNat 219713, Int.ofNat 147350, Int.ofNat 6587, Int.negSucc 4570, Int.negSucc 2242, Int.negSucc 6370, Int.ofNat 129, Int.negSucc 1107
],
  [
    Int.negSucc 56360226190717, Int.ofNat 106920550706986, Int.negSucc 90682873482458, Int.ofNat 67205150716299, Int.negSucc 40928241842361, Int.ofNat 16445118529837, Int.ofNat 2589624164388, Int.negSucc 14236937850524,
    Int.ofNat 18512903011773, Int.negSucc 17048154599340, Int.ofNat 12327683304463, Int.negSucc 6816468209456, Int.ofNat 2283266710913, Int.ofNat 480793710698, Int.negSucc 1545580020835, Int.ofNat 1475330501887,
    Int.negSucc 928002341147, Int.ofNat 381174097766, Int.negSucc 46523664468, Int.negSucc 72880234209, Int.ofNat 67489005500, Int.negSucc 27180007120, Int.negSucc 489084184, Int.ofNat 7607660740,
    Int.negSucc 3918062168, Int.negSucc 322572467, Int.ofNat 1728152522, Int.negSucc 1132024863, Int.ofNat 420908329, Int.negSucc 287663822, Int.ofNat 320171248, Int.negSucc 268327911,
    Int.negSucc 88579291, Int.ofNat 451402720, Int.negSucc 630200041, Int.ofNat 617789736, Int.negSucc 360795638, Int.negSucc 13094024, Int.ofNat 298284994, Int.negSucc 546058103,
    Int.ofNat 471591065, Int.negSucc 151262748, Int.negSucc 58985587, Int.ofNat 358546015, Int.negSucc 274911981, Int.negSucc 123163778, Int.negSucc 10412265, Int.negSucc 131686277,
    Int.negSucc 15061662, Int.ofNat 468335498, Int.ofNat 253371676, Int.negSucc 317289126, Int.negSucc 224869026, Int.ofNat 69080627, Int.ofNat 22213906, Int.negSucc 46257137,
    Int.ofNat 48355366, Int.ofNat 91019756, Int.ofNat 7039001, Int.negSucc 63580746, Int.negSucc 47223138, Int.ofNat 1477395, Int.ofNat 25585722, Int.ofNat 21569956,
    Int.ofNat 6492512, Int.negSucc 5030140, Int.negSucc 7247827, Int.negSucc 4610812, Int.negSucc 1729614, Int.ofNat 226094, Int.ofNat 719207, Int.ofNat 490519,
    Int.ofNat 261122, Int.ofNat 81266, Int.ofNat 9198, Int.negSucc 5228, Int.negSucc 5491, Int.negSucc 3669, Int.negSucc 672, Int.negSucc 635
],
  [
    Int.negSucc 14581356106082, Int.ofNat 30951374618218, Int.negSucc 35506937737030, Int.ofNat 40726156062321, Int.negSucc 44058740143090, Int.ofNat 43514118330985, Int.negSucc 38413985483617, Int.ofNat 29595266075370,
    Int.negSucc 19017397034369, Int.ofNat 8980358464815, Int.negSucc 1310590511852, Int.negSucc 3157547350990, Int.ofNat 4642107060098, Int.negSucc 4080362414911, Int.ofNat 2617354081495, Int.negSucc 1168241064170,
    Int.ofNat 205878354795, Int.ofNat 208146363193, Int.negSucc 250002464809, Int.ofNat 142340605511, Int.negSucc 36633496682, Int.negSucc 13241671494, Int.ofNat 18006321437, Int.negSucc 6531742176,
    Int.negSucc 1681986299, Int.ofNat 2836031922, Int.negSucc 556199077, Int.negSucc 1117006427, Int.ofNat 1217539815, Int.negSucc 673121611, Int.ofNat 170514014, Int.negSucc 53151308,
    Int.negSucc 110900285, Int.ofNat 365830575, Int.negSucc 572633882, Int.ofNat 662550850, Int.negSucc 431632711, Int.ofNat 26668030, Int.ofNat 300744656, Int.negSucc 586832102,
    Int.ofNat 527744226, Int.negSucc 195237392, Int.negSucc 40686389, Int.ofNat 386417117, Int.negSucc 355563973, Int.negSucc 75077362, Int.ofNat 10710872, Int.negSucc 168582671,
    Int.ofNat 71430036, Int.ofNat 489211594, Int.ofNat 132286667, Int.negSucc 367753539, Int.negSucc 169059517, Int.ofNat 98657734, Int.ofNat 7976575, Int.negSucc 44921743,
    Int.ofNat 67284107, Int.ofNat 86026144, Int.negSucc 16463702, Int.negSucc 67631780, Int.negSucc 35757179, Int.ofNat 7251931, Int.ofNat 27135145, Int.ofNat 20825901,
    Int.ofNat 2438897, Int.negSucc 6680068, Int.negSucc 6290986, Int.negSucc 4401979, Int.negSucc 1317656, Int.ofNat 710524, Int.ofNat 574410, Int.ofNat 459769,
    Int.ofNat 264870, Int.ofNat 15801, Int.ofNat 21522, Int.negSucc 9244, Int.negSucc 8524, Int.ofNat 389, Int.negSucc 2642, Int.ofNat 472
]
]

private def st_HH_ccc4_p2 : List (List Int) := [
  [
    Int.ofNat 50305704100705, Int.negSucc 96492467329643, Int.ofNat 84775854707025, Int.negSucc 67282971752484, Int.ofNat 46714179103919, Int.negSucc 26156083297694, Int.ofNat 8463672155149, Int.ofNat 4338701478209,
    Int.negSucc 11456759584402, Int.ofNat 13380302141742, Int.negSucc 11570323639038, Int.ofNat 7896936204900, Int.negSucc 4048404366333, Int.ofNat 1118922702640, Int.ofNat 508345687403, Int.negSucc 1012906125308,
    Int.ofNat 846725908974, Int.negSucc 459276754998, Int.ofNat 135875558736, Int.ofNat 27404196839, Int.negSucc 60735095090, Int.ofNat 35574373486, Int.negSucc 6306607775, Int.negSucc 6283110424,
    Int.ofNat 5667242634, Int.negSucc 1277795774, Int.negSucc 877251205, Int.ofNat 513400295, Int.ofNat 484673645, Int.negSucc 937013847, Int.ofNat 565051756, Int.negSucc 125200374,
    Int.negSucc 241357939, Int.ofNat 445200688, Int.negSucc 506844120, Int.ofNat 584513129, Int.negSucc 423206586, Int.ofNat 89320999, Int.ofNat 234976254, Int.negSucc 576998663,
    Int.ofNat 572884016, Int.negSucc 250603562, Int.negSucc 13150960, Int.ofNat 398301887, Int.negSucc 421670124, Int.negSucc 25755711, Int.ofNat 33998005, Int.negSucc 189760741,
    Int.ofNat 149687492, Int.ofNat 486110579, Int.negSucc 193772, Int.negSucc 407801571, Int.negSucc 88783258, Int.ofNat 121201654, Int.negSucc 22035585, Int.negSucc 28029979,
    Int.ofNat 85660972, Int.ofNat 64649045, Int.negSucc 31331461, Int.negSucc 65810712, Int.negSucc 31262203, Int.ofNat 17124952, Int.ofNat 30582471, Int.ofNat 14230745,
    Int.negSucc 53083, Int.negSucc 6107514, Int.negSucc 7323608, Int.negSucc 3505316, Int.negSucc 302559, Int.ofNat 393238, Int.ofNat 735221, Int.ofNat 457581,
    Int.ofNat 115982, Int.ofNat 65809, Int.negSucc 9484, Int.negSucc 8421, Int.negSucc 2877, Int.negSucc 3509, Int.negSucc 102, Int.negSucc 426
],
  [
    Int.negSucc 4898034959416, Int.ofNat 6639789674425, Int.ofNat 1858318522383, Int.negSucc 13113247645788, Int.ofNat 23788647875688, Int.negSucc 30888611614087, Int.ofNat 32685317090474, Int.negSucc 29159391360792,
    Int.ofNat 21818177948459, Int.negSucc 13009586390782, Int.ofNat 5035805627365, Int.ofNat 569427374499, Int.negSucc 3353053890967, Int.ofNat 3797248412676, Int.negSucc 2877153031693, Int.ofNat 1567443195376,
    Int.negSucc 513409472992, Int.negSucc 54965935954, Int.ofNat 212507214824, Int.negSucc 155626386474, Int.ofNat 54890162404, Int.ofNat 6493588715, Int.negSucc 19968552314, Int.ofNat 10279605875,
    Int.ofNat 369658172, Int.negSucc 3648759586, Int.ofNat 2130660414, Int.negSucc 188947404, Int.negSucc 330491147, Int.negSucc 214888352, Int.ofNat 484529394, Int.negSucc 365784624,
    Int.negSucc 76064752, Int.ofNat 446096028, Int.negSucc 520177161, Int.ofNat 546040100, Int.negSucc 362924530, Int.ofNat 82897354, Int.ofNat 177146367, Int.negSucc 503907288,
    Int.ofNat 551855877, Int.negSucc 283832420, Int.ofNat 29298204, Int.ofNat 370661707, Int.negSucc 467712954, Int.ofNat 40749025, Int.ofNat 52115911, Int.negSucc 206550186,
    Int.ofNat 238677049, Int.ofNat 439485517, Int.negSucc 152555086, Int.negSucc 397507809, Int.negSucc 2404684, Int.ofNat 118382692, Int.negSucc 40451555, Int.negSucc 9491661,
    Int.ofNat 93885248, Int.ofNat 48738461, Int.negSucc 49076012, Int.negSucc 66154902, Int.negSucc 17145832, Int.ofNat 24940746, Int.ofNat 27808541, Int.ofNat 10935876,
    Int.negSucc 2177147, Int.negSucc 7482187, Int.negSucc 6588940, Int.negSucc 2556225, Int.negSucc 48279, Int.ofNat 583681, Int.ofNat 720424, Int.ofNat 364632,
    Int.ofNat 88038, Int.ofNat 49105, Int.negSucc 15946, Int.negSucc 8105, Int.negSucc 1077, Int.negSucc 4412, Int.ofNat 990, Int.negSucc 835
],
  [
    Int.negSucc 38226627540027, Int.ofNat 74377608676354, Int.negSucc 68249620006932, Int.ofNat 58439566346728, Int.negSucc 45747882312929, Int.ofNat 31496088666925, Int.negSucc 17415253455011, Int.ofNat 5300225118881,
    Int.ofNat 3455385386323, Int.negSucc 8247949101578, Int.ofNat 9393424163778, Int.negSucc 7940744603233, Int.ofNat 5253119108434, Int.negSucc 2549050432373, Int.ofNat 584735280775, Int.ofNat 422229397006,
    Int.negSucc 658904924134, Int.ofNat 481977245219, Int.negSucc 210787038162, Int.ofNat 22237278079, Int.ofNat 47530022556, Int.negSucc 40718525159, Int.ofNat 12754426277, Int.ofNat 4972924205,
    Int.negSucc 7255410139, Int.ofNat 2582472260, Int.ofNat 1292934841, Int.negSucc 1970698650, Int.ofNat 832457643, Int.negSucc 19840457, Int.negSucc 171897244, Int.negSucc 78420844,
    Int.ofNat 94073168, Int.ofNat 177224851, Int.negSucc 374521827, Int.ofNat 520996123, Int.negSucc 364183325, Int.ofNat 86979911, Int.ofNat 145383957, Int.negSucc 417419368,
    Int.ofNat 477662665, Int.negSucc 272248275, Int.ofNat 63932208, Int.ofNat 295486199, Int.negSucc 461990952, Int.ofNat 108535006, Int.ofNat 51549229, Int.negSucc 192046130,
    Int.ofNat 314753852, Int.ofNat 337934017, Int.negSucc 288517176, Int.negSucc 345603998, Int.ofNat 76323013, Int.ofNat 102684208, Int.negSucc 54880338, Int.ofNat 10543529,
    Int.ofNat 99838349, Int.ofNat 28325369, Int.negSucc 67823170, Int.negSucc 59781823, Int.negSucc 289980, Int.ofNat 28493430, Int.ofNat 23694199, Int.ofNat 8854708,
    Int.negSucc 4939437, Int.negSucc 8836078, Int.negSucc 4862926, Int.negSucc 1886591, Int.negSucc 87152, Int.ofNat 1050895, Int.ofNat 540692, Int.ofNat 231626,
    Int.ofNat 157565, Int.negSucc 30939, Int.ofNat 3013, Int.negSucc 5888, Int.negSucc 7825, Int.ofNat 1794, Int.negSucc 1956, Int.ofNat 528
],
  [
    Int.ofNat 17941510884182, Int.negSucc 32242861074052, Int.ofNat 22255910194276, Int.negSucc 8445399028287, Int.negSucc 5823828091088, Int.ofNat 17324355589711, Int.negSucc 23863695621445, Int.ofNat 24806561337151,
    Int.negSucc 21067187738852, Int.ofNat 14607141056922, Int.negSucc 7664542771830, Int.ofNat 2020175622723, Int.ofNat 1434439729242, Int.negSucc 2726276263285, Int.ofNat 2500889856438, Int.negSucc 1593640295084,
    Int.ofNat 673203369152, Int.negSucc 78408305621, Int.negSucc 153713496326, Int.ofNat 152086549031, Int.negSucc 70022559868, Int.ofNat 4165373976, Int.ofNat 18987278148, Int.negSucc 13662041395,
    Int.ofNat 2379334611, Int.ofNat 3217359794, Int.negSucc 2658248537, Int.ofNat 179671725, Int.ofNat 1018897168, Int.negSucc 869577474, Int.ofNat 126976169, Int.ofNat 184038872,
    Int.negSucc 160728326, Int.ofNat 123922955, Int.negSucc 106553073, Int.ofNat 276282548, Int.negSucc 278531034, Int.ofNat 144830473, Int.ofNat 36195785, Int.negSucc 285444935,
    Int.ofNat 387217304, Int.negSucc 251121710, Int.ofNat 82395018, Int.ofNat 204175564, Int.negSucc 410964521, Int.ofNat 154368525, Int.ofNat 54636878, Int.negSucc 149287025,
    Int.ofNat 351651292, Int.ofNat 202400745, Int.negSucc 393547001, Int.negSucc 265356722, Int.ofNat 149056793, Int.ofNat 73904625, Int.negSucc 70245874, Int.ofNat 40099287,
    Int.ofNat 100413747, Int.negSucc 4424434, Int.negSucc 77385801, Int.negSucc 44270650, Int.ofNat 9637259, Int.ofNat 30882742, Int.ofNat 22405787, Int.ofNat 3161849,
    Int.negSucc 7578210, Int.negSucc 7370763, Int.negSucc 4487974, Int.negSucc 1437508, Int.ofNat 734385, Int.ofNat 808596, Int.ofNat 461617, Int.ofNat 273607,
    Int.ofNat 38044, Int.negSucc 2903, Int.negSucc 4293, Int.negSucc 9971, Int.negSucc 1940, Int.negSucc 763, Int.negSucc 636, Int.ofNat 176
],
  [
    Int.ofNat 22260050118274, Int.negSucc 44562550497092, Int.ofNat 44294904803930, Int.negSucc 42747620359075, Int.ofNat 38913300037843, Int.negSucc 32341082478412, Int.ofNat 23491163734611, Int.negSucc 13676435660921,
    Int.ofNat 4615232222554, Int.ofNat 2189003110216, Int.negSucc 5958594870030, Int.ofNat 6824464577174, Int.negSucc 5639657260933, Int.ofNat 3550921690480, Int.negSucc 1551960112595, Int.ofNat 205726807056,
    Int.ofNat 389003185854, Int.negSucc 443148626814, Int.ofNat 259797163409, Int.negSucc 69297586771, Int.negSucc 29889279127, Int.ofNat 43991583017, Int.negSucc 20261366719, Int.negSucc 1709470707,
    Int.ofNat 8522116156, Int.negSucc 4906192533, Int.negSucc 80569311, Int.ofNat 1835549636, Int.negSucc 1077968801, Int.negSucc 200318580, Int.ofNat 519521332, Int.negSucc 243228218,
    Int.negSucc 78632527, Int.ofNat 187703989, Int.negSucc 44505753, Int.ofNat 51199474, Int.negSucc 76672765, Int.ofNat 111664937, Int.negSucc 80056882, Int.negSucc 73166219,
    Int.ofNat 224220043, Int.negSucc 207710619, Int.ofNat 110130519, Int.ofNat 75818391, Int.negSucc 316366399, Int.ofNat 191205069, Int.ofNat 51541917, Int.negSucc 85480934,
    Int.ofNat 352089097, Int.ofNat 36476248, Int.negSucc 458032488, Int.negSucc 150427234, Int.ofNat 202145239, Int.ofNat 26858160, Int.negSucc 73016211, Int.ofNat 74292286,
    Int.ofNat 86092018, Int.negSucc 37920587, Int.negSucc 76103718, Int.negSucc 28788992, Int.ofNat 17686428, Int.ofNat 34224252, Int.ofNat 17916017, Int.negSucc 3333680,
    Int.negSucc 7588069, Int.negSucc 6322073, Int.negSucc 4554626, Int.negSucc 216409, Int.ofNat 1095009, Int.ofNat 433977, Int.ofNat 587111, Int.ofNat 181199,
    Int.negSucc 41021, Int.ofNat 43355, Int.negSucc 30648, Int.negSucc 3174, Int.ofNat 1142, Int.negSucc 3855, Int.ofNat 1625, Int.negSucc 821
],
  [
    Int.negSucc 20698822442682, Int.ofNat 38738038423111, Int.negSucc 31257802928845, Int.ofNat 20363693918731, Int.negSucc 8104955841334, Int.negSucc 3257212782634, Int.ofNat 11772255343669, Int.negSucc 16279162812063,
    Int.ofNat 16671815482997, Int.negSucc 13839746171791, Int.ofNat 9293014835664, Int.negSucc 4621093177392, Int.ofNat 1001183987274, Int.ofNat 1060099153374, Int.negSucc 1692282114469, Int.ofNat 1408032157000,
    Int.negSucc 787367855060, Int.ofNat 245176983436, Int.ofNat 49412857833, Int.negSucc 120638358211, Int.ofNat 76996607627, Int.negSucc 16286614273, Int.negSucc 14990158081, Int.ofNat 16296383157,
    Int.negSucc 5584404131, Int.negSucc 2389749720, Int.ofNat 3621577010, Int.negSucc 1342435925, Int.negSucc 759516725, Int.ofNat 1066239634, Int.negSucc 442594505, Int.negSucc 159528710,
    Int.ofNat 318804986, Int.negSucc 159305455, Int.ofNat 94354775, Int.negSucc 44072197, Int.ofNat 37185606, Int.ofNat 38601880, Int.negSucc 113959620, Int.ofNat 130172071,
    Int.negSucc 3014682, Int.negSucc 97091494, Int.ofNat 109866318, Int.negSucc 82199728, Int.negSucc 163516160, Int.ofNat 204050689, Int.ofNat 42126385, Int.negSucc 5372912,
    Int.ofNat 313626574, Int.negSucc 149195850, Int.negSucc 469649489, Int.ofNat 1333206, Int.ofNat 213502340, Int.negSucc 35286990, Int.negSucc 45619668, Int.ofNat 95861710,
    Int.ofNat 56032512, Int.negSucc 55657977, Int.negSucc 75346927, Int.negSucc 15922359, Int.ofNat 34423355, Int.ofNat 30616223, Int.ofNat 7656517, Int.negSucc 2953530,
    Int.negSucc 8230298, Int.negSucc 7719548, Int.negSucc 1817807, Int.ofNat 286600, Int.ofNat 488559, Int.ofNat 987859, Int.ofNat 299012, Int.ofNat 46692,
    Int.ofNat 74286, Int.negSucc 46418, Int.ofNat 1079, Int.negSucc 4634, Int.negSucc 3409, Int.ofNat 828, Int.negSucc 661, Int.ofNat 153
],
  [
    Int.negSucc 9388338604169, Int.ofNat 19882019243651, Int.negSucc 22686871972418, Int.ofNat 25856434520366, Int.negSucc 27754106195503, Int.ofNat 27081660639554, Int.negSucc 23387025260130, Int.ofNat 17234974954025,
    Int.negSucc 9978426057981, Int.ofNat 3235137588700, Int.ofNat 1697425110244, Int.negSucc 4243099824022, Int.ofNat 4617111439239, Int.negSucc 3583347913012, Int.ofNat 2055056880598, Int.negSucc 738619402936,
    Int.negSucc 38774055463, Int.ofNat 296874014039, Int.negSucc 241923962353, Int.ofNat 95316490943, Int.ofNat 9563523135, Int.negSucc 40556532451, Int.ofNat 25768722081, Int.negSucc 3000879517,
    Int.negSucc 7852941739, Int.ofNat 6590535155, Int.negSucc 1501804376, Int.negSucc 1467366562, Int.ofNat 1240449844, Int.ofNat 56374886, Int.negSucc 743669103, Int.ofNat 508307468,
    Int.ofNat 90883327, Int.negSucc 420918728, Int.ofNat 459813084, Int.negSucc 302530806, Int.ofNat 126966501, Int.ofNat 60167269, Int.negSucc 175676763, Int.ofNat 295235684,
    Int.negSucc 201316470, Int.ofNat 24284778, Int.ofNat 71699443, Int.negSucc 223557351, Int.ofNat 30856732, Int.ofNat 174130882, Int.ofNat 29576939, Int.ofNat 99744243,
    Int.ofNat 209504506, Int.negSucc 325805561, Int.negSucc 388774730, Int.ofNat 134472419, Int.ofNat 179744628, Int.negSucc 74943197, Int.negSucc 17519772, Int.ofNat 108841687,
    Int.ofNat 29313826, Int.negSucc 82912847, Int.negSucc 64470436, Int.ofNat 9995635, Int.ofNat 36614631, Int.ofNat 23194645, Int.ofNat 5604175, Int.negSucc 6829109,
    Int.negSucc 9647721, Int.negSucc 4941629, Int.negSucc 1232100, Int.ofNat 329662, Int.ofNat 1028691, Int.ofNat 669573, Int.ofNat 202218, Int.ofNat 70186,
    Int.ofNat 11729, Int.negSucc 27833, Int.negSucc 3868, Int.negSucc 712, Int.negSucc 5249, Int.ofNat 2828, Int.negSucc 1746, Int.ofNat 724
],
  [
    Int.ofNat 20075566204848, Int.negSucc 38268274314300, Int.ofNat 32898101454595, Int.negSucc 24846170843833, Int.ofNat 15343643421194, Int.negSucc 5855494417265, Int.negSucc 2197945835718, Int.ofNat 7751828065096,
    Int.negSucc 10344821739748, Int.ofNat 10205785974147, Int.negSucc 8131975908708, Int.ofNat 5196772180397, Int.negSucc 2398475679689, Int.ofNat 387188425504, Int.ofNat 638478223730, Int.negSucc 852486009610,
    Int.ofNat 612636536987, Int.negSucc 262812316314, Int.ofNat 12509981765, Int.ofNat 83691403095, Int.negSucc 71607592335, Int.ofNat 24223386626, Int.ofNat 9346051303, Int.negSucc 16705134177,
    Int.ofNat 8486948587, Int.ofNat 742882677, Int.negSucc 4265981091, Int.ofNat 2895386024, Int.negSucc 535318643, Int.negSucc 510871517, Int.ofNat 294534852, Int.ofNat 194822228,
    Int.negSucc 167135764, Int.negSucc 220725818, Int.ofNat 564375313, Int.negSucc 618786303, Int.ofNat 364269060, Int.ofNat 29069201, Int.negSucc 271659942, Int.ofNat 484023103,
    Int.negSucc 389574375, Int.ofNat 129515275, Int.ofNat 23562509, Int.negSucc 324540377, Int.ofNat 223147251, Int.ofNat 101404417, Int.ofNat 43603927, Int.ofNat 184735049,
    Int.ofNat 52562336, Int.negSucc 433535773, Int.negSucc 257768863, Int.ofNat 234897085, Int.ofNat 125453445, Int.negSucc 111140414, Int.ofNat 23078374, Int.ofNat 117323166,
    Int.negSucc 16840047, Int.negSucc 98003355, Int.negSucc 36402074, Int.ofNat 25060793, Int.ofNat 33706505, Int.ofNat 20452531, Int.ofNat 85255, Int.negSucc 11018388,
    Int.negSucc 7558196, Int.negSucc 3207421, Int.negSucc 1256324, Int.ofNat 1019590, Int.ofNat 1192698, Int.ofNat 252577, Int.ofNat 229635, Int.ofNat 83117,
    Int.negSucc 79636, Int.ofNat 20698, Int.negSucc 11761, Int.negSucc 8381, Int.ofNat 5960, Int.negSucc 4263, Int.ofNat 1868, Int.negSucc 723
]
]

private def st_HH_ccc4_p3 : List (List Int) := [
  [
    Int.negSucc 2545995116158, Int.ofNat 3002025642396, Int.ofNat 2581517276261, Int.negSucc 9843968791268, Int.ofNat 16482399749225, Int.negSucc 20498250361448, Int.ofNat 20844608526631, Int.negSucc 17693430894439,
    Int.ofNat 12247166349343, Int.negSucc 6203358572981, Int.ofNat 1115093815688, Int.ofNat 2093762142202, Int.negSucc 3291581920446, Int.ofNat 2977601974230, Int.negSucc 1926412568927, Int.ofNat 831546289103,
    Int.negSucc 90706050947, Int.negSucc 217525901624, Int.ofNat 222209666712, Int.negSucc 107776864221, Int.ofNat 6817569383, Int.ofNat 33407077729, Int.negSucc 26910015728, Int.ofNat 6288297059,
    Int.ofNat 6282072022, Int.negSucc 7043248324, Int.ofNat 2086031554, Int.ofNat 1830652018, Int.negSucc 2525242310, Int.ofNat 1339143012, Int.negSucc 58044420, Int.negSucc 350951914,
    Int.ofNat 324437388, Int.negSucc 319216630, Int.ofNat 433953296, Int.negSucc 602388965, Int.ofNat 493230298, Int.negSucc 104157543, Int.negSucc 233907002, Int.ofNat 601790582,
    Int.negSucc 573738974, Int.ofNat 247473101, Int.negSucc 27000163, Int.negSucc 395786067, Int.ofNat 389869846, Int.ofNat 26953349, Int.ofNat 47817984, Int.ofNat 235230053,
    Int.negSucc 105228937, Int.negSucc 485523714, Int.negSucc 81793921, Int.ofNat 304086162, Int.ofNat 27071236, Int.negSucc 119462439, Int.ofNat 80756032, Int.ofNat 92145989,
    Int.negSucc 61269679, Int.negSucc 89162057, Int.negSucc 14121406, Int.ofNat 35197356, Int.ofNat 34849276, Int.ofNat 11752115, Int.negSucc 6966713, Int.negSucc 9775319,
    Int.negSucc 6116398, Int.negSucc 3048573, Int.ofNat 76251, Int.ofNat 1435913, Int.ofNat 652764, Int.ofNat 308155, Int.ofNat 223512, Int.negSucc 69693,
    Int.negSucc 5734, Int.ofNat 5514, Int.negSucc 22681, Int.ofNat 8672, Int.negSucc 4340, Int.ofNat 810, Int.ofNat 22, Int.negSucc 160
],
  [
    Int.negSucc 12310066979481, Int.ofNat 24458736535418, Int.negSucc 23733766352676, Int.ofNat 21882907645934, Int.negSucc 18410780192981, Int.ofNat 13286912383668, Int.negSucc 7124191349159, Int.ofNat 1030896612316,
    Int.ofNat 3797500924895, Int.negSucc 6539914228185, Int.ofNat 7041440812594, Int.negSucc 5804866783383, Int.ofNat 3716730368216, Int.negSucc 1661286795585, Int.ofNat 215342134800, Int.ofNat 462580215242,
    Int.negSucc 542673226030, Int.ofNat 331979517451, Int.negSucc 93920937524, Int.negSucc 40336031429, Int.ofNat 63848605774, Int.negSucc 31396885862, Int.negSucc 3098345943, Int.ofNat 15744837158,
    Int.negSucc 10701285541, Int.ofNat 1284494935, Int.ofNat 3325600327, Int.negSucc 2502212718, Int.negSucc 107951027, Int.ofNat 1622621933, Int.negSucc 1259342906, Int.ofNat 282378700,
    Int.ofNat 459483091, Int.negSucc 704765324, Int.ofNat 585089269, Int.negSucc 541703309, Int.ofNat 410625754, Int.negSucc 114264026, Int.negSucc 148887221, Int.ofNat 562918150,
    Int.negSucc 645704725, Int.ofNat 350847271, Int.negSucc 114149321, Int.negSucc 388459451, Int.ofNat 519469633, Int.negSucc 82477957, Int.ofNat 60741082, Int.ofNat 253344573,
    Int.negSucc 272780959, Int.negSucc 435867790, Int.ofNat 117456383, Int.ofNat 291243696, Int.negSucc 75199188, Int.negSucc 88124495, Int.ofNat 124636885, Int.ofNat 48718369,
    Int.negSucc 96082577, Int.negSucc 69830665, Int.ofNat 10037731, Int.ofNat 41873129, Int.ofNat 30452746, Int.ofNat 1679920, Int.negSucc 11063709, Int.negSucc 7094500,
    Int.negSucc 5653506, Int.negSucc 2619533, Int.ofNat 1952449, Int.ofNat 937943, Int.ofNat 206591, Int.ofNat 708445, Int.negSucc 136131, Int.negSucc 43917,
    Int.ofNat 77610, Int.negSucc 79944, Int.ofNat 28449, Int.negSucc 8473, Int.negSucc 1560, Int.ofNat 2468, Int.negSucc 1591, Int.ofNat 711
],
  [
    Int.ofNat 6507868705411, Int.negSucc 11483188155669, Int.ofNat 7224212951431, Int.negSucc 1188954619536, Int.negSucc 5258481966270, Int.ofNat 10661353751362, Int.negSucc 13854602328576, Int.ofNat 14299515631582,
    Int.negSucc 12231376612969, Int.ofNat 8544551817963, Int.negSucc 4444714525916, Int.ofNat 1016521939315, Int.ofNat 1113266774694, Int.negSucc 1882903326468, Int.ofNat 1667443109793, Int.negSucc 1011422588590,
    Int.ofNat 373479537591, Int.ofNat 12681553803, Int.negSucc 132563715487, Int.ofNat 94254100142, Int.negSucc 18766820298, Int.negSucc 25136883418, Int.ofNat 27414408366, Int.negSucc 10117572817,
    Int.negSucc 4620179229, Int.ofNat 8164787169, Int.negSucc 4348402320, Int.negSucc 46647640, Int.ofNat 1616740787, Int.negSucc 670463165, Int.negSucc 451584419, Int.ofNat 752696643,
    Int.negSucc 222956330, Int.negSucc 470128286, Int.ofNat 685985875, Int.negSucc 651242873, Int.ofNat 389112352, Int.negSucc 44321833, Int.negSucc 141451309, Int.ofNat 445902638,
    Int.negSucc 558031937, Int.ofNat 344608095, Int.negSucc 181103392, Int.negSucc 272506551, Int.ofNat 529377442, Int.negSucc 179770045, Int.ofNat 85425048, Int.ofNat 205943897,
    Int.negSucc 394395662, Int.negSucc 284959245, Int.ofNat 288167942, Int.ofNat 195875831, Int.negSucc 153229298, Int.negSucc 15620192, Int.ofNat 134908990, Int.negSucc 7046177,
    Int.negSucc 108126361, Int.negSucc 49389738, Int.ofNat 35676206, Int.ofNat 48436666, Int.ofNat 12704429, Int.negSucc 5044218, Int.negSucc 6829897, Int.negSucc 10219735,
    Int.negSucc 4732735, Int.ofNat 1659103, Int.ofNat 281228, Int.ofNat 722554, Int.ofNat 1165140, Int.negSucc 277666, Int.ofNat 91612, Int.ofNat 68544,
    Int.negSucc 119343, Int.ofNat 55315, Int.negSucc 26501, Int.ofNat 5501, Int.negSucc 435, Int.negSucc 534, Int.ofNat 286, Int.negSucc 84
],
  [
    Int.ofNat 5668513157530, Int.negSucc 12019553862857, Int.ofNat 13704285162898, Int.negSucc 15457312709919, Int.ofNat 16175537722547, Int.negSucc 15062351848706, Int.ofNat 11976354670477, Int.negSucc 7499496434725,
    Int.ofNat 2702235191657, Int.ofNat 1286175834153, Int.negSucc 3700467905144, Int.ofNat 4374079307757, Int.negSucc 3698819221933, Int.ofNat 2368421737721, Int.negSucc 1051855413476, Int.ofNat 158389920258,
    Int.ofNat 225567667894, Int.negSucc 243756832796, Int.ofNat 112958496074, Int.ofNat 4180284362, Int.negSucc 46908195486, Int.ofNat 31931312146, Int.negSucc 2220634125, Int.negSucc 13801949728,
    Int.ofNat 11900994634, Int.negSucc 2667751029, Int.negSucc 3729884493, Int.ofNat 4332216794, Int.negSucc 1659116034, Int.negSucc 481805725, Int.ofNat 974366091, Int.negSucc 330868530,
    Int.negSucc 203346032, Int.ofNat 92082843, Int.ofNat 210476969, Int.negSucc 486306175, Int.ofNat 429638637, Int.negSucc 127294948, Int.negSucc 84662324, Int.ofNat 316543971,
    Int.negSucc 427345256, Int.ofNat 274165880, Int.negSucc 179671571, Int.negSucc 118429013, Int.ofNat 424788481, Int.negSucc 228745150, Int.ofNat 102317316, Int.ofNat 91261116,
    Int.negSucc 422303598, Int.negSucc 54804918, Int.ofNat 359114494, Int.ofNat 59474935, Int.negSucc 171686994, Int.ofNat 52026319, Int.ofNat 124465009, Int.negSucc 62163113,
    Int.negSucc 117010892, Int.negSucc 5637062, Int.ofNat 57128644, Int.ofNat 30170112, Int.ofNat 5288206, Int.negSucc 4355242, Int.negSucc 13191535, Int.negSucc 7571784,
    Int.ofNat 3767, Int.negSucc 389607, Int.ofNat 997458, Int.ofNat 1522130, Int.negSucc 59273, Int.ofNat 119401, Int.ofNat 65559, Int.negSucc 90020,
    Int.ofNat 17224, Int.negSucc 14404, Int.ofNat 5592, Int.negSucc 7299, Int.ofNat 5758, Int.negSucc 3675, Int.ofNat 1855, Int.negSucc 779
],
  [
    Int.negSucc 7066709209263, Int.ofNat 13299038440921, Int.negSucc 10892117927647, Int.ofNat 7217157546274, Int.negSucc 2804774623993, Int.negSucc 1622741001945, Int.ofNat 5282091381757, Int.negSucc 7534394578813,
    Int.ofNat 8089431627987, Int.negSucc 7104983401903, Int.ofNat 5124022257595, Int.negSucc 2865452120397, Int.ofNat 964764715944, Int.ofNat 222031053143, Int.negSucc 671334953481, Int.ofNat 604066282400,
    Int.negSucc 322985408097, Int.ofNat 66482483076, Int.ofNat 59961964005, Int.negSucc 68295726705, Int.ofNat 24069547329, Int.ofNat 13967550598, Int.negSucc 23457259118, Int.ofNat 12229553207,
    Int.ofNat 1676671630, Int.negSucc 7409387452, Int.ofNat 5050208489, Int.negSucc 205268793, Int.negSucc 2312463993, Int.ofNat 1959784420, Int.negSucc 341439523, Int.negSucc 650421247,
    Int.ofNat 590418481, Int.negSucc 150931175, Int.negSucc 173643065, Int.ofNat 86528533, Int.ofNat 124899586, Int.negSucc 185597590, Int.ofNat 127062222, Int.ofNat 25180746,
    Int.negSucc 212813719, Int.ofNat 190778301, Int.negSucc 159281420, Int.ofNat 57349530, Int.ofNat 229916931, Int.negSucc 209079962, Int.ofNat 76435751, Int.negSucc 51221128,
    Int.negSucc 322776840, Int.ofNat 160001692, Int.ofNat 338859356, Int.negSucc 74375741, Int.negSucc 158561563, Int.ofNat 130849176, Int.ofNat 83946057, Int.negSucc 130621884,
    Int.negSucc 81660574, Int.ofNat 40756894, Int.ofNat 46838021, Int.ofNat 21563131, Int.ofNat 3459412, Int.negSucc 15168393, Int.negSucc 11136796, Int.negSucc 1275599,
    Int.negSucc 2102097, Int.ofNat 429842, Int.ofNat 2405304, Int.ofNat 168507, Int.ofNat 46036, Int.ofNat 259405, Int.negSucc 127366, Int.negSucc 34742,
    Int.ofNat 30151, Int.negSucc 19254, Int.negSucc 4537, Int.ofNat 10268, Int.negSucc 8415, Int.ofNat 4656, Int.negSucc 2028, Int.ofNat 729
],
  [
    Int.negSucc 1912430802249, Int.ofNat 4534366384626, Int.negSucc 6413369664264, Int.ofNat 8792962328451, Int.negSucc 10800343077978, Int.ofNat 11651459654257, Int.negSucc 10923022420432, Int.ofNat 8703827888772,
    Int.negSucc 5555872292661, Int.ofNat 2296064619946, Int.ofNat 312581595968, Int.negSucc 1823661129899, Int.ofNat 2214818688482, Int.negSucc 1809117597148, Int.ofNat 1073083731291, Int.negSucc 404164389557,
    Int.ofNat 4861875663, Int.ofNat 120795187678, Int.negSucc 84419120425, Int.ofNat 9877764486, Int.ofNat 30909845006, Int.negSucc 28257249141, Int.ofNat 6240403612, Int.ofNat 10009919965,
    Int.negSucc 11742704448, Int.ofNat 4584518434, Int.ofNat 2348977918, Int.negSucc 4237120409, Int.ofNat 2297639727, Int.ofNat 253070212, Int.negSucc 1239726017, Int.ofNat 742274795,
    Int.ofNat 19072240, Int.negSucc 311023011, Int.ofNat 74575233, Int.ofNat 230606494, Int.negSucc 250266764, Int.ofNat 45689506, Int.ofNat 155982538, Int.negSucc 301758865,
    Int.ofNat 144341534, Int.ofNat 19255597, Int.negSucc 111011574, Int.ofNat 245432998, Int.negSucc 17373092, Int.negSucc 163267768, Int.ofNat 37769342, Int.negSucc 164632308,
    Int.negSucc 167008948, Int.ofNat 350168921, Int.ofNat 228910048, Int.negSucc 216933379, Int.negSucc 57899715, Int.ofNat 182566127, Int.negSucc 17129065, Int.negSucc 144172796,
    Int.negSucc 27172947, Int.ofNat 53087432, Int.ofNat 47677366, Int.ofNat 12485723, Int.negSucc 13969193, Int.negSucc 11492271, Int.negSucc 5152025, Int.negSucc 4355329,
    Int.ofNat 301701, Int.ofNat 2209568, Int.ofNat 657095, Int.ofNat 398500, Int.ofNat 153665, Int.negSucc 12226, Int.negSucc 67352, Int.negSucc 2064,
    Int.ofNat 13560, Int.negSucc 29130, Int.ofNat 19605, Int.negSucc 9416, Int.ofNat 2779, Int.negSucc 177, Int.negSucc 372, Int.ofNat 283
],
  [
    Int.ofNat 7914075325419, Int.negSucc 15116842769324, Int.ofNat 13085473296599, Int.negSucc 10026346319001, Int.ofNat 6378813175977, Int.negSucc 2662710201197, Int.negSucc 605426191240, Int.ofNat 3006028818531,
    Int.negSucc 4303082063752, Int.ofNat 4498055730868, Int.negSucc 3824342195611, Int.ofNat 2671285092415, Int.negSucc 1458588906093, Int.ofNat 507004045486, Int.ofNat 39955027639, Int.negSucc 216696522760,
    Int.ofNat 166442717898, Int.negSucc 48635319948, Int.negSucc 32491742837, Int.ofNat 48061039599, Int.negSucc 22424245015, Int.negSucc 7013587745, Int.ofNat 18475382647, Int.negSucc 12255053021,
    Int.ofNat 642932922, Int.ofNat 6042544416, Int.negSucc 5275948661, Int.ofNat 1026680109, Int.ofNat 2155109378, Int.negSucc 2504685274, Int.ofNat 998249607, Int.ofNat 403869119,
    Int.negSucc 879908692, Int.ofNat 630560551, Int.negSucc 240393018, Int.ofNat 164116928, Int.negSucc 179506476, Int.ofNat 72986468, Int.ofNat 71255633, Int.negSucc 411859317,
    Int.ofNat 423831134, Int.negSucc 203262593, Int.ofNat 25113494, Int.ofNat 370848222, Int.negSucc 316233249, Int.negSucc 32717161, Int.negSucc 7032053, Int.negSucc 277726607,
    Int.ofNat 85158832, Int.ofNat 428656935, Int.ofNat 6482116, Int.negSucc 238779982, Int.ofNat 70617676, Int.ofNat 151110600, Int.negSucc 96724637, Int.negSucc 130139272,
    Int.ofNat 21549918, Int.ofNat 73170003, Int.ofNat 29593851, Int.negSucc 6568820, Int.negSucc 12425157, Int.negSucc 9581626, Int.negSucc 5339252, Int.negSucc 1339385,
    Int.ofNat 946451, Int.ofNat 2129081, Int.ofNat 449270, Int.negSucc 62009, Int.ofNat 498869, Int.negSucc 327715, Int.negSucc 6594, Int.ofNat 113853,
    Int.negSucc 125814, Int.ofNat 65667, Int.negSucc 19321, Int.negSucc 2245, Int.ofNat 6589, Int.negSucc 4751, Int.ofNat 2371, Int.negSucc 942
],
  [
    Int.negSucc 5594394138669, Int.ofNat 9503558340651, Int.negSucc 4986834554393, Int.negSucc 945435745526, Int.ofNat 6518758889807, Int.negSucc 10223536111605, Int.ofNat 11295065998973, Int.negSucc 9877314045474,
    Int.ofNat 6838378031033, Int.negSucc 3353765957006, Int.ofNat 450784843055, Int.ofNat 1300362556165, Int.negSucc 1859356192271, Int.ofNat 1572529854495, Int.negSucc 926504137812, Int.ofNat 322648234903,
    Int.ofNat 37527158214, Int.negSucc 146438741428, Int.ofNat 104947890051, Int.negSucc 26910216312, Int.negSucc 20346358787, Int.ofNat 25230461581, Int.negSucc 8123043275, Int.negSucc 7262242094,
    Int.ofNat 10909040870, Int.negSucc 5613757208, Int.negSucc 703360724, Int.ofNat 3198541912, Int.negSucc 1970229049, Int.negSucc 411036335, Int.ofNat 1508775331, Int.negSucc 1104692902,
    Int.ofNat 21285867, Int.ofNat 808475591, Int.negSucc 884316275, Int.ofNat 646611005, Int.negSucc 290645994, Int.negSucc 66573561, Int.ofNat 173841743, Int.negSucc 456668035,
    Int.ofNat 512936637, Int.negSucc 300177069, Int.ofNat 177302612, Int.ofNat 311156147, Int.negSucc 480591426, Int.ofNat 132924326, Int.negSucc 121016838, Int.negSucc 257006655,
    Int.ofNat 316107088, Int.ofNat 322902043, Int.negSucc 176029656, Int.negSucc 168401017, Int.ofNat 167357270, Int.ofNat 78936284, Int.negSucc 168133765, Int.negSucc 77429201,
    Int.ofNat 76701945, Int.ofNat 61090403, Int.ofNat 6703441, Int.negSucc 13450422, Int.negSucc 12015799, Int.negSucc 6516917, Int.negSucc 4686605, Int.ofNat 26249,
    Int.ofNat 3227151, Int.ofNat 177948, Int.ofNat 223492, Int.ofNat 970390, Int.negSucc 679330, Int.ofNat 87475, Int.ofNat 174275, Int.negSucc 225946,
    Int.ofNat 120704, Int.negSucc 34149, Int.negSucc 6249, Int.ofNat 13360, Int.negSucc 9004, Int.ofNat 4181, Int.negSucc 1505, Int.ofNat 432
]
]

private def st_HH_ccc4_p4 : List (List Int) := [
  [
    Int.ofNat 411203222457, Int.ofNat 368893910638, Int.negSucc 3388104838209, Int.ofNat 6834838739886, Int.negSucc 9121638999231, Int.ofNat 9193787701361, Int.negSucc 6963444848014, Int.ofNat 3269077269836,
    Int.ofNat 574570936377, Int.negSucc 3381845437666, Int.ofNat 4551763529253, Int.negSucc 4191229827095, Int.ofNat 2907509948772, Int.negSucc 1438241774655, Int.ofNat 322947177308, Int.ofNat 240905032613,
    Int.negSucc 348174844893, Int.ofNat 224838948928, Int.negSucc 72504269607, Int.negSucc 10190211374, Int.ofNat 20725733604, Int.negSucc 339444683, Int.negSucc 14367119658, Int.ofNat 12620784887,
    Int.negSucc 2129207274, Int.negSucc 5658784508, Int.ofNat 6407739328, Int.negSucc 2773883275, Int.negSucc 765138167, Int.ofNat 1664944221, Int.negSucc 763395576, Int.negSucc 356510064,
    Int.ofNat 609497730, Int.negSucc 6554923, Int.negSucc 547640475, Int.ofNat 791255811, Int.negSucc 588113116, Int.ofNat 76720332, Int.ofNat 190067534, Int.negSucc 487072926,
    Int.ofNat 557394994, Int.negSucc 300872637, Int.ofNat 203572519, Int.ofNat 208991445, Int.negSucc 492609524, Int.ofNat 212118951, Int.negSucc 168236877, Int.negSucc 155114947,
    Int.ofNat 424692335, Int.ofNat 123314367, Int.negSucc 295602661, Int.negSucc 16479268, Int.ofNat 207457427, Int.negSucc 49198973, Int.negSucc 176149804, Int.ofNat 2162423,
    Int.ofNat 97647988, Int.ofNat 40523782, Int.negSucc 16724020, Int.negSucc 15737939, Int.negSucc 3505346, Int.negSucc 10192455, Int.negSucc 2738070, Int.ofNat 5910784,
    Int.negSucc 973060, Int.ofNat 124892, Int.ofNat 2347099, Int.negSucc 1330780, Int.ofNat 7250, Int.ofNat 520353, Int.negSucc 482920, Int.ofNat 183805,
    Int.ofNat 2463, Int.negSucc 57677, Int.ofNat 44603, Int.negSucc 20826, Int.ofNat 6357, Int.negSucc 845, Int.negSucc 384, Int.ofNat 348
],
  [
    Int.ofNat 1422222958716, Int.negSucc 2801039269607, Int.ofNat 2520351869048, Int.negSucc 1676438465673, Int.ofNat 54550526803, Int.ofNat 2197623585040, Int.negSucc 4536197953406, Int.ofNat 6238944009056,
    Int.negSucc 6752718097958, Int.ofNat 5962075923141, Int.negSucc 4231638292016, Int.ofNat 2208815334078, Int.negSucc 517300158487, Int.negSucc 490514988382, Int.ofNat 805495478488, Int.negSucc 662878565271,
    Int.ofNat 361559538559, Int.negSucc 115545610719, Int.negSucc 295370897, Int.ofNat 16161017274, Int.ofNat 3773785550, Int.negSucc 14986770196, Int.ofNat 8720149389, Int.ofNat 3355869680,
    Int.negSucc 8894047484, Int.ofNat 5838103245, Int.ofNat 366677022, Int.negSucc 4067282273, Int.ofNat 3547389383, Int.negSucc 1102972839, Int.negSucc 815995118, Int.ofNat 1134006800,
    Int.negSucc 458717549, Int.negSucc 24012710, Int.ofNat 73204101, Int.ofNat 232772917, Int.negSucc 465899055, Int.ofNat 276952433, Int.negSucc 43765207, Int.negSucc 268935374,
    Int.ofNat 482986758, Int.negSucc 316907301, Int.ofNat 239997145, Int.ofNat 26939824, Int.negSucc 379549643, Int.ofNat 263551978, Int.negSucc 201179044, Int.ofNat 25962243,
    Int.ofNat 378781777, Int.negSucc 146626932, Int.negSucc 244065789, Int.ofNat 128783909, Int.ofNat 147357734, Int.negSucc 141190097, Int.negSucc 150435004, Int.ofNat 89463620,
    Int.ofNat 103664424, Int.negSucc 18039461, Int.negSucc 16206433, Int.ofNat 477311, Int.negSucc 20596328, Int.negSucc 2567018, Int.ofNat 9146104, Int.negSucc 5364499,
    Int.ofNat 1397751, Int.ofNat 4685039, Int.negSucc 3216267, Int.ofNat 469913, Int.ofNat 1037184, Int.negSucc 1107504, Int.ofNat 468758, Int.negSucc 9349,
    Int.negSucc 144880, Int.ofNat 120614, Int.negSucc 60432, Int.ofNat 20819, Int.negSucc 4393, Int.negSucc 51, Int.ofNat 535, Int.negSucc 287
],
  [
    Int.ofNat 831586722570, Int.negSucc 2124307032886, Int.ofNat 3386866241893, Int.negSucc 5102272912188, Int.ofNat 6749280606177, Int.negSucc 7760438440711, Int.ofNat 7707204087574, Int.negSucc 6478708658386,
    Int.ofNat 4353589367629, Int.negSucc 1908246958643, Int.negSucc 212784884283, Int.ofNat 1550691314697, Int.negSucc 1985451747864, Int.ofNat 1718914516434, Int.negSucc 1120406512777, Int.ofNat 533999058016,
    Int.negSucc 150695247625, Int.negSucc 8961815697, Int.ofNat 27836220300, Int.negSucc 2787651508, Int.negSucc 10344861963, Int.ofNat 3869554201, Int.ofNat 7022458243, Int.negSucc 9527542176,
    Int.ofNat 3642513771, Int.ofNat 3190040770, Int.negSucc 5321855470, Int.ofNat 2675831315, Int.ofNat 908670815, Int.negSucc 2488558250, Int.ofNat 1698541673, Int.negSucc 75841484,
    Int.negSucc 779114999, Int.ofNat 693922578, Int.negSucc 163478665, Int.negSucc 188289194, Int.ofNat 81583713, Int.ofNat 75422515, Int.negSucc 174747893, Int.ofNat 150533243,
    Int.ofNat 115356097, Int.negSucc 167765758, Int.ofNat 199205211, Int.negSucc 195794333, Int.negSucc 108428244, Int.ofNat 192990530, Int.negSucc 128921491, Int.ofNat 171679154,
    Int.ofNat 170983380, Int.negSucc 301021102, Int.negSucc 127513821, Int.ofNat 245017954, Int.ofNat 38167522, Int.negSucc 247769445, Int.negSucc 20901699, Int.ofNat 153671195,
    Int.ofNat 21417690, Int.negSucc 17141560, Int.negSucc 5797237, Int.negSucc 27603956, Int.ofNat 2146354, Int.ofNat 7147737, Int.negSucc 10062467, Int.ofNat 5284388,
    Int.ofNat 5087777, Int.negSucc 4788036, Int.ofNat 1779283, Int.ofNat 788180, Int.negSucc 1478290, Int.ofNat 853229, Int.negSucc 211605, Int.negSucc 100792,
    Int.ofNat 144545, Int.negSucc 96893, Int.ofNat 49605, Int.negSucc 22556, Int.ofNat 9886, Int.negSucc 4263, Int.ofNat 1759, Int.negSucc 668
],
  [
    Int.negSucc 1883281395336, Int.ofNat 3851359342584, Int.negSucc 4005981247606, Int.ofNat 3981941484313, Int.negSucc 3513397333291, Int.ofNat 2466832125919, Int.negSucc 937839579884, Int.negSucc 758522701250,
    Int.ofNat 2204596826637, Int.negSucc 3051810961543, Int.ofNat 3161992431252, Int.negSucc 2648971146852, Int.ofNat 1804913073301, Int.negSucc 957145727654, Int.ofNat 335144743116, Int.negSucc 9261704823,
    Int.negSucc 82620606440, Int.ofNat 58230739374, Int.negSucc 15143590005, Int.negSucc 3228907049, Int.negSucc 445366804, Int.ofNat 7452003258, Int.negSucc 6509450885, Int.negSucc 453821458,
    Int.ofNat 5722250542, Int.negSucc 5294193150, Int.ofNat 946275176, Int.ofNat 2732856580, Int.negSucc 3207276764, Int.ofNat 1278096905, Int.ofNat 837576984, Int.negSucc 1449442327,
    Int.ofNat 820191098, Int.ofNat 31333409, Int.negSucc 421819748, Int.ofNat 155004967, Int.ofNat 106348689, Int.negSucc 136631885, Int.ofNat 21957250, Int.ofNat 297476673,
    Int.negSucc 241899906, Int.ofNat 70709077, Int.ofNat 54387011, Int.negSucc 337513737, Int.ofNat 195418993, Int.ofNat 98045736, Int.negSucc 79596972, Int.ofNat 269703898,
    Int.negSucc 70575153, Int.negSucc 395278945, Int.ofNat 137925203, Int.ofNat 242829972, Int.negSucc 191926494, Int.negSucc 167222013, Int.ofNat 107418799, Int.ofNat 102267535,
    Int.ofNat 6977727, Int.negSucc 30852929, Int.negSucc 30509225, Int.ofNat 9184477, Int.ofNat 2055573, Int.negSucc 13967253, Int.ofNat 9167839, Int.ofNat 4629587,
    Int.negSucc 5526194, Int.ofNat 3036297, Int.ofNat 224253, Int.negSucc 1467292, Int.ofNat 993240, Int.negSucc 366540, Int.ofNat 17623, Int.ofNat 70105,
    Int.negSucc 69727, Int.ofNat 56469, Int.negSucc 42769, Int.ofNat 28596, Int.negSucc 16254, Int.ofNat 7815, Int.negSucc 3203, Int.ofNat 1130
],
  [
    Int.negSucc 209563425863, Int.ofNat 631011143939, Int.negSucc 1242565129563, Int.ofNat 2166731908844, Int.negSucc 3227720998318, Int.ofNat 4166056661333, Int.negSucc 4700445794383, Int.ofNat 4632542072032,
    Int.negSucc 3940004295757, Int.ofNat 2801627339779, Int.negSucc 1530128999172, Int.ofNat 445532478080, Int.ofNat 247962589362, Int.negSucc 518085411642, Int.ofNat 477410121933, Int.negSucc 297700148228,
    Int.ofNat 122980350042, Int.negSucc 21524562320, Int.negSucc 8669694189, Int.ofNat 3664105589, Int.ofNat 3991441573, Int.negSucc 2504705178, Int.negSucc 3674144852, Int.ofNat 6398281034,
    Int.negSucc 3596206014, Int.negSucc 1285933700, Int.ofNat 3706519055, Int.negSucc 2422563636, Int.negSucc 388297139, Int.ofNat 2218142602, Int.negSucc 1846496108, Int.ofNat 326839745,
    Int.ofNat 897881237, Int.negSucc 1219336249, Int.ofNat 653397178, Int.negSucc 143088534, Int.negSucc 102099655, Int.ofNat 187906572, Int.negSucc 59245982, Int.ofNat 278048015,
    Int.negSucc 368841080, Int.ofNat 236828178, Int.negSucc 163991349, Int.negSucc 287568621, Int.ofNat 469242687, Int.negSucc 166810702, Int.ofNat 78990031, Int.ofNat 281712261,
    Int.negSucc 402840733, Int.negSucc 159025651, Int.ofNat 322982808, Int.negSucc 6525553, Int.negSucc 224205166, Int.negSucc 41957940, Int.ofNat 139969497, Int.ofNat 97237721,
    Int.negSucc 60605244, Int.negSucc 49094916, Int.ofNat 26262040, Int.negSucc 6635577, Int.negSucc 18484761, Int.ofNat 14774937, Int.ofNat 2526051, Int.negSucc 6192488,
    Int.ofNat 5146254, Int.negSucc 660197, Int.negSucc 1633382, Int.ofNat 1362409, Int.negSucc 603322, Int.ofNat 111200, Int.ofNat 35104, Int.negSucc 63222,
    Int.ofNat 68202, Int.negSucc 61172, Int.ofNat 43903, Int.negSucc 25145, Int.ofNat 11649, Int.negSucc 4408, Int.ofNat 1360, Int.negSucc 334
],
  [
    Int.ofNat 3724357829969, Int.negSucc 7112560446299, Int.ofNat 6193393871676, Int.negSucc 4916070584740, Int.ofNat 3541234845788, Int.negSucc 2267440250180, Int.ofNat 1190296280547, Int.negSucc 325409075559,
    Int.negSucc 335921959124, Int.ofNat 788772572914, Int.negSucc 1015743687811, Int.ofNat 1018767296864, Int.negSucc 844386404845, Int.ofNat 580712365798, Int.negSucc 323407443882, Int.ofNat 137955805153,
    Int.negSucc 40398358507, Int.ofNat 7683868458, Int.negSucc 3876509324, Int.ofNat 3495872971, Int.ofNat 647860425, Int.negSucc 4751937137, Int.ofNat 4178182931, Int.ofNat 142842463,
    Int.negSucc 4129427330, Int.ofNat 4551823145, Int.negSucc 1842302480, Int.negSucc 1078525887, Int.ofNat 2114559866, Int.negSucc 966154062, Int.negSucc 646358698, Int.ofNat 1298418046,
    Int.negSucc 790609989, Int.negSucc 344824664, Int.ofNat 937345786, Int.negSucc 895160354, Int.ofNat 456206751, Int.ofNat 136897357, Int.negSucc 262119807, Int.ofNat 365339954,
    Int.negSucc 380162738, Int.ofNat 187390158, Int.negSucc 226394410, Int.negSucc 41419452, Int.ofNat 357715062, Int.negSucc 237189489, Int.ofNat 241056167, Int.ofNat 1990298,
    Int.negSucc 371209576, Int.ofNat 126623179, Int.ofNat 226000100, Int.negSucc 133776033, Int.negSucc 212936778, Int.ofNat 76431364, Int.ofNat 204297844, Int.negSucc 34667463,
    Int.negSucc 87412251, Int.ofNat 30022122, Int.negSucc 7704683, Int.negSucc 19450891, Int.ofNat 17710170, Int.negSucc 2945148, Int.negSucc 3214068, Int.ofNat 6869870,
    Int.negSucc 3118562, Int.negSucc 264280, Int.ofNat 1271408, Int.negSucc 1201796, Int.ofNat 703626, Int.negSucc 251337, Int.negSucc 58893, Int.ofNat 182794,
    Int.negSucc 166867, Int.ofNat 98387, Int.negSucc 39555, Int.ofNat 8554, Int.ofNat 1808, Int.negSucc 2961, Int.ofNat 1801, Int.negSucc 787
],
  [
    Int.negSucc 5767367828015, Int.ofNat 10220931010592, Int.negSucc 6722175852860, Int.ofNat 2181892832740, Int.ofNat 2022245290405, Int.negSucc 4802086229705, Int.ofNat 5709387253003, Int.negSucc 4980975607201,
    Int.ofNat 3310053470247, Int.negSucc 1488826533862, Int.ofNat 102443374013, Int.ofNat 613937502556, Int.negSucc 738588950795, Int.ofNat 518807735841, Int.negSucc 211943966131, Int.negSucc 15676610037,
    Int.ofNat 112502609152, Int.negSucc 108310951096, Int.ofNat 61422211851, Int.negSucc 18523819187, Int.negSucc 1714261015, Int.ofNat 2863997878, Int.ofNat 2476335663, Int.negSucc 5046467853,
    Int.ofNat 2737240528, Int.ofNat 1430007211, Int.negSucc 3716921538, Int.ofNat 3114643232, Int.negSucc 792229504, Int.negSucc 1030695311, Int.ofNat 1332775690, Int.negSucc 576939325,
    Int.negSucc 365036423, Int.ofNat 517754366, Int.negSucc 115293393, Int.negSucc 374244970, Int.ofNat 644951009, Int.negSucc 317775631, Int.negSucc 21028992, Int.ofNat 285123154,
    Int.negSucc 454631093, Int.ofNat 217428782, Int.negSucc 123144737, Int.ofNat 8004998, Int.ofNat 262330562, Int.negSucc 198037824, Int.ofNat 130440540, Int.negSucc 87213647,
    Int.negSucc 223109811, Int.ofNat 279920658, Int.ofNat 130641490, Int.negSucc 322678653, Int.negSucc 71339916, Int.ofNat 250354854, Int.ofNat 57119624, Int.negSucc 96916307,
    Int.negSucc 15424871, Int.ofNat 1373392, Int.negSucc 4412173, Int.ofNat 7300871, Int.negSucc 7427442, Int.ofNat 4159493, Int.ofNat 5392380, Int.negSucc 5507182,
    Int.ofNat 2966906, Int.negSucc 249442, Int.negSucc 1711927, Int.ofNat 1959020, Int.negSucc 1123128, Int.ofNat 132329, Int.ofNat 380319, Int.negSucc 409031,
    Int.ofNat 234844, Int.negSucc 76729, Int.negSucc 507, Int.ofNat 19299, Int.negSucc 15091, Int.ofNat 7756, Int.negSucc 3119, Int.ofNat 1040
],
  [
    Int.ofNat 4237918642288, Int.negSucc 7037136416561, Int.ofNat 3294528292147, Int.ofNat 1293488257085, Int.negSucc 5034308039610, Int.ofNat 6719069527341, Int.negSucc 6064991179186, Int.ofNat 3705356475114,
    Int.negSucc 784909585138, Int.negSucc 1594842490515, Int.ofNat 2803501101448, Int.negSucc 2812980590479, Int.ofNat 2039683296950, Int.negSucc 1041061459385, Int.ofNat 244478482618, Int.ofNat 176664452129,
    Int.negSucc 271511073979, Int.ofNat 193081065878, Int.negSucc 83441823242, Int.ofNat 14945275241, Int.ofNat 5613955377, Int.negSucc 2459247490, Int.negSucc 2157709711, Int.ofNat 953213013,
    Int.ofNat 2700873824, Int.negSucc 3767515111, Int.ofNat 1584669982, Int.ofNat 1474339749, Int.negSucc 2799578060, Int.ofNat 1893293688, Int.negSucc 236669554, Int.negSucc 924985087,
    Int.ofNat 872771920, Int.negSucc 238326564, Int.negSucc 210327384, Int.ofNat 331896105, Int.ofNat 51479652, Int.negSucc 296497606, Int.ofNat 294205610, Int.negSucc 219736473,
    Int.negSucc 152134733, Int.ofNat 274223805, Int.negSucc 248184973, Int.ofNat 275918410, Int.ofNat 22742283, Int.negSucc 252838468, Int.ofNat 204563464, Int.negSucc 248331367,
    Int.ofNat 21988673, Int.ofNat 414014304, Int.negSucc 241859332, Int.negSucc 269392666, Int.ofNat 204617638, Int.ofNat 159666758, Int.negSucc 33912029, Int.negSucc 87605389,
    Int.negSucc 20335008, Int.ofNat 41994625, Int.negSucc 10398796, Int.negSucc 19577748, Int.ofNat 20380445, Int.negSucc 784302, Int.negSucc 7967644, Int.ofNat 8794163,
    Int.negSucc 3580977, Int.negSucc 2232502, Int.ofNat 4047557, Int.negSucc 2542275, Int.ofNat 318934, Int.ofNat 830117, Int.negSucc 849338, Int.ofNat 432143,
    Int.negSucc 91165, Int.negSucc 49402, Int.ofNat 63497, Int.negSucc 38767, Int.ofNat 16867, Int.negSucc 5647, Int.ofNat 1452, Int.negSucc 259
]
]

private def st_HH_ccc4_p5 : List (List Int) := [
  [
    Int.negSucc 1176559100461, Int.ofNat 1766591290217, Int.negSucc 341744839366, Int.negSucc 1105204980256, Int.ofNat 1730040640641, Int.negSucc 1117113124691, Int.negSucc 515914697549, Int.ofNat 2461614959633,
    Int.negSucc 3908931756240, Int.ofNat 4339840779165, Int.negSucc 3728145168450, Int.ofNat 2466106814808, Int.negSucc 1106643241871, Int.ofNat 86908462725, Int.ofNat 421868922950, Int.negSucc 499369014298,
    Int.ofNat 349378042657, Int.negSucc 162856682079, Int.ofNat 40977151484, Int.ofNat 4435661967, Int.negSucc 6825412123, Int.ofNat 247909345, Int.ofNat 1178277083, Int.ofNat 1132238338,
    Int.negSucc 1730211857, Int.negSucc 363230087, Int.ofNat 2664364118, Int.negSucc 2825741973, Int.ofNat 847724786, Int.ofNat 1118718964, Int.negSucc 1845276240, Int.ofNat 1089317131,
    Int.ofNat 34490523, Int.negSucc 495694876, Int.ofNat 430472873, Int.ofNat 96034818, Int.negSucc 308601718, Int.ofNat 132905150, Int.ofNat 38529506, Int.negSucc 388466012,
    Int.ofNat 353375284, Int.negSucc 109742170, Int.negSucc 4952056, Int.ofNat 330355543, Int.negSucc 381649860, Int.ofNat 75656587, Int.ofNat 22641700, Int.negSucc 239110866,
    Int.ofNat 374169204, Int.ofNat 74198078, Int.negSucc 375997669, Int.ofNat 5239295, Int.ofNat 248710604, Int.ofNat 88112886, Int.negSucc 141510058, Int.negSucc 76356325,
    Int.ofNat 84955188, Int.negSucc 12603323, Int.negSucc 35640808, Int.ofNat 36491983, Int.negSucc 10822144, Int.negSucc 8328505, Int.ofNat 18159685, Int.negSucc 11634229,
    Int.negSucc 1276968, Int.ofNat 7633715, Int.negSucc 5824649, Int.ofNat 1190785, Int.ofNat 1575478, Int.negSucc 1788825, Int.ofNat 895909, Int.negSucc 132238,
    Int.negSucc 167763, Int.ofNat 173135, Int.negSucc 97062, Int.ofNat 38244, Int.negSucc 10713, Int.ofNat 1709, Int.ofNat 194, Int.negSucc 269
],
  [
    Int.negSucc 1653306790993, Int.ofNat 2750820143255, Int.negSucc 1196937027026, Int.negSucc 1020712596501, Int.ofNat 3382381108930, Int.negSucc 5286318644036, Int.ofNat 6220419694187, Int.negSucc 5947848173399,
    Int.ofNat 4608872478431, Int.negSucc 2672745867222, Int.ofNat 745699872699, Int.ofNat 669792084230, Int.negSucc 1348101650569, Int.ofNat 1366390122066, Int.negSucc 996291814681, Int.ofNat 537794461145,
    Int.negSucc 191038185930, Int.ofNat 15877170679, Int.ofNat 29178438348, Int.negSucc 17003757995, Int.ofNat 240375906, Int.ofNat 4196422653, Int.negSucc 1141427722, Int.negSucc 840415934,
    Int.negSucc 251938637, Int.ofNat 1681246821, Int.negSucc 1178771142, Int.negSucc 942621831, Int.ofNat 2280105324, Int.negSucc 1918438210, Int.ofNat 292323583, Int.ofNat 1114629015,
    Int.negSucc 1276980536, Int.ofNat 744438457, Int.ofNat 76514181, Int.negSucc 367741170, Int.ofNat 174784558, Int.negSucc 53178869, Int.negSucc 150537594, Int.negSucc 4683176,
    Int.ofNat 217115088, Int.negSucc 144962950, Int.ofNat 185267889, Int.ofNat 10871274, Int.negSucc 288558080, Int.ofNat 162661337, Int.negSucc 82996558, Int.negSucc 4102810,
    Int.ofNat 286931582, Int.negSucc 174722800, Int.negSucc 314343792, Int.ofNat 236408369, Int.ofNat 275267532, Int.negSucc 164755336, Int.negSucc 133729462, Int.ofNat 83252593,
    Int.ofNat 616338, Int.negSucc 22941661, Int.ofNat 25588845, Int.negSucc 21782482, Int.ofNat 5108551, Int.ofNat 20740064, Int.negSucc 22285278, Int.ofNat 4136871,
    Int.ofNat 10014053, Int.negSucc 10600187, Int.ofNat 3680606, Int.ofNat 1821774, Int.negSucc 3038386, Int.ofNat 1800694, Int.negSucc 419422, Int.negSucc 226023,
    Int.ofNat 304670, Int.negSucc 190132, Int.ofNat 84366, Int.negSucc 29485, Int.ofNat 8627, Int.negSucc 2296, Int.ofNat 634, Int.negSucc 200
],
  [
    Int.ofNat 3193189428056, Int.negSucc 5293437192316, Int.ofNat 2434158284402, Int.ofNat 1110099392680, Int.negSucc 4049742781989, Int.ofNat 5408277271796, Int.negSucc 4883149368453, Int.ofNat 2895482804051,
    Int.negSucc 334798867538, Int.negSucc 1859600980667, Int.ofNat 3072551095424, Int.negSucc 3184328767243, Int.ofNat 2497126874599, Int.negSucc 1501058899473, Int.ofNat 623211162653, Int.negSucc 79627209490,
    Int.negSucc 130430835209, Int.ofNat 132572876628, Int.negSucc 65176164743, Int.ofNat 12222912324, Int.ofNat 6029525018, Int.negSucc 3873447481, Int.negSucc 746215475, Int.ofNat 1140853029,
    Int.ofNat 330945276, Int.negSucc 609964160, Int.negSucc 654512894, Int.ofNat 1295177945, Int.negSucc 495658816, Int.negSucc 988375335, Int.ofNat 1761986557, Int.negSucc 1043749652,
    Int.negSucc 145481473, Int.ofNat 1075521169, Int.negSucc 1085888243, Int.ofNat 433181648, Int.ofNat 34107161, Int.negSucc 369762849, Int.ofNat 280020656, Int.negSucc 87505625,
    Int.ofNat 160970599, Int.negSucc 76665539, Int.ofNat 84675794, Int.negSucc 89443580, Int.negSucc 205985795, Int.ofNat 279007693, Int.negSucc 122248546, Int.ofNat 64415608,
    Int.ofNat 200808185, Int.negSucc 463113515, Int.negSucc 12134906, Int.ofNat 487618642, Int.negSucc 104591954, Int.negSucc 206607202, Int.ofNat 56415288, Int.ofNat 449028,
    Int.ofNat 24330844, Int.ofNat 6787673, Int.negSucc 51875769, Int.ofNat 36591518, Int.ofNat 19764279, Int.negSucc 38255409, Int.ofNat 14884584, Int.ofNat 10582887,
    Int.negSucc 15860928, Int.ofNat 6884351, Int.ofNat 1820141, Int.negSucc 4237003, Int.ofNat 2609145, Int.negSucc 601852, Int.negSucc 312670, Int.ofNat 396092,
    Int.negSucc 230008, Int.ofNat 98502, Int.negSucc 38998, Int.ofNat 17563, Int.negSucc 9035, Int.ofNat 4541, Int.negSucc 2017, Int.ofNat 771
],
  [
    Int.negSucc 2969189047031, Int.ofNat 5171678244245, Int.negSucc 3237716702794, Int.ofNat 1043382616451, Int.ofNat 430007336285, Int.negSucc 610205255528, Int.negSucc 422214940249, Int.ofNat 2038630670034,
    Int.negSucc 3426593721544, Int.ofNat 3994694750709, Int.negSucc 3605016802903, Int.ofNat 2545512758650, Int.negSucc 1305283247380, Int.ofNat 310127893918, Int.ofNat 242011542344, Int.negSucc 388769975174,
    Int.ofNat 300311268015, Int.negSucc 151288803354, Int.ofNat 43986836963, Int.ofNat 442625717, Int.negSucc 5689186337, Int.ofNat 297060445, Int.ofNat 1865495669, Int.negSucc 796721969,
    Int.negSucc 213946032, Int.negSucc 220799055, Int.ofNat 600177360, Int.negSucc 63417314, Int.negSucc 773519401, Int.ofNat 992774266, Int.negSucc 30859519, Int.negSucc 950226340,
    Int.ofNat 1287753921, Int.negSucc 715525431, Int.negSucc 309717436, Int.ofNat 750708873, Int.negSucc 772344348, Int.ofNat 352634297, Int.ofNat 92011892, Int.negSucc 100302895,
    Int.ofNat 174123824, Int.negSucc 158166841, Int.ofNat 104470400, Int.negSucc 287465819, Int.ofNat 173989815, Int.ofNat 159563507, Int.negSucc 229763301, Int.ofNat 327526645,
    Int.negSucc 274361106, Int.negSucc 335640854, Int.ofNat 509232301, Int.ofNat 96715908, Int.negSucc 254821621, Int.negSucc 19693432, Int.negSucc 7533621, Int.ofNat 85560842,
    Int.ofNat 4176310, Int.negSucc 104506646, Int.ofNat 72481763, Int.ofNat 29554903, Int.negSucc 66804427, Int.ofNat 31173157, Int.ofNat 13564972, Int.negSucc 26297683,
    Int.ofNat 12869366, Int.ofNat 2199049, Int.negSucc 6804974, Int.ofNat 4077642, Int.negSucc 642997, Int.negSucc 747045, Int.ofNat 671449, Int.negSucc 276132,
    Int.ofNat 51592, Int.ofNat 5700, Int.negSucc 3055, Int.negSucc 3704, Int.ofNat 4491, Int.negSucc 2743, Int.ofNat 1204, Int.negSucc 419
],
  [
    Int.ofNat 2622249586929, Int.negSucc 4832174371418, Int.ofNat 3816810388904, Int.negSucc 2727289399572, Int.ofNat 2081581000157, Int.negSucc 2087118846829, Int.ofNat 2544633590696, Int.negSucc 2998012302560,
    Int.ofNat 3020999151589, Int.negSucc 2453869351911, Int.ofNat 1460463760319, Int.negSucc 396722420883, Int.negSucc 399673919436, Int.ofNat 768441666607, Int.negSucc 755906274636, Int.ofNat 533942754317,
    Int.negSucc 281119092707, Int.ofNat 103064226014, Int.negSucc 19217505818, Int.negSucc 2229422520, Int.ofNat 282190122, Int.ofNat 2496982913, Int.negSucc 1785345552, Int.ofNat 131186225,
    Int.ofNat 270297648, Int.negSucc 107309138, Int.ofNat 312026645, Int.negSucc 612072079, Int.ofNat 583193723, Int.ofNat 215686317, Int.negSucc 789735168, Int.ofNat 705881632,
    Int.negSucc 21348214, Int.negSucc 790257179, Int.ofNat 797372483, Int.negSucc 390914060, Int.negSucc 205488652, Int.ofNat 569141860, Int.negSucc 331796689, Int.ofNat 138740270,
    Int.ofNat 33249744, Int.negSucc 139224019, Int.negSucc 47513667, Int.negSucc 12492217, Int.ofNat 210316360, Int.negSucc 121160194, Int.ofNat 97605851, Int.negSucc 28147146,
    Int.negSucc 357946844, Int.ofNat 244856052, Int.ofNat 286939838, Int.negSucc 117171455, Int.negSucc 188548903, Int.negSucc 43108837, Int.ofNat 178363042, Int.negSucc 5368423,
    Int.negSucc 144317536, Int.ofNat 96517271, Int.ofNat 33126979, Int.negSucc 83473586, Int.ofNat 45541176, Int.ofNat 12453516, Int.negSucc 35640061, Int.ofNat 21087454,
    Int.ofNat 1051608, Int.negSucc 9944164, Int.ofNat 6884625, Int.negSucc 1498583, Int.negSucc 1090512, Int.ofNat 1208000, Int.negSucc 597003, Int.ofNat 161658,
    Int.ofNat 3253, Int.negSucc 35034, Int.ofNat 29071, Int.negSucc 18487, Int.ofNat 10260, Int.negSucc 5007, Int.ofNat 2134, Int.negSucc 793
],
  [
    Int.negSucc 1957306572589, Int.ofNat 3595763434020, Int.negSucc 2779929618944, Int.ofNat 1806931014325, Int.negSucc 1020280789053, Int.ofNat 588311627195, Int.negSucc 447512741410, Int.ofNat 391849287913,
    Int.negSucc 230307257949, Int.negSucc 93108017145, Int.ofNat 487846339250, Int.negSucc 798482097716, Int.ofNat 912242100882, Int.negSucc 818384921412, Int.ofNat 595485052723, Int.negSucc 351217960246,
    Int.ofNat 163438458300, Int.negSucc 56416672045, Int.ofNat 12659582154, Int.negSucc 1726450752, Int.ofNat 509442270, Int.ofNat 32365379, Int.negSucc 1001121569, Int.ofNat 1313368912,
    Int.negSucc 1006514849, Int.ofNat 723841797, Int.negSucc 334185717, Int.negSucc 56640099, Int.ofNat 711883407, Int.negSucc 950779905, Int.ofNat 583173167, Int.ofNat 43603643,
    Int.negSucc 636785437, Int.ofNat 470434566, Int.negSucc 47052020, Int.negSucc 300235509, Int.ofNat 387775535, Int.ofNat 37701921, Int.negSucc 258831586, Int.ofNat 236611977,
    Int.negSucc 132262521, Int.negSucc 221665529, Int.ofNat 252317479, Int.negSucc 17462768, Int.ofNat 15671917, Int.ofNat 103142425, Int.negSucc 204310588, Int.negSucc 96768629,
    Int.ofNat 42260501, Int.ofNat 196919282, Int.ofNat 222093181, Int.negSucc 310826196, Int.negSucc 216281937, Int.ofNat 319190545, Int.ofNat 2725655, Int.negSucc 185863406,
    Int.ofNat 117251048, Int.ofNat 14086840, Int.negSucc 74270626, Int.ofNat 59716338, Int.negSucc 5866356, Int.negSucc 32468136, Int.ofNat 28469513, Int.negSucc 4820091,
    Int.negSucc 9189833, Int.ofNat 8493089, Int.negSucc 2933343, Int.negSucc 462711, Int.ofNat 1182220, Int.negSucc 865146, Int.ofNat 467553, Int.negSucc 189986,
    Int.ofNat 22947, Int.ofNat 52543, Int.negSucc 64077, Int.ofNat 46685, Int.negSucc 25881, Int.ofNat 11736, Int.negSucc 4505, Int.ofNat 1494
],
  [
    Int.ofNat 182983419947, Int.negSucc 227326857081, Int.negSucc 138976043843, Int.ofNat 607580286646, Int.negSucc 1032123696037, Int.ofNat 1303566639143, Int.negSucc 1381399343131, Int.ofNat 1290271109404,
    Int.negSucc 1091130713982, Int.ofNat 849201681347, Int.negSucc 613612822336, Int.ofNat 412483320257, Int.negSucc 257546967239, Int.ofNat 149385716509, Int.negSucc 81924500763, Int.ofNat 44135175283,
    Int.negSucc 24499733560, Int.ofNat 13263079817, Int.negSucc 5793306004, Int.ofNat 613712618, Int.ofNat 1838715058, Int.negSucc 1957327046, Int.ofNat 997133791, Int.ofNat 45463780,
    Int.negSucc 404358841, Int.ofNat 721357869, Int.negSucc 856119148, Int.ofNat 1000689737, Int.negSucc 752473801, Int.ofNat 8567040, Int.ofNat 516264447, Int.negSucc 831455482,
    Int.ofNat 416393624, Int.ofNat 118383385, Int.negSucc 296522730, Int.ofNat 298996129, Int.ofNat 163946640, Int.negSucc 328424803, Int.ofNat 134290156, Int.negSucc 3130811,
    Int.negSucc 364867570, Int.ofNat 358537082, Int.ofNat 329040, Int.negSucc 53477638, Int.ofNat 266491721, Int.negSucc 396894372, Int.negSucc 32171575, Int.ofNat 129757285,
    Int.negSucc 90430869, Int.ofNat 476738184, Int.negSucc 184596452, Int.negSucc 522251625, Int.ofNat 395908290, Int.ofNat 118207465, Int.negSucc 252744739, Int.ofNat 118118053,
    Int.negSucc 2052792, Int.negSucc 61766535, Int.ofNat 86657946, Int.negSucc 39555380, Int.negSucc 28299641, Int.ofNat 44626239, Int.negSucc 17530440, Int.negSucc 6975297,
    Int.ofNat 11280024, Int.negSucc 5736256, Int.ofNat 1075840, Int.ofNat 684589, Int.negSucc 1019270, Int.ofNat 874615, Int.negSucc 530602, Int.ofNat 177247,
    Int.ofNat 40251, Int.negSucc 106331, Int.ofNat 88234, Int.negSucc 50682, Int.ofNat 22909, Int.negSucc 8550, Int.ofNat 2695, Int.negSucc 725
],
  [
    Int.ofNat 2090492554165, Int.negSucc 3849644382957, Int.ofNat 2967015945875, Int.negSucc 1817524404067, Int.ofNat 733914823022, Int.ofNat 35044470413, Int.negSucc 403032448310, Int.ofNat 439292860754,
    Int.negSucc 298597798810, Int.ofNat 131930336646, Int.negSucc 28589808452, Int.ofNat 3826458615, Int.negSucc 27117951681, Int.ofNat 57785133984, Int.negSucc 71841630867, Int.ofNat 65345525927,
    Int.negSucc 47480627006, Int.ofNat 28302640438, Int.negSucc 13714837715, Int.ofNat 4825855480, Int.negSucc 174335308, Int.negSucc 1485161691, Int.ofNat 1880164252, Int.negSucc 1413800477,
    Int.ofNat 1130439977, Int.negSucc 802639868, Int.ofNat 397029656, Int.ofNat 90371860, Int.negSucc 851881282, Int.ofNat 992198557, Int.negSucc 868430172, Int.ofNat 264082027,
    Int.ofNat 301348631, Int.negSucc 256467158, Int.ofNat 178689780, Int.ofNat 208751029, Int.negSucc 242847439, Int.negSucc 152801589, Int.ofNat 292078666, Int.negSucc 532982329,
    Int.ofNat 362292652, Int.ofNat 210268855, Int.negSucc 352217052, Int.ofNat 506219519, Int.negSucc 461322940, Int.negSucc 174826215, Int.ofNat 413026860, Int.negSucc 313713151,
    Int.ofNat 413837814, Int.ofNat 103223675, Int.negSucc 719781065, Int.ofNat 269552521, Int.ofNat 318032687, Int.negSucc 255118505, Int.ofNat 33575225, Int.negSucc 104568,
    Int.negSucc 28507073, Int.ofNat 102100713, Int.negSucc 72548178, Int.negSucc 27677776, Int.ofNat 65789574, Int.negSucc 30560132, Int.negSucc 8206442, Int.ofNat 17233478,
    Int.negSucc 9797424, Int.ofNat 2483516, Int.ofNat 898222, Int.negSucc 1921077, Int.ofNat 1743541, Int.negSucc 977208, Int.ofNat 221339, Int.ofNat 174613,
    Int.negSucc 237526, Int.ofNat 156118, Int.negSucc 69392, Int.ofNat 20799, Int.negSucc 2699, Int.negSucc 1325, Int.ofNat 1196, Int.negSucc 568
]
]

private def st_HH_ccc4_p6 : List (List Int) := [
  [
    Int.negSucc 4275905053857, Int.ofNat 7524587937030, Int.negSucc 4819143161264, Int.ofNat 1395170529777, Int.ofNat 1618555563756, Int.negSucc 3384648021900, Int.ofNat 3641250329261, Int.negSucc 2706862786741,
    Int.ofNat 1238170672448, Int.ofNat 101216504928, Int.negSucc 900339523090, Int.ofNat 1084377549833, Int.negSucc 835028423048, Int.ofNat 426301952860, Int.negSucc 78930211138, Int.negSucc 108701825692,
    Int.ofNat 148749525507, Int.negSucc 107209067071, Int.ofNat 49642486861, Int.negSucc 10826833728, Int.negSucc 3426621968, Int.ofNat 3629790110, Int.negSucc 249405855, Int.negSucc 1377965117,
    Int.ofNat 1147265631, Int.negSucc 820041184, Int.ofNat 675363677, Int.negSucc 936127935, Int.ofNat 556515929, Int.ofNat 126604722, Int.negSucc 711402097, Int.ofNat 1010240403,
    Int.negSucc 455009615, Int.negSucc 33712415, Int.ofNat 435532070, Int.negSucc 498106325, Int.negSucc 13010227, Int.ofNat 206906580, Int.negSucc 340054847, Int.ofNat 266413166,
    Int.ofNat 260484624, Int.negSucc 335594539, Int.ofNat 287023238, Int.negSucc 245820169, Int.negSucc 306880674, Int.ofNat 483042180, Int.negSucc 152303234, Int.ofNat 155208428,
    Int.ofNat 222094886, Int.negSucc 647361342, Int.ofNat 34805817, Int.ofNat 409047259, Int.negSucc 96240629, Int.negSucc 108553411, Int.negSucc 50460341, Int.ofNat 73989534,
    Int.ofNat 92538777, Int.negSucc 116191990, Int.negSucc 8103834, Int.ofNat 72954373, Int.negSucc 38797738, Int.negSucc 5401923, Int.ofNat 16333699, Int.negSucc 10438214,
    Int.ofNat 4622737, Int.negSucc 685489, Int.negSucc 2130676, Int.ofNat 2891343, Int.negSucc 1766812, Int.ofNat 281368, Int.ofNat 482716, Int.negSucc 517875,
    Int.ofNat 276529, Int.negSucc 75977, Int.negSucc 11036, Int.ofNat 26448, Int.negSucc 18068, Int.ofNat 8638, Int.negSucc 3306, Int.ofNat 1064
],
  [
    Int.ofNat 4122645217130, Int.negSucc 7105706062900, Int.ofNat 4154352457861, Int.negSucc 570993536310, Int.negSucc 2303212209582, Int.ofNat 3556311459755, Int.negSucc 3045282260939, Int.ofNat 1344451276016,
    Int.ofNat 622315319691, Int.negSucc 2040821851311, Int.ofNat 2523331630896, Int.negSucc 2160073685402, Int.ofNat 1345590109705, Int.negSucc 516319903881, Int.negSucc 46001909287, Int.ofNat 277328137367,
    Int.negSucc 269109451251, Int.ofNat 162632577025, Int.negSucc 62413033149, Int.ofNat 9202717114, Int.ofNat 4375339355, Int.negSucc 1346007527, Int.negSucc 2390543756, Int.ofNat 2043861171,
    Int.negSucc 454449753, Int.negSucc 602607307, Int.ofNat 469373504, Int.negSucc 257279190, Int.ofNat 515538385, Int.negSucc 485037997, Int.ofNat 374376162, Int.ofNat 364835438,
    Int.negSucc 825430852, Int.ofNat 643344012, Int.negSucc 264617712, Int.negSucc 574512216, Int.ofNat 807280172, Int.negSucc 548131089, Int.ofNat 237621241, Int.ofNat 511657979,
    Int.negSucc 663728640, Int.ofNat 402992233, Int.negSucc 270804152, Int.negSucc 352559391, Int.ofNat 573310202, Int.negSucc 144424380, Int.ofNat 135412178, Int.ofNat 151084032,
    Int.negSucc 486077577, Int.negSucc 63684431, Int.ofNat 277317219, Int.ofNat 136483963, Int.negSucc 155900551, Int.negSucc 223745564, Int.ofNat 218220945, Int.ofNat 116145114,
    Int.negSucc 206539906, Int.ofNat 36614438, Int.ofNat 76962338, Int.negSucc 58379634, Int.ofNat 14309043, Int.ofNat 4852203, Int.negSucc 12588039, Int.ofNat 14814491,
    Int.negSucc 8095312, Int.negSucc 1768790, Int.ofNat 6179114, Int.negSucc 4314955, Int.ofNat 784922, Int.ofNat 1083026, Int.negSucc 1138016, Int.ofNat 539481,
    Int.negSucc 80232, Int.negSucc 87914, Int.ofNat 91342, Int.negSucc 52663, Int.ofNat 22621, Int.negSucc 7810, Int.ofNat 2224, Int.negSucc 523
],
  [
    Int.negSucc 337957734932, Int.ofNat 511705208719, Int.negSucc 154289746686, Int.negSucc 77552851937, Int.negSucc 107187534787, Int.ofNat 777951939935, Int.negSucc 1720607538109, Int.ofNat 2549283054803,
    Int.negSucc 2910863869631, Int.ofNat 2665355195697, Int.negSucc 1934775967365, Int.ofNat 1016687421137, Int.negSucc 220728397421, Int.negSucc 265182292880, Int.ofNat 422982651776, Int.negSucc 357658281607,
    Int.ofNat 210088432933, Int.negSucc 83164023574, Int.ofNat 14995170991, Int.ofNat 4407844134, Int.negSucc 2577662912, Int.negSucc 1437696078, Int.ofNat 1085347643, Int.ofNat 886138442,
    Int.negSucc 1883226220, Int.ofNat 1432719903, Int.negSucc 404294751, Int.ofNat 91913970, Int.ofNat 289560871, Int.negSucc 491368831, Int.ofNat 886566524, Int.negSucc 1041371821,
    Int.ofNat 384951991, Int.ofNat 206361966, Int.negSucc 906457577, Int.ofNat 940980569, Int.negSucc 321220845, Int.negSucc 81997093, Int.ofNat 636781944, Int.negSucc 623820811,
    Int.ofNat 148148837, Int.negSucc 6228740, Int.negSucc 369692533, Int.ofNat 449898647, Int.negSucc 10020894, Int.ofNat 15537225, Int.ofNat 64454698, Int.negSucc 319659045,
    Int.ofNat 22638332, Int.ofNat 64154059, Int.ofNat 249398282, Int.negSucc 39423005, Int.negSucc 437057036, Int.ofNat 285471709, Int.ofNat 219477484, Int.negSucc 311264714,
    Int.ofNat 55186484, Int.ofNat 101263141, Int.negSucc 84097456, Int.ofNat 37777526, Int.negSucc 8235678, Int.negSucc 20617321, Int.ofNat 34217943, Int.negSucc 19464033,
    Int.negSucc 4381415, Int.ofNat 14390764, Int.negSucc 9361334, Int.ofNat 995429, Int.ofNat 2983374, Int.negSucc 2688999, Int.ofNat 1092162, Int.negSucc 19635,
    Int.negSucc 299670, Int.ofNat 245560, Int.negSucc 125377, Int.ofNat 47371, Int.negSucc 13558, Int.ofNat 2708, Int.negSucc 194, Int.negSucc 122
],
  [
    Int.negSucc 3808082242693, Int.ofNat 6608457358323, Int.negSucc 3918010194786, Int.ofNat 417645137413, Int.ofNat 2808963021183, Int.negSucc 4859218696519, Int.ofNat 5312827231351, Int.negSucc 4322616612897,
    Int.ofNat 2480086511875, Int.negSucc 530297879394, Int.negSucc 924366490868, Int.ofNat 1608722922586, Int.negSucc 1589482280011, Int.ofNat 1149382454896, Int.negSucc 610473969537, Int.ofNat 195059346857,
    Int.ofNat 20898475261, Int.negSucc 76265515308, Int.ofNat 52496031612, Int.negSucc 17165433013, Int.negSucc 1055281395, Int.ofNat 2853205069, Int.ofNat 603199116, Int.negSucc 1728694578,
    Int.ofNat 401490227, Int.ofNat 1468555392, Int.negSucc 1800745929, Int.ofNat 1355404080, Int.negSucc 800975766, Int.ofNat 318576944, Int.negSucc 27189286, Int.negSucc 802153607,
    Int.ofNat 1306936928, Int.negSucc 1355660719, Int.ofNat 859547157, Int.ofNat 256901550, Int.negSucc 839623720, Int.ofNat 1050977111, Int.negSucc 814889284, Int.ofNat 51321240,
    Int.ofNat 252904667, Int.negSucc 457145725, Int.ofNat 554711263, Int.negSucc 124702797, Int.ofNat 4475162, Int.negSucc 306644, Int.negSucc 345133028, Int.ofNat 220087256,
    Int.negSucc 33023938, Int.ofNat 196014789, Int.ofNat 131298972, Int.negSucc 542758967, Int.ofNat 223672474, Int.ofNat 344678948, Int.negSucc 344849335, Int.ofNat 8614710,
    Int.ofNat 127626201, Int.negSucc 76350668, Int.ofNat 40999553, Int.negSucc 24082295, Int.negSucc 20904611, Int.ofNat 51333060, Int.negSucc 30846154, Int.negSucc 8183423,
    Int.ofNat 23769441, Int.negSucc 13929363, Int.negSucc 260131, Int.ofNat 5915806, Int.negSucc 4368918, Int.ofNat 1285443, Int.ofNat 394346, Int.negSucc 677031,
    Int.ofNat 424068, Int.negSucc 171636, Int.ofNat 45599, Int.negSucc 4941, Int.negSucc 2320, Int.ofNat 1664, Int.negSucc 601, Int.ofNat 145
],
  [
    Int.ofNat 4928885356000, Int.negSucc 8527719385297, Int.ofNat 5069324319717, Int.negSucc 835012298981, Int.negSucc 2612014935517, Int.ofNat 4166556585781, Int.negSucc 3594723629798, Int.ofNat 1515913378892,
    Int.ofNat 984808789356, Int.negSucc 2889111341445, Int.ofNat 3646690665409, Int.negSucc 3290235965100, Int.ofNat 2264683271182, Int.negSucc 1124614715121, Int.ofNat 269299005867, Int.ofNat 164664730327,
    Int.negSucc 257864356252, Int.ofNat 179913577355, Int.negSucc 75241058952, Int.ofNat 12249015965, Int.ofNat 6240254744, Int.negSucc 3431726146, Int.negSucc 492867090, Int.ofNat 353918054,
    Int.ofNat 1582063657, Int.negSucc 2003274920, Int.ofNat 768947695, Int.ofNat 383414905, Int.negSucc 1098414906, Int.ofNat 995584888, Int.negSucc 1051552563, Int.ofNat 1015894335,
    Int.negSucc 512594837, Int.negSucc 53268836, Int.ofNat 926729417, Int.negSucc 1114019923, Int.ofNat 702878117, Int.negSucc 248841525, Int.negSucc 444363351, Int.ofNat 501670605,
    Int.negSucc 279038982, Int.ofNat 261713761, Int.ofNat 62540940, Int.negSucc 71611648, Int.negSucc 84387865, Int.negSucc 244877867, Int.ofNat 239076648, Int.negSucc 78044675,
    Int.ofNat 134726097, Int.ofNat 226558907, Int.negSucc 530554575, Int.ofNat 140978281, Int.ofNat 382086055, Int.negSucc 291387991, Int.negSucc 39606921, Int.ofNat 90280055,
    Int.negSucc 20040975, Int.ofNat 53253707, Int.negSucc 76060973, Int.negSucc 4185426, Int.ofNat 77112807, Int.negSucc 54627001, Int.negSucc 9328387, Int.ofNat 36275284,
    Int.negSucc 20254082, Int.negSucc 2253415, Int.ofNat 9743565, Int.negSucc 5859404, Int.ofNat 714942, Int.ofNat 1354628, Int.negSucc 1161019, Int.ofNat 460334,
    Int.negSucc 46435, Int.negSucc 64493, Int.ofNat 50597, Int.negSucc 21133, Int.ofNat 5269, Int.negSucc 207, Int.negSucc 560, Int.ofNat 352
],
  [
    Int.negSucc 2548577531567, Int.ofNat 4510091906704, Int.negSucc 3070052151545, Int.ofNat 1553485347493, Int.negSucc 751170384957, Int.ofNat 1031396947031, Int.negSucc 2164995456611, Int.ofNat 3488447533160,
    Int.negSucc 4289443342272, Int.ofNat 4171775371181, Int.negSucc 3207590823458, Int.ofNat 1823907133618, Int.negSucc 534955548606, Int.negSucc 309587070498, Int.ofNat 632279907710, Int.negSucc 574231132450,
    Int.ofNat 356350906550, Int.negSucc 151744010573, Int.ofNat 34159834427, Int.ofNat 5188646644, Int.negSucc 5813519467, Int.negSucc 33810934, Int.ofNat 1283738242, Int.ofNat 145297867,
    Int.negSucc 641217728, Int.negSucc 688773721, Int.ofNat 1733791775, Int.negSucc 1914669098, Int.ofNat 1174579264, Int.negSucc 410226878, Int.ofNat 23964800, Int.ofNat 550612395,
    Int.negSucc 884269728, Int.ofNat 1183706614, Int.negSucc 982955601, Int.ofNat 221019269, Int.ofNat 280047617, Int.negSucc 678111721, Int.ofNat 576977462, Int.negSucc 171949120,
    Int.ofNat 132150310, Int.negSucc 6491955, Int.negSucc 27088870, Int.negSucc 56752007, Int.negSucc 262778005, Int.ofNat 397224576, Int.negSucc 180151193, Int.ofNat 49395285,
    Int.ofNat 251110339, Int.negSucc 501436904, Int.ofNat 151745441, Int.ofNat 307085835, Int.negSucc 229463491, Int.ofNat 1317706, Int.negSucc 34477998, Int.ofNat 47210581,
    Int.ofNat 123594699, Int.negSucc 187989205, Int.ofNat 20641173, Int.ofNat 137329721, Int.negSucc 109705059, Int.negSucc 7602602, Int.ofNat 63671925, Int.negSucc 38680353,
    Int.negSucc 2553879, Int.ofNat 17633429, Int.negSucc 10993938, Int.ofNat 1274177, Int.ofNat 2783672, Int.negSucc 2390441, Int.ofNat 929049, Int.negSucc 38057,
    Int.negSucc 206817, Int.ofNat 167481, Int.negSucc 85209, Int.ofNat 33496, Int.negSucc 10953, Int.ofNat 3126, Int.negSucc 817, Int.ofNat 206
],
  [
    Int.negSucc 2994358850615, Int.ofNat 5101799433610, Int.negSucc 2725721487266, Int.negSucc 383458693651, Int.ofNat 3260499206481, Int.negSucc 5064390518717, Int.ofNat 5362309835394, Int.negSucc 4252373784863,
    Int.ofNat 2280181680996, Int.negSucc 187566063330, Int.negSucc 1386355723967, Int.ofNat 2122332558726, Int.negSucc 2067475047989, Int.ofNat 1523576801659, Int.negSucc 854566295730, Int.ofNat 325409024239,
    Int.negSucc 33521023451, Int.negSucc 59341167763, Int.ofNat 48564922161, Int.negSucc 15385914583, Int.negSucc 2900963134, Int.ofNat 4409165971, Int.negSucc 817660046, Int.negSucc 735639725,
    Int.negSucc 434871509, Int.ofNat 1369060275, Int.negSucc 915303521, Int.negSucc 118355020, Int.ofNat 900169061, Int.negSucc 777198695, Int.ofNat 618666100, Int.negSucc 447162410,
    Int.ofNat 260077751, Int.negSucc 80350315, Int.negSucc 410176344, Int.ofNat 492742815, Int.negSucc 299921605, Int.ofNat 42378666, Int.ofNat 307310030, Int.negSucc 109719697,
    Int.negSucc 173647919, Int.ofNat 211117889, Int.negSucc 223971789, Int.negSucc 174095302, Int.ofNat 518811131, Int.negSucc 295479182, Int.ofNat 55900872, Int.ofNat 267752777,
    Int.negSucc 564250964, Int.ofNat 241651251, Int.ofNat 217639148, Int.negSucc 255561194, Int.ofNat 143028084, Int.negSucc 173245427, Int.ofNat 50571907, Int.ofNat 259993576,
    Int.negSucc 315848370, Int.ofNat 15157396, Int.ofNat 235148233, Int.negSucc 177312746, Int.negSucc 18647598, Int.ofNat 108275614, Int.negSucc 63525488, Int.negSucc 6450762,
    Int.ofNat 31187914, Int.negSucc 18987506, Int.ofNat 1886093, Int.ofNat 5201800, Int.negSucc 4478520, Int.ofNat 1846965, Int.negSucc 179757, Int.negSucc 350707,
    Int.ofNat 342736, Int.negSucc 214018, Int.ofNat 111124, Int.negSucc 51875, Int.ofNat 22269, Int.negSucc 8779, Int.ofNat 3152, Int.negSucc 1023
],
  [
    Int.ofNat 4464502605775, Int.negSucc 7804423388197, Int.ofNat 4914106771422, Int.negSucc 1469460391170, Int.negSucc 1172477702439, Int.ofNat 2131134351678, Int.negSucc 1344112594421, Int.negSucc 511200880450,
    Int.ofNat 2433880112464, Int.negSucc 3596945891266, Int.ofNat 3673748475898, Int.negSucc 2862341571967, Int.ofNat 1664268759868, Int.negSucc 581185082321, Int.negSucc 99014187089, Int.ofNat 349655519989,
    Int.negSucc 315857801031, Int.ofNat 179157010175, Int.negSucc 62706718580, Int.ofNat 5839106884, Int.ofNat 6065789542, Int.negSucc 1878245730, Int.negSucc 1441056370, Int.ofNat 864660834,
    Int.ofNat 461742857, Int.negSucc 287126190, Int.negSucc 471754365, Int.ofNat 947374517, Int.negSucc 527013982, Int.negSucc 1478874, Int.ofNat 173768857, Int.negSucc 229200578,
    Int.ofNat 67920101, Int.negSucc 135213984, Int.ofNat 62781191, Int.ofNat 166813318, Int.negSucc 161227460, Int.ofNat 133521818, Int.ofNat 221720243, Int.negSucc 533038482,
    Int.ofNat 348035487, Int.negSucc 32558613, Int.negSucc 460542042, Int.ofNat 753143736, Int.negSucc 387344307, Int.negSucc 92945296, Int.ofNat 492984034, Int.negSucc 683922313,
    Int.ofNat 319322594, Int.ofNat 215263354, Int.negSucc 414515272, Int.ofNat 344277389, Int.negSucc 241499764, Int.negSucc 59470186, Int.ofNat 442717210, Int.negSucc 407584107,
    Int.negSucc 52639557, Int.ofNat 366251980, Int.negSucc 233566701, Int.negSucc 62248035, Int.ofNat 172997511, Int.negSucc 84056778, Int.negSucc 25750584, Int.ofNat 53974675,
    Int.negSucc 25614284, Int.negSucc 3308965, Int.ofNat 11471340, Int.negSucc 6931661, Int.ofNat 1357646, Int.ofNat 1022419, Int.negSucc 1106937, Int.ofNat 565798,
    Int.negSucc 175996, Int.ofNat 21723, Int.ofNat 11211, Int.negSucc 8893, Int.ofNat 3523, Int.negSucc 928, Int.ofNat 142, Int.ofNat 7
]
]

private def st_HH_ccc4_p7 : List (List Int) := [
  [
    Int.ofNat 90747809870, Int.negSucc 43968907235, Int.negSucc 363881088181, Int.ofNat 1006932951854, Int.negSucc 1778698364083, Int.ofNat 2488695614140, Int.negSucc 2910392100464, Int.ofNat 2876085022902,
    Int.negSucc 2364764932182, Int.ofNat 1524573957162, Int.negSucc 611732658399, Int.negSucc 122921969769, Int.ofNat 534315992300, Int.negSucc 621919740689, Int.ofNat 493685329670, Int.negSucc 291459522763,
    Int.ofNat 121352110581, Int.negSucc 25611580657, Int.negSucc 6497286955, Int.ofNat 6460974936, Int.negSucc 159046019, Int.negSucc 1907234343, Int.ofNat 655053915, Int.ofNat 728567518,
    Int.negSucc 656225689, Int.ofNat 174520699, Int.negSucc 46892004, Int.ofNat 307354588, Int.negSucc 517518896, Int.ofNat 186341131, Int.ofNat 211209138, Int.negSucc 589182355,
    Int.ofNat 687315090, Int.negSucc 527862552, Int.ofNat 363535497, Int.ofNat 80743626, Int.negSucc 525539796, Int.ofNat 837001322, Int.negSucc 890853546, Int.ofNat 336656345,
    Int.ofNat 371363265, Int.negSucc 879744818, Int.ofNat 1001381312, Int.negSucc 433558874, Int.negSucc 335574122, Int.ofNat 772582748, Int.negSucc 830709954, Int.ofNat 349559833,
    Int.ofNat 364056590, Int.negSucc 665396019, Int.ofNat 529774792, Int.negSucc 199759716, Int.negSucc 265074370, Int.ofNat 623394230, Int.negSucc 435242155, Int.negSucc 166269214,
    Int.ofNat 498808699, Int.negSucc 270296726, Int.negSucc 122296980, Int.ofNat 243554044, Int.negSucc 101705051, Int.negSucc 51327611, Int.ofNat 81037161, Int.negSucc 32428589,
    Int.negSucc 10729448, Int.ofNat 19728346, Int.negSucc 9943205, Int.ofNat 378671, Int.ofNat 2931977, Int.negSucc 2305163, Int.ofNat 912556, Int.negSucc 81271,
    Int.negSucc 171812, Int.ofNat 159691, Int.negSucc 92181, Int.ofNat 42179, Int.negSucc 16516, Int.ofNat 5740, Int.negSucc 1806, Int.ofNat 519
],
  [
    Int.negSucc 1370053060361, Int.ofNat 2322829789689, Int.negSucc 1240759892005, Int.negSucc 75617790382, Int.ofNat 1128271624442, Int.negSucc 1566826799643, Int.ofNat 1319770446085, Int.negSucc 590797566465,
    Int.negSucc 266880306914, Int.ofNat 920650124503, Int.negSucc 1190688087504, Int.ofNat 1086911193968, Int.negSucc 756026147997, Int.ofNat 381549733982, Int.negSucc 97600816463, Int.negSucc 48559963102,
    Int.ofNat 81877709550, Int.negSucc 57788383074, Int.ofNat 24327728654, Int.negSucc 4131486719, Int.negSucc 1363855474, Int.ofNat 225691356, Int.ofNat 1257630920, Int.negSucc 1097616980,
    Int.ofNat 266812103, Int.ofNat 150966269, Int.negSucc 295194341, Int.ofNat 361564100, Int.negSucc 740964991, Int.ofNat 1009030065, Int.negSucc 954444690, Int.ofNat 612191897,
    Int.ofNat 34367932, Int.negSucc 547482379, Int.ofNat 994585194, Int.negSucc 1189193431, Int.ofNat 926156772, Int.negSucc 400004979, Int.negSucc 456541715, Int.ofNat 1148752153,
    Int.negSucc 1258929302, Int.ofNat 863770628, Int.ofNat 40119894, Int.negSucc 893592120, Int.ofNat 1132328747, Int.negSucc 845269432, Int.ofNat 88328607, Int.ofNat 690087049,
    Int.negSucc 914322217, Int.ofNat 601372957, Int.negSucc 8486974, Int.negSucc 539369092, Int.ofNat 751092920, Int.negSucc 366464879, Int.negSucc 321998287, Int.ofNat 607141840,
    Int.negSucc 268166621, Int.negSucc 197968641, Int.ofNat 307588637, Int.negSucc 107769713, Int.negSucc 82392785, Int.ofNat 106715548, Int.negSucc 35642457, Int.negSucc 19914849,
    Int.ofNat 27294464, Int.negSucc 11496554, Int.negSucc 1317019, Int.ofNat 4610865, Int.negSucc 2910195, Int.ofNat 826152, Int.ofNat 148761, Int.negSucc 310452,
    Int.ofNat 201269, Int.negSucc 90096, Int.ofNat 31871, Int.negSucc 9535, Int.ofNat 2593, Int.negSucc 706, Int.ofNat 209, Int.negSucc 66
],
  [
    Int.ofNat 209762367492, Int.negSucc 392090374967, Int.ofNat 332026960423, Int.negSucc 291586079708, Int.ofNat 317808345362, Int.negSucc 420168267738, Int.ofNat 560535762946, Int.negSucc 672367066610,
    Int.ofNat 696239170338, Int.negSucc 610737178256, Int.ofNat 441241884835, Int.negSucc 243711917933, Int.ofNat 75741275627, Int.ofNat 28649698790, Int.negSucc 66997838090, Int.ofNat 60425569972,
    Int.negSucc 36257032164, Int.ofNat 14710618594, Int.negSucc 3198018907, Int.ofNat 46324095, Int.negSucc 311353201, Int.ofNat 588327769, Int.negSucc 97137559, Int.negSucc 722156992,
    Int.ofNat 1175005928, Int.negSucc 1382800404, Int.ofNat 1376367524, Int.negSucc 1281212291, Int.ofNat 976076070, Int.negSucc 326238560, Int.negSucc 413165865, Int.ofNat 1158744472,
    Int.negSucc 1561078770, Int.ofNat 1544756539, Int.negSucc 1139371404, Int.ofNat 302561358, Int.ofNat 606876592, Int.negSucc 1372665868, Int.ofNat 1658180365, Int.negSucc 1209261479,
    Int.ofNat 300386473, Int.ofNat 743802797, Int.negSucc 1419508845, Int.ofNat 1314224699, Int.negSucc 598130689, Int.negSucc 361409390, Int.ofNat 1065870883, Int.negSucc 1086688406,
    Int.ofNat 474568733, Int.ofNat 324374119, Int.negSucc 823905143, Int.ofNat 782073774, Int.negSucc 193449994, Int.negSucc 505591564, Int.ofNat 675802700, Int.negSucc 222678133,
    Int.negSucc 285809939, Int.ofNat 363340144, Int.negSucc 104319163, Int.negSucc 118197888, Int.ofNat 133821851, Int.negSucc 38245707, Int.negSucc 30852818, Int.ofNat 36388846,
    Int.negSucc 13498898, Int.negSucc 3391288, Int.ofNat 6797910, Int.negSucc 3762083, Int.ofNat 743580, Int.ofNat 458840, Int.negSucc 510969, Int.ofNat 266830,
    Int.negSucc 89844, Int.ofNat 17098, Int.ofNat 1258, Int.negSucc 2532, Int.ofNat 1174, Int.negSucc 352, Int.ofNat 71, Int.negSucc 6
],
  [
    Int.negSucc 173960930201, Int.ofNat 345430641171, Int.negSucc 338965884682, Int.ofNat 330589172735, Int.negSucc 319834494708, Int.ofNat 302496489174, Int.negSucc 271774663922, Int.ofNat 223336945382,
    Int.negSucc 159096454969, Int.ofNat 88749732976, Int.negSucc 25694314547, Int.negSucc 18390790375, Int.ofNat 39045869432, Int.negSucc 39623017095, Int.ofNat 28828078190, Int.negSucc 15620357525,
    Int.ofNat 5767136681, Int.negSucc 759976312, Int.negSucc 848914149, Int.ofNat 1038406618, Int.negSucc 1216481636, Int.ofNat 1497991732, Int.negSucc 1761569909, Int.ofNat 1682966994,
    Int.negSucc 1329433757, Int.ofNat 800406687, Int.negSucc 119772412, Int.negSucc 555963102, Int.ofNat 1265777057, Int.negSucc 1723519491, Int.ofNat 1846075989, Int.negSucc 1538559207,
    Int.ofNat 787028691, Int.ofNat 126313958, Int.negSucc 1079150088, Int.ofNat 1709594968, Int.negSucc 1791172643, Int.ofNat 1312804131, Int.negSucc 293121256, Int.negSucc 801140123,
    Int.ofNat 1539222384, Int.negSucc 1641167771, Int.ofNat 963375516, Int.ofNat 95477188, Int.negSucc 1002633753, Int.ofNat 1377441077, Int.negSucc 975111542, Int.ofNat 90048254,
    Int.ofNat 714984169, Int.negSucc 1019176784, Int.ofNat 666065754, Int.ofNat 73430050, Int.negSucc 682592491, Int.ofNat 677533585, Int.negSucc 125164302, Int.negSucc 378316915,
    Int.ofNat 398494596, Int.negSucc 85199527, Int.negSucc 157107509, Int.ofNat 158410411, Int.negSucc 38375714, Int.negSucc 43223193, Int.ofNat 46218636, Int.negSucc 15614110,
    Int.negSucc 5810253, Int.ofNat 9400562, Int.negSucc 4828652, Int.ofNat 669881, Int.ofNat 842275, Int.negSucc 773483, Int.ofNat 358885, Int.negSucc 92909,
    Int.negSucc 1940, Int.ofNat 16167, Int.negSucc 9930, Int.ofNat 3997, Int.negSucc 1228, Int.ofNat 296, Int.negSucc 54, Int.ofNat 5
],
  [
    Int.ofNat 46148404572, Int.negSucc 90406713132, Int.ofNat 84924643100, Int.negSucc 75918783134, Int.ofNat 63675640632, Int.negSucc 48409931181, Int.ofNat 31015728125, Int.negSucc 13053360641,
    Int.negSucc 3006807931, Int.ofNat 14718967897, Int.negSucc 20455355433, Int.ofNat 20274097532, Int.negSucc 15872358939, Int.ofNat 9743404308, Int.negSucc 4233464689, Int.ofNat 487011405,
    Int.ofNat 1312397422, Int.negSucc 1915245894, Int.ofNat 1902934429, Int.negSucc 1792331285, Int.ofNat 1559699611, Int.negSucc 1190658759, Int.ofNat 640200926, Int.ofNat 68055505,
    Int.negSucc 743650697, Int.ofNat 1391326348, Int.negSucc 1792270689, Int.ofNat 1962184936, Int.negSucc 1764610830, Int.ofNat 1189835421, Int.negSucc 377444174, Int.negSucc 603624091,
    Int.ofNat 1398681061, Int.negSucc 1873091561, Int.ofNat 1837159120, Int.negSucc 1219085142, Int.ofNat 275472973, Int.ofNat 814188588, Int.negSucc 1578910057, Int.ofNat 1718733731,
    Int.negSucc 1226807430, Int.ofNat 196230831, Int.ofNat 835762322, Int.negSucc 1404801015, Int.ofNat 1318984904, Int.negSucc 540640870, Int.negSucc 414030820, Int.ofNat 1034132669,
    Int.negSucc 1032329793, Int.ofNat 390355873, Int.ofNat 386052901, Int.negSucc 803776783, Int.ofNat 593372554, Int.ofNat 18916186, Int.negSucc 461612109, Int.ofNat 401807138,
    Int.negSucc 46793273, Int.negSucc 196220332, Int.ofNat 176119370, Int.negSucc 34041577, Int.negSucc 56584952, Int.ofNat 55724527, Int.negSucc 17319425, Int.negSucc 8563609,
    Int.ofNat 12266422, Int.negSucc 6026520, Int.ofNat 594247, Int.ofNat 1288098, Int.negSucc 1091090, Int.ofNat 476370, Int.negSucc 99992, Int.negSucc 24837,
    Int.ofNat 35216, Int.negSucc 19747, Int.ofNat 7871, Int.negSucc 2471, Int.ofNat 627, Int.negSucc 126, Int.ofNat 18, Int.negSucc 1
],
  [
    Int.negSucc 2343530774, Int.ofNat 4202234248, Int.negSucc 2856276989, Int.ofNat 758916863, Int.ofNat 1768535272, Int.negSucc 4426268902, Int.ofNat 6712491419, Int.negSucc 8248327644,
    Int.ofNat 8615172691, Int.negSucc 7799561486, Int.ofNat 5945164575, Int.negSucc 3644059628, Int.ofNat 1401541877, Int.ofNat 232057732, Int.negSucc 1145847645, Int.ofNat 1355936342,
    Int.negSucc 1140504278, Int.ofNat 699813192, Int.negSucc 172503013, Int.negSucc 361111650, Int.ofNat 925997150, Int.negSucc 1404653121, Int.ofNat 1807189005, Int.negSucc 1974785994,
    Int.ofNat 1919383929, Int.negSucc 1579267164, Int.ofNat 978632934, Int.negSucc 216932683, Int.negSucc 651471947, Int.ofNat 1384661120, Int.negSucc 1881753731, Int.ofNat 1955302228,
    Int.negSucc 1553957890, Int.ofNat 780475434, Int.ofNat 247724306, Int.negSucc 1176308670, Int.ofNat 1756179483, Int.negSucc 1771256854, Int.ofNat 1149580784, Int.negSucc 158278704,
    Int.negSucc 876660755, Int.ofNat 1519820426, Int.negSucc 1472320854, Int.ofNat 812974727, Int.ofNat 172344012, Int.negSucc 988434336, Int.ofNat 1213496814, Int.negSucc 796265653,
    Int.ofNat 4781688, Int.ofNat 666994648, Int.negSucc 821459118, Int.ofNat 422160091, Int.ofNat 188097214, Int.negSucc 517300212, Int.ofNat 365951645, Int.ofNat 9983077,
    Int.negSucc 231053794, Int.ofNat 182883154, Int.negSucc 23753664, Int.negSucc 70238482, Int.ofNat 63698062, Int.negSucc 18003528, Int.negSucc 11645034, Int.ofNat 15193610,
    Int.negSucc 7227150, Int.ofNat 489469, Int.ofNat 1782276, Int.negSucc 1449729, Int.ofNat 613991, Int.negSucc 110594, Int.negSucc 51075, Int.ofNat 58116,
    Int.negSucc 31942, Int.ofNat 12828, Int.negSucc 4110, Int.ofNat 1077, Int.negSucc 229, Int.ofNat 37, Int.negSucc 3, Int.negSucc 0
],
  [
    Int.negSucc 1436442505, Int.ofNat 2865432742, Int.negSucc 2953547893, Int.ofNat 2976227895, Int.negSucc 2999372233, Int.ofNat 2847052765, Int.negSucc 2584616726, Int.ofNat 2094792623,
    Int.negSucc 1506605230, Int.ofNat 826839940, Int.negSucc 239325901, Int.negSucc 183078046, Int.ofNat 347977241, Int.negSucc 242773985, Int.negSucc 43661202, Int.ofNat 488857712,
    Int.negSucc 919813901, Int.ofNat 1381253645, Int.negSucc 1703731045, Int.ofNat 1969567291, Int.negSucc 2027348051, Int.ofNat 1924114869, Int.negSucc 1597911964, Int.ofNat 1053109698,
    Int.negSucc 393066786, Int.negSucc 400688842, Int.ofNat 1091076628, Int.negSucc 1675678338, Int.ofNat 1939063208, Int.negSucc 1835452506, Int.ofNat 1384017277, Int.negSucc 562736089,
    Int.negSucc 325978552, Int.ofNat 1182849071, Int.negSucc 1702451839, Int.ofNat 1698164115, Int.negSucc 1249505004, Int.ofNat 330697750, Int.ofNat 620446020, Int.negSucc 1314133145,
    Int.ofNat 1538927786, Int.negSucc 1060723149, Int.ofNat 234690845, Int.ofNat 628029523, Int.negSucc 1197648325, Int.ofNat 1035094920, Int.negSucc 433650336, Int.negSucc 315739492,
    Int.ofNat 843483247, Int.negSucc 709967769, Int.ofNat 186613583, Int.ofNat 348511871, Int.negSucc 527419415, Int.ofNat 290362953, Int.ofNat 78793619, Int.negSucc 255887406,
    Int.ofNat 175762401, Int.negSucc 7123220, Int.negSucc 83114290, Int.ofNat 68935929, Int.negSucc 17104949, Int.negSucc 15014271, Int.ofNat 17944944, Int.negSucc 8272531,
    Int.ofNat 316625, Int.ofNat 2308236, Int.negSucc 1828916, Int.ofNat 762234, Int.negSucc 122819, Int.negSucc 80125, Int.ofNat 84259, Int.negSucc 46245,
    Int.ofNat 18798, Int.negSucc 6137, Int.ofNat 1649, Int.negSucc 363, Int.ofNat 62, Int.negSucc 7, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 936696661, Int.negSucc 1851347573, Int.ofNat 1828434321, Int.negSucc 1758226506, Int.ofNat 1686671208, Int.negSucc 1567271618, Int.ofNat 1460268457, Int.negSucc 1324365953,
    Int.ofNat 1237810545, Int.negSucc 1157436299, Int.ofNat 1160508926, Int.negSucc 1181110679, Int.ofNat 1268491083, Int.negSucc 1333885878, Int.ofNat 1399090807, Int.negSucc 1389954223,
    Int.ofNat 1315439399, Int.negSucc 1148794722, Int.ofNat 882480055, Int.negSucc 545869339, Int.ofNat 117021427, Int.ofNat 318545372, Int.negSucc 772276437, Int.ofNat 1130087313,
    Int.negSucc 1374084757, Int.ofNat 1428320443, Int.negSucc 1256919299, Int.ofNat 890922899, Int.negSucc 326706829, Int.negSucc 288307110, Int.ofNat 875788142, Int.negSucc 1274525007,
    Int.ofNat 1365109355, Int.negSucc 1136479699, Int.ofNat 576365858, Int.ofNat 126471237, Int.negSucc 786700815, Int.ofNat 1202168062, Int.negSucc 1178506477, Int.ofNat 761654120,
    Int.negSucc 70955551, Int.negSucc 631063255, Int.ofNat 1014233357, Int.negSucc 962604985, Int.ofNat 489817905, Int.ofNat 188546135, Int.negSucc 683782068, Int.ofNat 786355068,
    Int.negSucc 472876556, Int.negSucc 68513416, Int.ofNat 462875497, Int.negSucc 481002084, Int.ofNat 182996693, Int.ofNat 148632250, Int.negSucc 264892136, Int.ofNat 153754082,
    Int.ofNat 14758495, Int.negSucc 93776511, Int.ofNat 70423077, Int.negSucc 14260286, Int.negSucc 18554801, Int.ofNat 20266289, Int.negSucc 8998471, Int.ofNat 34470,
    Int.ofNat 2846525, Int.negSucc 2203251, Int.ofNat 908118, Int.negSucc 133482, Int.negSucc 111489, Int.ofNat 112739, Int.negSucc 62156, Int.ofNat 25599,
    Int.negSucc 8504, Int.ofNat 2335, Int.negSucc 528, Int.ofNat 95, Int.negSucc 12, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc4_p8 : List (List Int) := [
  [
    Int.negSucc 1048679392, Int.ofNat 2122391999, Int.negSucc 2082335149, Int.ofNat 2091413497, Int.negSucc 2036951283, Int.ofNat 2028522149, Int.negSucc 1960222032, Int.ofNat 1930022012,
    Int.negSucc 1843908893, Int.ofNat 1776278404, Int.negSucc 1652895098, Int.ofNat 1511660016, Int.negSucc 1313689705, Int.ofNat 1054530046, Int.negSucc 751835168, Int.ofNat 361845743,
    Int.ofNat 30173929, Int.negSucc 495655954, Int.ofNat 895382763, Int.negSucc 1302271478, Int.ofNat 1567257074, Int.negSucc 1729040604, Int.ofNat 1700993741, Int.negSucc 1467728021,
    Int.ofNat 1074826411, Int.negSucc 474393218, Int.negSucc 150973492, Int.ofNat 818718081, Int.negSucc 1317488035, Int.ofNat 1583849641, Int.negSucc 1559971373, Int.ofNat 1149297627,
    Int.negSucc 540208957, Int.negSucc 248829181, Int.ofNat 944072268, Int.negSucc 1340592395, Int.ofNat 1399214710, Int.negSucc 941929932, Int.ofNat 248811372, Int.ofNat 508927936,
    Int.negSucc 1095063625, Int.ofNat 1143504002, Int.negSucc 797901575, Int.ofNat 141341316, Int.ofNat 578074801, Int.negSucc 836284765, Int.ofNat 729661955, Int.negSucc 268082881,
    Int.negSucc 313142872, Int.ofNat 502336699, Int.negSucc 379602110, Int.ofNat 59903629, Int.ofNat 206245955, Int.negSucc 253807738, Int.ofNat 118359545, Int.ofNat 39313450,
    Int.negSucc 100596661, Int.ofNat 67525245, Int.negSucc 9425646, Int.negSucc 22045538, Int.ofNat 21910213, Int.negSucc 9261882, Int.negSucc 388515, Int.ofNat 3373938,
    Int.negSucc 2544599, Int.ofNat 1036656, Int.negSucc 138551, Int.negSucc 144687, Int.ofNat 142392, Int.negSucc 78956, Int.ofNat 32932, Int.negSucc 11117,
    Int.ofNat 3111, Int.negSucc 721, Int.ofNat 134, Int.negSucc 18, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 466769146, Int.negSucc 944493020, Int.ofNat 908315553, Int.negSucc 894035144, Int.ofNat 831084741, Int.negSucc 789631459, Int.ofNat 696837956, Int.negSucc 623765114,
    Int.ofNat 496760771, Int.negSucc 385537804, Int.ofNat 221222033, Int.negSucc 67915335, Int.negSucc 127590274, Int.ofNat 313418386, Int.negSucc 513257967, Int.ofNat 696910749,
    Int.negSucc 848059024, Int.ofNat 967965840, Int.negSucc 1001639243, Int.ofNat 985716318, Int.negSucc 848331870, Int.ofNat 653354775, Int.negSucc 354778654, Int.ofNat 20538815,
    Int.ofNat 326780304, Int.negSucc 647717097, Int.ofNat 849476746, Int.negSucc 944738391, Int.ofNat 840514879, Int.negSucc 595172123, Int.ofNat 222362039, Int.ofNat 213363768,
    Int.negSucc 565840518, Int.ofNat 807324680, Int.negSucc 805599195, Int.ofNat 579573664, Int.negSucc 209061925, Int.negSucc 258169610, Int.ofNat 583662169, Int.negSucc 709800841,
    Int.ofNat 584880140, Int.negSucc 193734589, Int.negSucc 208418367, Int.ofNat 511925134, Int.negSucc 591720882, Int.ofNat 321438658, Int.ofNat 30732383, Int.negSucc 336141898,
    Int.ofNat 454666551, Int.negSucc 239108871, Int.negSucc 57884583, Int.ofNat 239658584, Int.negSucc 221605449, Int.ofNat 73663735, Int.ofNat 62900777, Int.negSucc 102087422,
    Int.ofNat 60155406, Int.negSucc 2936908, Int.negSucc 25162857, Int.ofNat 22665305, Int.negSucc 8967347, Int.negSucc 962449, Int.ofNat 3862821, Int.negSucc 2824755,
    Int.ofNat 1132821, Int.negSucc 133864, Int.negSucc 179171, Int.ofNat 171866, Int.negSucc 95758, Int.ofNat 40403, Int.negSucc 13842, Int.ofNat 3942,
    Int.negSucc 933, Int.ofNat 178, Int.negSucc 25, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 357018473, Int.negSucc 737173442, Int.ofNat 735080006, Int.negSucc 777579302, Int.ofNat 793508908, Int.negSucc 848596978, Int.ofNat 874694966, Int.negSucc 929684501,
    Int.ofNat 952715519, Int.negSucc 988182066, Int.ofNat 989078007, Int.negSucc 979233900, Int.ofNat 934280330, Int.negSucc 851212137, Int.ofNat 737822320, Int.negSucc 562902431,
    Int.ofNat 372376840, Int.negSucc 115022997, Int.negSucc 129773836, Int.ofNat 413240997, Int.negSucc 644644017, Int.ofNat 848483022, Int.negSucc 962266740, Int.ofNat 966515183,
    Int.negSucc 868956942, Int.ofNat 619675358, Int.negSucc 308929482, Int.negSucc 93819888, Int.ofNat 463656650, Int.negSucc 761229718, Int.ofNat 924476324, Int.negSucc 861697626,
    Int.ofNat 642828546, Int.negSucc 234781694, Int.negSucc 215351123, Int.ofNat 588179300, Int.negSucc 821255283, Int.ofNat 746937481, Int.negSucc 472310951, Int.ofNat 37504897,
    Int.ofNat 417371345, Int.negSucc 639568230, Int.ofNat 641237365, Int.negSucc 373377377, Int.negSucc 61626565, Int.ofNat 348015172, Int.negSucc 485928313, Int.ofNat 362243925,
    Int.negSucc 51590845, Int.negSucc 149590673, Int.ofNat 241708392, Int.negSucc 171454822, Int.ofNat 25765421, Int.ofNat 81600270, Int.negSucc 97312752, Int.ofNat 48867114,
    Int.ofNat 4513972, Int.negSucc 27520524, Int.ofNat 22388863, Int.negSucc 8087849, Int.negSucc 1668030, Int.ofNat 4281480, Int.negSucc 3018404, Int.ofNat 1183730,
    Int.negSucc 115990, Int.negSucc 214199, Int.ofNat 199695, Int.negSucc 111579, Int.ofNat 47554, Int.negSucc 16511, Int.ofNat 4777, Int.negSucc 1152,
    Int.ofNat 226, Int.negSucc 33, Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 470552966, Int.ofNat 961834734, Int.negSucc 941465107, Int.ofNat 961334349, Int.negSucc 937248455, Int.ofNat 949486567, Int.negSucc 912842651, Int.ofNat 905282424,
    Int.negSucc 843689058, Int.ofNat 800111182, Int.negSucc 700446975, Int.ofNat 604471482, Int.negSucc 458424044, Int.ofNat 301370431, Int.negSucc 114038402, Int.negSucc 93364076,
    Int.ofNat 294049600, Int.negSucc 510233984, Int.ofNat 669675055, Int.negSucc 820860083, Int.ofNat 869230069, Int.negSucc 871143511, Int.ofNat 757132443, Int.negSucc 565885426,
    Int.ofNat 305294681, Int.ofNat 21269043, Int.negSucc 314374290, Int.ofNat 598448989, Int.negSucc 745754129, Int.ofNat 776504074, Int.negSucc 654231626, Int.ofNat 372388082,
    Int.negSucc 49286808, Int.negSucc 320639714, Int.ofNat 573620460, Int.negSucc 661773959, Int.ofNat 588762436, Int.negSucc 284775636, Int.negSucc 49886788, Int.ofNat 371719269,
    Int.negSucc 565050252, Int.ofNat 474192158, Int.negSucc 257787248, Int.negSucc 66567122, Int.ofNat 364531219, Int.negSucc 375056328, Int.ofNat 267465745, Int.negSucc 27860851,
    Int.negSucc 220535049, Int.ofNat 212355609, Int.negSucc 110489126, Int.negSucc 18407044, Int.ofNat 92157407, Int.negSucc 86240655, Int.ofNat 34831024, Int.ofNat 11989779,
    Int.negSucc 28742278, Int.ofNat 21037363, Int.negSucc 6675014, Int.negSucc 2454806, Int.ofNat 4596317, Int.negSucc 3106095, Int.ofNat 1180663, Int.negSucc 83041,
    Int.negSucc 248718, Int.ofNat 224397, Int.negSucc 125427, Int.ofNat 53906, Int.negSucc 18944, Int.ofNat 5561, Int.negSucc 1364, Int.ofNat 273,
    Int.negSucc 41, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 26001176, Int.negSucc 45762595, Int.ofNat 41523542, Int.negSucc 25003522, Int.ofNat 9818489, Int.ofNat 16843236, Int.negSucc 43276208, Int.ofNat 79173906,
    Int.negSucc 115903326, Int.ofNat 157994127, Int.negSucc 201167092, Int.ofNat 242657326, Int.negSucc 283759136, Int.ofNat 313053229, Int.negSucc 338174664, Int.ofNat 339913136,
    Int.negSucc 331988942, Int.ofNat 292071307, Int.negSucc 238069790, Int.ofNat 153408579, Int.negSucc 56278381, Int.negSucc 53818525, Int.ofNat 164011470, Int.negSucc 253954970,
    Int.ofNat 321892202, Int.negSucc 335873217, Int.ofNat 308312999, Int.negSucc 220091449, Int.ofNat 94445311, Int.ofNat 51122654, Int.negSucc 194244350, Int.ofNat 286535829,
    Int.negSucc 322584002, Int.ofNat 270182383, Int.negSucc 149280681, Int.negSucc 8501276, Int.ofNat 170781072, Int.negSucc 265336145, Int.ofNat 279534180, Int.negSucc 194302546,
    Int.ofNat 38117413, Int.ofNat 117119096, Int.negSucc 226997688, Int.ofNat 236519922, Int.negSucc 141918699, Int.ofNat 5706712, Int.ofNat 127712054, Int.negSucc 182051135,
    Int.ofNat 139005649, Int.negSucc 48289596, Int.negSucc 52624632, Int.ofNat 92816054, Int.negSucc 69903363, Int.ofNat 19674333, Int.ofNat 18485638, Int.negSucc 28549434,
    Int.ofNat 18686653, Int.negSucc 4855839, Int.negSucc 3246828, Int.ofNat 4775825, Int.negSucc 3076865, Int.ofNat 1120556, Int.negSucc 35255, Int.negSucc 281301,
    Int.ofNat 244577, Int.negSucc 136400, Int.ofNat 59015, Int.negSucc 20962, Int.ofNat 6235, Int.negSucc 1553, Int.ofNat 317, Int.negSucc 49,
    Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 270568244, Int.negSucc 559228865, Int.ofNat 547125504, Int.negSucc 570490042, Int.ofNat 562109644, Int.negSucc 586727995, Int.ofNat 576898756, Int.negSucc 594998824,
    Int.ofNat 575769641, Int.negSucc 575796022, Int.ofNat 537264562, Int.negSucc 505297898, Int.ofNat 438032810, Int.negSucc 361942268, Int.ofNat 261718217, Int.negSucc 138807316,
    Int.ofNat 13291339, Int.ofNat 139910259, Int.negSucc 265226023, Int.ofNat 406378316, Int.negSucc 488712685, Int.ofNat 555878574, Int.negSucc 549036941, Int.ofNat 488653120,
    Int.negSucc 372119579, Int.ofNat 185059973, Int.ofNat 3694744, Int.negSucc 227340152, Int.ofNat 386374029, Int.negSucc 493673859, Int.ofNat 506235204, Int.negSucc 394185132,
    Int.ofNat 227965671, Int.ofNat 25586083, Int.negSucc 245819199, Int.ofNat 395419398, Int.negSucc 455014631, Int.ofNat 330689788, Int.negSucc 148057704, Int.negSucc 96342572,
    Int.ofNat 308821174, Int.negSucc 347783097, Int.ofNat 296674109, Int.negSucc 112119233, Int.negSucc 122907211, Int.ofNat 204014030, Int.negSucc 233772904, Int.ofNat 132465860,
    Int.ofNat 36625775, Int.negSucc 72791598, Int.ofNat 83778191, Int.negSucc 50282816, Int.ofNat 5201873, Int.ofNat 23132570, Int.negSucc 26838360, Int.ofNat 15533976,
    Int.negSucc 2815366, Int.negSucc 3954902, Int.ofNat 4795805, Int.negSucc 2930086, Int.ofNat 1006687, Int.ofNat 24799, Int.negSucc 310187, Int.ofNat 259040,
    Int.negSucc 143777, Int.ofNat 62517, Int.negSucc 22416, Int.ofNat 6749, Int.negSucc 1705, Int.ofNat 354, Int.negSucc 56, Int.ofNat 5,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 175845641, Int.ofNat 358565803, Int.negSucc 350153457, Int.ofNat 355179331, Int.negSucc 343624769, Int.ofNat 344501156, Int.negSucc 326529003, Int.ofNat 319112010,
    Int.negSucc 290376042, Int.ofNat 269343387, Int.negSucc 225732505, Int.ofNat 186219849, Int.negSucc 126180116, Int.ofNat 66731948, Int.ofNat 5535375, Int.negSucc 79016691,
    Int.ofNat 150652190, Int.negSucc 221668985, Int.ofNat 271121733, Int.negSucc 313509696, Int.ofNat 316662695, Int.negSucc 303690256, Int.ofNat 247481749, Int.negSucc 169838074,
    Int.ofNat 68556190, Int.ofNat 46840741, Int.negSucc 145657582, Int.ofNat 234545475, Int.negSucc 269546885, Int.ofNat 264816668, Int.negSucc 205433962, Int.ofNat 98889812,
    Int.ofNat 15270068, Int.negSucc 137421125, Int.ofNat 210116279, Int.negSucc 225298957, Int.ofNat 185201034, Int.negSucc 71733282, Int.negSucc 40925906, Int.ofNat 143265788,
    Int.negSucc 195086057, Int.ofNat 148302838, Int.negSucc 68625422, Int.negSucc 42563928, Int.ofNat 135836250, Int.negSucc 122534938, Int.ofNat 79543081, Int.ofNat 4392439,
    Int.negSucc 84141558, Int.ofNat 67138663, Int.negSucc 29930028, Int.negSucc 6941358, Int.ofNat 25375723, Int.negSucc 23723447, Int.ofNat 11877249, Int.negSucc 767935,
    Int.negSucc 4492805, Int.ofNat 4644626, Int.negSucc 2676115, Int.ofNat 848374, Int.ofNat 92477, Int.negSucc 333435, Int.ofNat 266901, Int.negSucc 147095,
    Int.ofNat 64174, Int.negSucc 23199, Int.ofNat 7062, Int.negSucc 1808, Int.ofNat 381, Int.negSucc 61, Int.ofNat 5, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 44991029, Int.ofNat 97261972, Int.negSucc 93634757, Int.ofNat 104419508, Int.negSucc 104088199, Int.ofNat 117577543, Int.negSucc 119627217, Int.ofNat 134043316,
    Int.negSucc 136796874, Int.ofNat 149007888, Int.negSucc 149811837, Int.ofNat 155193477, Int.negSucc 150460912, Int.ofNat 143482292, Int.negSucc 129385927, Int.ofNat 105487526,
    Int.negSucc 79675713, Int.ofNat 38654527, Int.negSucc 2944944, Int.negSucc 47098183, Int.ofNat 84125918, Int.negSucc 125155150, Int.ofNat 148172693, Int.negSucc 157238298,
    Int.ofNat 149904631, Int.negSucc 113262670, Int.ofNat 70402500, Int.negSucc 1224529, Int.negSucc 58665483, Int.ofNat 115785093, Int.negSucc 151783081, Int.ofNat 147573272,
    Int.negSucc 123606221, Int.ofNat 54602097, Int.ofNat 18277466, Int.negSucc 86583652, Int.ofNat 139015642, Int.negSucc 130113075, Int.ofNat 97812883, Int.negSucc 23626265,
    Int.negSucc 59062353, Int.ofNat 99498332, Int.negSucc 118216235, Int.ofNat 80428701, Int.negSucc 8124599, Int.negSucc 33066877, Int.ofNat 75096182, Int.negSucc 69072422,
    Int.ofNat 26864060, Int.negSucc 11420492, Int.negSucc 15580680, Int.ofNat 25080673, Int.negSucc 19530372, Int.ofNat 8072945, Int.ofNat 1077534, Int.negSucc 4793695,
    Int.ofNat 4327038, Int.negSucc 2335465, Int.ofNat 659729, Int.ofNat 161711, Int.negSucc 349170, Int.ofNat 267683, Int.negSucc 146194, Int.ofNat 63898,
    Int.negSucc 23261, Int.ofNat 7153, Int.negSucc 1854, Int.ofNat 396, Int.negSucc 65, Int.ofNat 6, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_ccc4_p9 : List (List Int) := [
  [
    Int.ofNat 130855413, Int.negSucc 271459307, Int.ofNat 263344134, Int.negSucc 274490149, Int.ofNat 266816254, Int.negSucc 277539177, Int.ofNat 267802944, Int.negSucc 274542302,
    Int.ofNat 259145446, Int.negSucc 256699930, Int.ofNat 231558214, Int.negSucc 213895644, Int.ofNat 175787459, Int.negSucc 138102879, Int.ofNat 86929225, Int.negSucc 29183330,
    Int.negSucc 29284133, Int.ofNat 98132493, Int.negSucc 150490973, Int.ofNat 210133895, Int.negSucc 237103608, Int.ofNat 259686665, Int.negSucc 243723086, Int.ofNat 207347517,
    Int.negSucc 145448109, Int.ofNat 54791899, Int.ofNat 30191567, Int.negSucc 130189371, Int.ofNat 191800509, Int.negSucc 231323635, Int.ofNat 224443991, Int.negSucc 162332169,
    Int.ofNat 82929806, Int.ofNat 36005412, Int.negSucc 128582339, Int.ofNat 187630830, Int.negSucc 205243447, Int.ofNat 135115570, Int.negSucc 51335888, Int.negSucc 60684446,
    Int.ofNat 150795381, Int.negSucc 153664540, Int.ofNat 126490555, Int.negSucc 37328890, Int.negSucc 67359106, Int.ofNat 86857786, Int.negSucc 97879273, Int.ofNat 48971332,
    Int.ofNat 24275848, Int.negSucc 20211865, Int.ofNat 22540629, Int.negSucc 14739167, Int.ofNat 4480327, Int.ofNat 2551021, Int.negSucc 4822786, Int.ofNat 3865309,
    Int.negSucc 1936468, Int.ofNat 457668, Int.ofNat 225950, Int.negSucc 355889, Int.ofNat 261383, Int.negSucc 141236, Int.ofNat 61758, Int.negSucc 22615,
    Int.ofNat 7018, Int.negSucc 1840, Int.ofNat 399, Int.negSucc 67, Int.ofNat 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 71933863, Int.ofNat 147213482, Int.negSucc 143448713, Int.ofNat 146276585, Int.negSucc 141415531, Int.ofNat 142809916, Int.negSucc 135498748, Int.ofNat 133764925,
    Int.negSucc 122208347, Int.ofNat 115107140, Int.negSucc 97580814, Int.ofNat 82948955, Int.negSucc 58716336, Int.ofNat 35629481, Int.negSucc 6214292, Int.negSucc 23396049,
    Int.ofNat 53033078, Int.negSucc 82941569, Int.ofNat 104320578, Int.negSucc 124099597, Int.ofNat 127516927, Int.negSucc 125825406, Int.ofNat 105578013, Int.negSucc 77194520,
    Int.ofNat 37965571, Int.ofNat 8220781, Int.negSucc 48691728, Int.ofNat 87867531, Int.negSucc 105507062, Int.ofNat 109105792, Int.negSucc 89975174, Int.ofNat 50433031,
    Int.negSucc 6499657, Int.negSucc 45105907, Int.ofNat 78202164, Int.negSucc 90647827, Int.ofNat 81544889, Int.negSucc 39043079, Int.negSucc 4124802, Int.ofNat 49059754,
    Int.negSucc 76388175, Int.ofNat 62846265, Int.negSucc 37421981, Int.negSucc 6662032, Int.ofNat 47688519, Int.negSucc 44939801, Int.ofNat 35841577, Int.negSucc 5826423,
    Int.negSucc 26310729, Int.ofNat 18385858, Int.negSucc 9891786, Int.ofNat 1404423, Int.ofNat 3546484, Int.negSucc 4583302, Int.ofNat 3297104, Int.negSucc 1511717,
    Int.ofNat 259526, Int.ofNat 279194, Int.negSucc 352733, Int.ofNat 248490, Int.negSucc 132678, Int.ofNat 57970, Int.negSucc 21331, Int.ofNat 6674,
    Int.negSucc 1768, Int.ofNat 388, Int.negSucc 66, Int.ofNat 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 13536818, Int.ofNat 29906562, Int.negSucc 27967408, Int.ofNat 31670563, Int.negSucc 30497052, Int.ofNat 34841998, Int.negSucc 34156847, Int.ofNat 38612259,
    Int.negSucc 37957050, Int.ofNat 41584138, Int.negSucc 40292144, Int.ofNat 41721724, Int.negSucc 38963323, Int.ofNat 36600621, Int.negSucc 31591458, Int.ofNat 24212236,
    Int.negSucc 16654360, Int.ofNat 4435221, Int.ofNat 4857420, Int.negSucc 19199487, Int.ofNat 27793509, Int.negSucc 38663781, Int.ofNat 42727790, Int.negSucc 43422295,
    Int.ofNat 39348439, Int.negSucc 26528486, Int.ofNat 13949034, Int.ofNat 7159290, Int.negSucc 22617770, Int.ofNat 37697118, Int.negSucc 45335918, Int.ofNat 40367820,
    Int.negSucc 31736759, Int.ofNat 8695877, Int.ofNat 11803830, Int.negSucc 30231348, Int.ofNat 43286037, Int.negSucc 35509937, Int.ofNat 24528097, Int.negSucc 520223,
    Int.negSucc 23119408, Int.ofNat 30680480, Int.negSucc 34207097, Int.ofNat 19796650, Int.ofNat 2420611, Int.negSucc 10065565, Int.ofNat 21247898, Int.negSucc 17238743,
    Int.ofNat 4441760, Int.negSucc 5489187, Int.negSucc 948969, Int.ofNat 4033438, Int.negSucc 4114539, Int.ofNat 2670353, Int.negSucc 1093874, Int.ofNat 80735,
    Int.ofNat 316890, Int.negSucc 339675, Int.ofNat 229949, Int.negSucc 121218, Int.ofNat 52866, Int.negSucc 19529, Int.ofNat 6155, Int.negSucc 1647,
    Int.ofNat 365, Int.negSucc 63, Int.ofNat 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 49410036, Int.negSucc 103273930, Int.ofNat 99266600, Int.negSucc 104112268, Int.ofNat 100071015, Int.negSucc 104648265, Int.ofNat 99620798, Int.negSucc 102600424,
    Int.ofNat 95273376, Int.negSucc 94694126, Int.ofNat 83657010, Int.negSucc 77235468, Int.ofNat 61514584, Int.negSucc 47432637, Int.ofNat 27330920, Int.negSucc 5591266,
    Int.negSucc 16362628, Int.ofNat 42309591, Int.negSucc 60878514, Int.ofNat 83220212, Int.negSucc 91347132, Int.ofNat 99356088, Int.negSucc 91151984, Int.ofNat 76397886,
    Int.negSucc 51760065, Int.ofNat 16152287, Int.ofNat 15584517, Int.negSucc 54360825, Int.ofNat 75945157, Int.negSucc 90395731, Int.ofNat 86065149, Int.negSucc 60170313,
    Int.ofNat 29596092, Int.ofNat 18077576, Int.negSucc 52553186, Int.ofNat 74635730, Int.negSucc 80718179, Int.ofNat 50254362, Int.negSucc 18272724, Int.negSucc 26757035,
    Int.ofNat 61335096, Int.negSucc 59399114, Int.ofNat 49255612, Int.negSucc 12812194, Int.negSucc 27984438, Int.ofNat 31163844, Int.negSucc 36624372, Int.ofNat 17138575,
    Int.ofNat 10378892, Int.negSucc 2496195, Int.ofNat 4053320, Int.negSucc 3482860, Int.ofNat 2036214, Int.negSucc 711595, Int.negSucc 67052, Int.ofNat 336542,
    Int.negSucc 317582, Int.ofNat 207071, Int.negSucc 107713, Int.ofNat 46849, Int.negSucc 17360, Int.ofNat 5508, Int.negSucc 1487, Int.ofNat 333,
    Int.negSucc 58, Int.ofNat 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 38257211, Int.ofNat 79315052, Int.negSucc 76514059, Int.ofNat 79280482, Int.negSucc 76102005, Int.ofNat 78348978, Int.negSucc 74061806, Int.ofNat 74838119,
    Int.negSucc 68471875, Int.ofNat 66437987, Int.negSucc 57032841, Int.ofNat 50745790, Int.negSucc 37810201, Int.ofNat 26334729, Int.negSucc 10501724, Int.negSucc 5641699,
    Int.ofNat 21967844, Int.negSucc 39798032, Int.ofNat 52295955, Int.negSucc 66040305, Int.ofNat 69494781, Int.negSucc 72006000, Int.ofNat 62870303, Int.negSucc 49486847,
    Int.ofNat 29266397, Int.negSucc 3053568, Int.negSucc 19785651, Int.ofNat 45372268, Int.negSucc 57950651, Int.ofNat 64512890, Int.negSucc 57442322, Int.ofNat 36551611,
    Int.negSucc 13101788, Int.negSucc 19663567, Int.ofNat 41645055, Int.negSucc 53634446, Int.ofNat 53694859, Int.negSucc 29827414, Int.ofNat 6190498, Int.ofNat 23891554,
    Int.negSucc 44785121, Int.ofNat 39829695, Int.negSucc 29625628, Int.ofNat 3242389, Int.ofNat 23683927, Int.negSucc 22984707, Int.ofNat 23557755, Int.negSucc 8038472,
    Int.negSucc 10856397, Int.ofNat 3702753, Int.negSucc 2768208, Int.ofNat 1441695, Int.negSucc 386321, Int.negSucc 177065, Int.ofNat 337920, Int.negSucc 288111,
    Int.ofNat 181392, Int.negSucc 93085, Int.ofNat 40349, Int.negSucc 14986, Int.ofNat 4783, Int.negSucc 1301, Int.ofNat 295, Int.negSucc 52,
    Int.ofNat 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 13157250, Int.negSucc 26939404, Int.ofNat 26170657, Int.negSucc 26642750, Int.ofNat 25599527, Int.negSucc 25763325, Int.ofNat 24197283, Int.negSucc 23761546,
    Int.ofNat 21357454, Int.negSucc 19943568, Int.ofNat 16423218, Int.negSucc 13682121, Int.ofNat 8979406, Int.negSucc 4799826, Int.negSucc 711478, Int.ofNat 5926273,
    Int.negSucc 11246034, Int.ofNat 16350165, Int.negSucc 19893316, Int.ofNat 23052580, Int.negSucc 23133657, Int.ofNat 22433877, Int.negSucc 18242540, Int.ofNat 12913969,
    Int.negSucc 5592635, Int.negSucc 2656609, Int.ofNat 9731874, Int.negSucc 16490318, Int.ofNat 19130015, Int.negSucc 19458574, Int.ofNat 15602857, Int.negSucc 8337680,
    Int.ofNat 513500, Int.ofNat 8691733, Int.negSucc 14218459, Int.ofNat 16197800, Int.negSucc 14359611, Int.ofNat 6430332, Int.ofNat 1044898, Int.negSucc 9082884,
    Int.ofNat 13711975, Int.negSucc 10794791, Int.ofNat 6448645, Int.ofNat 1522525, Int.negSucc 8609976, Int.ofNat 7244061, Int.negSucc 5965502, Int.ofNat 657531,
    Int.ofNat 4668340, Int.negSucc 2049567, Int.ofNat 923514, Int.negSucc 130460, Int.negSucc 247635, Int.ofNat 322866, Int.negSucc 253492, Int.ofNat 154511,
    Int.negSucc 78225, Int.ofNat 33774, Int.negSucc 12565, Int.ofNat 4031, Int.negSucc 1105, Int.ofNat 252, Int.negSucc 45, Int.ofNat 4,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3873517, Int.negSucc 8361957, Int.ofNat 7846031, Int.negSucc 8557184, Int.ofNat 8100259, Int.negSucc 8851560, Int.ofNat 8376384, Int.negSucc 9044037,
    Int.ofNat 8441162, Int.negSucc 8824327, Int.ofNat 7965992, Int.negSucc 7801116, Int.ofNat 6575917, Int.negSucc 5601446, Int.ofNat 3978625, Int.negSucc 2072480,
    Int.ofNat 189455, Int.ofNat 2432729, Int.negSucc 4197405, Int.ofNat 6813291, Int.negSucc 7858042, Int.ofNat 9289327, Int.negSucc 8987804, Int.ofNat 8088328,
    Int.negSucc 6189440, Int.ofNat 2776166, Int.ofNat 151485, Int.negSucc 4458769, Int.ofNat 6916895, Int.negSucc 9037406, Int.ofNat 9246434, Int.negSucc 6922169,
    Int.ofNat 4240028, Int.ofNat 992519, Int.negSucc 4794364, Int.ofNat 7659302, Int.negSucc 9008960, Int.ofNat 5946260, Int.negSucc 2921244, Int.negSucc 2230818,
    Int.ofNat 6391227, Int.negSucc 6534144, Int.ofNat 6064196, Int.negSucc 2188201, Int.negSucc 2399107, Int.ofNat 2863485, Int.negSucc 4111000, Int.ofNat 2320439,
    Int.ofNat 583822, Int.ofNat 504384, Int.ofNat 52814, Int.negSucc 281592, Int.ofNat 294783, Int.negSucc 216221, Int.ofNat 127928, Int.negSucc 63912,
    Int.ofNat 27474, Int.negSucc 10233, Int.ofNat 3298, Int.negSucc 910, Int.ofNat 209, Int.negSucc 37, Int.ofNat 4, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9204194, Int.ofNat 19292018, Int.negSucc 18433591, Int.ofNat 19337932, Int.negSucc 18410208, Int.ofNat 19218304, Int.negSucc 18043137, Int.ofNat 18516129,
    Int.negSucc 16859237, Int.ofNat 16647663, Int.negSucc 14277057, Int.ofNat 12983562, Int.negSucc 9777159, Int.ofNat 7105690, Int.negSucc 3207446, Int.negSucc 789020,
    Int.ofNat 4811626, Int.negSucc 9445072, Int.ofNat 12557279, Int.negSucc 16364290, Int.ofNat 17294958, Int.negSucc 18339329, Int.ofNat 16184637, Int.negSucc 13040659,
    Int.ofNat 8088722, Int.negSucc 1301939, Int.negSucc 4452026, Int.ofNat 11451585, Int.negSucc 14826461, Int.ofNat 16966135, Int.negSucc 15452753, Int.ofNat 10057197,
    Int.negSucc 4164565, Int.negSucc 4845447, Int.ofNat 10779643, Int.negSucc 14340160, Int.ofNat 14811328, Int.negSucc 8341849, Int.ofNat 2273705, Int.ofNat 6180863,
    Int.negSucc 12119855, Int.ofNat 10872954, Int.negSucc 8579901, Int.ofNat 1356540, Int.ofNat 6071131, Int.negSucc 5737774, Int.ofNat 6450116, Int.negSucc 2419546,
    Int.negSucc 2603948, Int.ofNat 168320, Int.negSucc 285062, Int.ofNat 257938, Int.negSucc 178739, Int.ofNat 102914, Int.negSucc 50757, Int.ofNat 21719,
    Int.negSucc 8094, Int.ofNat 2619, Int.negSucc 728, Int.ofNat 169, Int.negSucc 30, Int.ofNat 3, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_HH_ccc4_M : List (List Int) := st_HH_ccc4_p0 ++ st_HH_ccc4_p1 ++ st_HH_ccc4_p2 ++ st_HH_ccc4_p3 ++ st_HH_ccc4_p4 ++ st_HH_ccc4_p5 ++ st_HH_ccc4_p6 ++ st_HH_ccc4_p7 ++ st_HH_ccc4_p8 ++ st_HH_ccc4_p9
def st_HH_ccc4 : List (List Int) × Nat := (st_HH_ccc4_M, 1249640763456948937)
private def c2_HH_4_r0_e0_p0 : List (List Int) := [
  [
    Int.negSucc 6727182857169321648, Int.ofNat 12716862883251543487, Int.negSucc 10691740810690652710, Int.ofNat 7875092660429805056, Int.negSucc 4901821775955878592, Int.ofNat 2342922876390124231, Int.negSucc 549607511829014625, Int.negSucc 403591135693934121,
    Int.ofNat 672042092723787817, Int.negSucc 528714265231662738, Int.ofNat 243374734068328589, Int.negSucc 636499534256338, Int.negSucc 123928052968931815, Int.ofNat 139731318419124349, Int.negSucc 95923047282741647, Int.ofNat 41297441181410606,
    Int.negSucc 3612678937303892, Int.negSucc 11656748576927937, Int.ofNat 11846720208134283, Int.negSucc 6634309164072676, Int.ofNat 2135315848634635, Int.negSucc 87112946765769, Int.negSucc 252527718756690, Int.ofNat 53988821854092,
    Int.ofNat 66356815395366, Int.negSucc 39205857201325, Int.negSucc 13026595617360, Int.ofNat 22876723693809, Int.negSucc 4961935060245, Int.negSucc 7177622397042, Int.ofNat 4927527883103, Int.ofNat 766843780227,
    Int.negSucc 1860615446843, Int.negSucc 1160922420448, Int.ofNat 2425005731743, Int.negSucc 844765761019, Int.negSucc 1751198757545, Int.ofNat 2806848989098, Int.negSucc 1391458698087, Int.negSucc 395940739220,
    Int.ofNat 2048235671942, Int.negSucc 1778029101642, Int.ofNat 641424587279, Int.ofNat 893165349805, Int.negSucc 1818573255806, Int.ofNat 852929372239, Int.ofNat 374842384820, Int.negSucc 1487049946687,
    Int.ofNat 952511287395, Int.ofNat 987334526866, Int.negSucc 1142297360078, Int.ofNat 338910824945, Int.ofNat 1400770540118, Int.negSucc 1334719027300, Int.negSucc 1244145293250, Int.ofNat 1714378502465,
    Int.ofNat 193694603178, Int.negSucc 1749819877720, Int.ofNat 1167632842793, Int.ofNat 2126793658487, Int.negSucc 1307184333195, Int.negSucc 2312910564249, Int.ofNat 469094747310, Int.ofNat 2300859516397,
    Int.ofNat 972175409469, Int.negSucc 1448603356548, Int.negSucc 1749955543820, Int.ofNat 263604441587, Int.ofNat 1877546328104, Int.ofNat 1739474464154, Int.ofNat 574898233610, Int.negSucc 611583773316,
    Int.negSucc 1125519090503, Int.negSucc 1037211163696, Int.negSucc 719703049128, Int.negSucc 396802172816, Int.negSucc 188964266575, Int.negSucc 76589690052, Int.negSucc 27741084386, Int.negSucc 8800172767
],
  [
    Int.ofNat 11239908295679737687, Int.negSucc 21192197349885684407, Int.ofNat 17664491610155907593, Int.negSucc 12782148179013189342, Int.ofNat 7672841618804574447, Int.negSucc 3340586124942823341, Int.ofNat 387466319775984122, Int.ofNat 1082927799811161007,
    Int.negSucc 1373947520914457815, Int.ofNat 987992358614976931, Int.negSucc 407497054867542055, Int.negSucc 49463309683552533, Int.ofNat 265970000910228274, Int.negSucc 276523809125322326, Int.ofNat 181365988441109925, Int.negSucc 73320248871233709,
    Int.ofNat 2197432456153446, Int.ofNat 24719172902634238, Int.negSucc 23288898066756764, Int.ofNat 12498849440119573, Int.negSucc 3769485054825782, Int.negSucc 5981542765747, Int.ofNat 522858601174035, Int.negSucc 91765551185385,
    Int.negSucc 136244010630283, Int.ofNat 75500962850568, Int.ofNat 25302948050874, Int.negSucc 38427128505351, Int.ofNat 1530823526207, Int.ofNat 19558642144923, Int.negSucc 10648066533080, Int.negSucc 5532622662031,
    Int.ofNat 9656444746894, Int.negSucc 4714068389912, Int.negSucc 1032331703573, Int.ofNat 2093124405370, Int.negSucc 1583656920157, Int.ofNat 1761868780464, Int.negSucc 1461478359974, Int.ofNat 742230515165,
    Int.ofNat 2248694324081, Int.negSucc 2910236725012, Int.ofNat 1569280053862, Int.ofNat 1564937195776, Int.negSucc 3999312325194, Int.ofNat 1912556280184, Int.ofNat 1422918930735, Int.negSucc 4148929537687,
    Int.ofNat 2688928837740, Int.ofNat 2398028610804, Int.negSucc 3863371481183, Int.ofNat 2052900727623, Int.ofNat 2919230099555, Int.negSucc 4061665738728, Int.negSucc 1110470531964, Int.ofNat 3159248458963,
    Int.negSucc 604515300674, Int.negSucc 2188193401571, Int.ofNat 1993448088670, Int.ofNat 3416025307122, Int.negSucc 1663056185021, Int.negSucc 4765225917564, Int.ofNat 384215514197, Int.ofNat 5155807141741,
    Int.ofNat 1878857668238, Int.negSucc 3229733145084, Int.negSucc 3216000089069, Int.ofNat 506091851828, Int.ofNat 3660079316300, Int.ofNat 3590664086014, Int.ofNat 1070354859599, Int.negSucc 1229533624572,
    Int.negSucc 2233203378343, Int.negSucc 2094394076197, Int.negSucc 1419719157610, Int.negSucc 798034227029, Int.negSucc 372429147789, Int.negSucc 153362037812, Int.negSucc 54668904497, Int.negSucc 17542688702
],
  [
    Int.negSucc 5534676037249963558, Int.ofNat 10277825996799970239, Int.negSucc 8131662227687071924, Int.ofNat 5229139303468871937, Int.negSucc 2316777632856733772, Int.ofNat 30809927518066747, Int.ofNat 1290794288621318318, Int.negSucc 1659486112885938064,
    Int.ofNat 1351631107532961769, Int.negSucc 747402347196131035, Int.ofNat 173642781337470006, Int.ofNat 187957881443311093, Int.negSucc 309094158837055377, Int.ofNat 262138172506662773, Int.negSucc 148755032066654386, Int.ofNat 46397692452101982,
    Int.ofNat 11648843566918026, Int.negSucc 28130641820720390, Int.ofNat 21777577874560797, Int.negSucc 10191690183784233, Int.ofNat 2365428977250048, Int.ofNat 461982413458094, Int.negSucc 525681417244243, Int.ofNat 22935283190239,
    Int.ofNat 154418730215014, Int.negSucc 59137284827140, Int.negSucc 39592473715572, Int.ofNat 43395167011190, Int.negSucc 3635290353268, Int.negSucc 15877200173577, Int.ofNat 7652673700592, Int.ofNat 3281600761095,
    Int.negSucc 3549585864137, Int.negSucc 3229384091142, Int.ofNat 5231837118538, Int.negSucc 1482395563597, Int.negSucc 3723668091481, Int.ofNat 5600856816073, Int.negSucc 2668014687594, Int.negSucc 778010795670,
    Int.ofNat 3982952399997, Int.negSucc 3520575431848, Int.ofNat 1368752958813, Int.ofNat 1641744907240, Int.negSucc 3619516736067, Int.ofNat 1849361660713, Int.ofNat 587880139251, Int.negSucc 2944808786802,
    Int.ofNat 2074713144580, Int.ofNat 1792730618163, Int.negSucc 2272462887406, Int.ofNat 844077872657, Int.ofNat 2630735825848, Int.negSucc 2721694084718, Int.negSucc 2333778858059, Int.ofNat 3394870289834,
    Int.ofNat 320130510630, Int.negSucc 3442656416854, Int.ofNat 2394838277740, Int.ofNat 4213530127222, Int.negSucc 2739086899789, Int.negSucc 4616936124605, Int.ofNat 1109391526191, Int.ofNat 4633197175394,
    Int.ofNat 1799473399755, Int.negSucc 2970213691682, Int.negSucc 3438589354345, Int.ofNat 624181346859, Int.ofNat 3802407427139, Int.ofNat 3441642367085, Int.ofNat 1079249625132, Int.negSucc 1268326445612,
    Int.negSucc 2263239099374, Int.negSucc 2063253336177, Int.negSucc 1421677696680, Int.negSucc 779829646238, Int.negSucc 369390119822, Int.negSucc 149113482413, Int.negSucc 53737814110, Int.negSucc 16980689673
],
  [
    Int.negSucc 1310074613021459545, Int.ofNat 2776771960255997900, Int.negSucc 3160357823534973354, Int.ofNat 3553782433207886986, Int.negSucc 3712771332213552857, Int.ofNat 3478992853206189629, Int.negSucc 2847691012705365850, Int.ofNat 1961304563699935167,
    Int.negSucc 1039463030866166314, Int.ofNat 285303399949285235, Int.ofNat 186217700523477755, Int.negSucc 370349719333883226, Int.ofNat 345753126575257941, Int.negSucc 222198007846720788, Int.ofNat 92044823073446561, Int.negSucc 5042283833799995,
    Int.negSucc 30650831661526559, Int.ofNat 31323741270847479, Int.negSucc 18383210252226301, Int.ofNat 6356845154077809, Int.negSucc 266231445220210, Int.negSucc 1055205620397422, Int.ofNat 483614517686555, Int.ofNat 81985524218550,
    Int.negSucc 168208181056736, Int.ofNat 32945188803387, Int.ofNat 50672898051532, Int.negSucc 32073605533111, Int.negSucc 11108367010812, Int.ofNat 22248317943780, Int.negSucc 6529804373997, Int.negSucc 8364625497967,
    Int.ofNat 8874394887447, Int.negSucc 3008217959424, Int.negSucc 1260011312075, Int.ofNat 1118373714642, Int.negSucc 772115312127, Int.ofNat 1860303461822, Int.negSucc 2079975880008, Int.ofNat 1239972685286,
    Int.ofNat 2156520920256, Int.negSucc 3137002382388, Int.ofNat 1852113436686, Int.ofNat 1361504172225, Int.negSucc 4002786413002, Int.ofNat 2049546488970, Int.ofNat 1272060271068, Int.negSucc 4083316409876,
    Int.ofNat 2815334480761, Int.ofNat 2313813411762, Int.negSucc 3932422478663, Int.ofNat 2175067958578, Int.ofNat 2884317741018, Int.negSucc 4290419973735, Int.negSucc 925173128486, Int.ofNat 3337893866897,
    Int.negSucc 903552678519, Int.negSucc 2135981594521, Int.ofNat 2329885145347, Int.ofNat 3195035453950, Int.negSucc 1979861264215, Int.negSucc 4584841490670, Int.ofNat 660600577789, Int.ofNat 5157190040740,
    Int.ofNat 1667325203028, Int.negSucc 3398482908995, Int.negSucc 3113940229705, Int.ofNat 733343124627, Int.ofNat 3737064296263, Int.ofNat 3509572481934, Int.ofNat 939045895430, Int.negSucc 1325606643527,
    Int.negSucc 2254124413748, Int.negSucc 2070978352233, Int.negSucc 1385416869053, Int.negSucc 769717423348, Int.negSucc 356070870439, Int.negSucc 145129793723, Int.negSucc 51331228668, Int.negSucc 16305758485
],
  [
    Int.ofNat 6664329920702623021, Int.negSucc 12914287856497073938, Int.ofNat 11722864805242038045, Int.negSucc 9905047788713531011, Int.ofNat 7694463394171994878, Int.negSucc 5375190410728786199, Int.ofNat 3232443421364497848, Int.negSucc 1495898770164934852,
    Int.ofNat 293156506320571181, Int.ofNat 369146011398792273, Int.negSucc 588797198902872977, Int.ofNat 522971996914786818, Int.negSucc 333311689751084924, Int.ofNat 142082056825227040, Int.negSucc 12799408413482282, Int.negSucc 43905522139086402,
    Int.ofNat 48930593068708503, Int.negSucc 31252903133354583, Int.ofNat 12320299347244639, Int.negSucc 1257277143494384, Int.negSucc 2087551157388453, Int.ofNat 1516362370000853, Int.negSucc 299631995202398, Int.negSucc 234606689931692,
    Int.ofNat 174789821071549, Int.ofNat 10679013720140, Int.negSucc 71021759312678, Int.ofNat 29220611561652, Int.ofNat 14647304709566, Int.negSucc 17546109951706, Int.ofNat 91312447099, Int.ofNat 7739878999646,
    Int.negSucc 2301453339004, Int.negSucc 5897543667553, Int.ofNat 5996380115975, Int.negSucc 707756907448, Int.negSucc 4256016050388, Int.ofNat 5389562976132, Int.negSucc 2282680081190, Int.negSucc 670702855826,
    Int.ofNat 3568864181151, Int.negSucc 3387269027531, Int.ofNat 1637261160693, Int.ofNat 1184529812335, Int.negSucc 3548774784159, Int.ofNat 2274744421074, Int.ofNat 101225276246, Int.negSucc 2847444683887,
    Int.ofNat 2580100390965, Int.ofNat 1237390636191, Int.negSucc 2233484581091, Int.ofNat 1352698084683, Int.ofNat 2099730421180, Int.negSucc 2874118682954, Int.negSucc 1840746266406, Int.ofNat 3266050175874,
    Int.ofNat 106078092898, Int.negSucc 3231561924561, Int.ofNat 2558060785511, Int.ofNat 4055318102162, Int.negSucc 3088114721101, Int.negSucc 4561085702417, Int.ofNat 1610720324303, Int.ofNat 4706686980752,
    Int.ofNat 1357473010809, Int.negSucc 3176281227540, Int.negSucc 3235774983815, Int.ofNat 914019848468, Int.ofNat 3930163306728, Int.ofNat 3321063950800, Int.ofNat 866977370523, Int.negSucc 1399227651462,
    Int.negSucc 2294768254599, Int.negSucc 2027540408340, Int.negSucc 1368297993271, Int.negSucc 739217495635, Int.negSucc 344576467141, Int.negSucc 137415715168, Int.negSucc 48775118993, Int.negSucc 15232051442
],
  [
    Int.negSucc 8812538486378769157, Int.ofNat 16859493437752893561, Int.negSucc 14714774214053336921, Int.ofNat 11605691501154498322, Int.negSucc 8099085426762199172, Int.ofNat 4769005346448820349, Int.negSucc 2062493208147420746, Int.ofNat 214863133615898489,
    Int.ofNat 765664267885891245, Int.negSucc 1048845743460963923, Int.ofNat 894440049665184319, Int.negSucc 560227616817858895, Int.ofNat 235958467699831320, Int.negSucc 17899984497255019, Int.negSucc 79312689636563088, Int.ofNat 89478177286788901,
    Int.negSucc 59432884585944908, Int.ofNat 25121518713557036, Int.negSucc 3367912962923385, Int.negSucc 4462057091956947, Int.ofNat 4138953490344578, Int.negSucc 1612476637095237, Int.negSucc 37001404829416, Int.ofNat 385982440118010,
    Int.negSucc 141564778270403, Int.negSucc 68522939492077, Int.ofNat 80666429823044, Int.negSucc 6610798602590, Int.negSucc 33862024952682, Int.ofNat 21723336824023, Int.ofNat 3205025475270, Int.negSucc 12215014394829,
    Int.ofNat 5830190541723, Int.ofNat 302982673830, Int.negSucc 1018609687493, Int.negSucc 1093013193848, Int.ofNat 648300949897, Int.ofNat 2267569158797, Int.negSucc 3295362873593, Int.ofNat 2100118973961,
    Int.ofNat 2012189614255, Int.negSucc 3520719276202, Int.ofNat 2342081599295, Int.ofNat 943370908441, Int.negSucc 3918365690429, Int.ofNat 2264156921279, Int.ofNat 935309235758, Int.negSucc 3851299151237,
    Int.ofNat 3001997989452, Int.ofNat 2102552602323, Int.negSucc 3965419858256, Int.ofNat 2358595892645, Int.ofNat 2760225843708, Int.negSucc 4653492831668, Int.negSucc 567141424298, Int.ofNat 3644484211701,
    Int.negSucc 1465139750520, Int.negSucc 2018535926976, Int.ofNat 2978670124309, Int.ofNat 2728664930669, Int.negSucc 2608196324771, Int.negSucc 4168968979891, Int.ofNat 1220931884171, Int.ofNat 5095560754159,
    Int.ofNat 1226103921022, Int.negSucc 3692858001423, Int.negSucc 2881676457093, Int.ofNat 1182783735028, Int.ofNat 3867950758237, Int.ofNat 3327078920209, Int.ofNat 676006489150, Int.negSucc 1507312039705,
    Int.negSucc 2286932858549, Int.negSucc 2019434206152, Int.negSucc 1316578512714, Int.negSucc 714632245580, Int.negSucc 324855784152, Int.negSucc 129704365847, Int.negSucc 45158457258, Int.negSucc 14055011424
],
  [
    Int.ofNat 7596347303648273046, Int.negSucc 14352577890258385232, Int.ofNat 12029735487640530283, Int.negSucc 8753980693147910015, Int.ofNat 5223141290150682842, Int.negSucc 2098504225318181026, Int.negSucc 167250775744443443, Int.ofNat 1414983247214543531,
    Int.negSucc 1760360657152735514, Int.ofNat 1495161107587422096, Int.negSucc 957700876403918160, Int.ofNat 423355988549966683, Int.negSucc 47575699737746311, Int.negSucc 133761358832358614, Int.ofNat 164722835283050453, Int.negSucc 118128060942989871,
    Int.ofNat 55951265091739619, Int.negSucc 11723683601138403, Int.negSucc 7556918878919572, Int.ofNat 9657290744946083, Int.negSucc 5221816029470442, Int.ofNat 1135920439818392, Int.ofNat 527249712926384, Int.negSucc 503999901127851,
    Int.ofNat 65180786339173, Int.ofNat 135985242311925, Int.negSucc 84588458820288, Int.negSucc 12174178205448, Int.ofNat 38461842937850, Int.negSucc 10857876218834, Int.negSucc 13902588750804, Int.ofNat 11866806381682,
    Int.ofNat 1811367082042, Int.negSucc 9699632210212, Int.ofNat 5966548640637, Int.ofNat 910609296049, Int.negSucc 4608225263342, Int.ofNat 4502784440417, Int.negSucc 1572174629838, Int.negSucc 264183818497,
    Int.ofNat 2666327286749, Int.negSucc 3096612064232, Int.ofNat 2111577227309, Int.ofNat 367295830237, Int.negSucc 3378755508931, Int.ofNat 2950623982951, Int.negSucc 693747683008, Int.negSucc 2657403264519,
    Int.ofNat 3392970558974, Int.ofNat 300788955785, Int.negSucc 2162843559749, Int.ofNat 2215317586275, Int.ofNat 1170880344474, Int.negSucc 3110774762206, Int.negSucc 935660029173, Int.ofNat 2967686796898,
    Int.negSucc 287173355339, Int.negSucc 2752186410934, Int.ofNat 2777273138032, Int.ofNat 3666439045539, Int.negSucc 3580363241829, Int.negSucc 4369232403527, Int.ofNat 2395397025241, Int.ofNat 4756749446390,
    Int.ofNat 605265899715, Int.negSucc 3473081923613, Int.negSucc 2838875822384, Int.ofNat 1389886374837, Int.ofNat 4094672483255, Int.ofNat 3092815144072, Int.ofNat 513342197284, Int.negSucc 1601506381504,
    Int.negSucc 2330816355206, Int.negSucc 1961255282380, Int.negSucc 1279112288778, Int.negSucc 674015994072, Int.negSucc 305857703168, Int.negSucc 119521818293, Int.negSucc 41352414535, Int.negSucc 12658975595
],
  [
    Int.negSucc 4241514179615997401, Int.ofNat 7798280668738899751, Int.negSucc 5934158579761956378, Int.ofNat 3393489661167416963, Int.negSucc 817365658744539377, Int.negSucc 1224955956323138882, Int.ofNat 2400174898361084622, Int.negSucc 2673038778867122257,
    Int.ofNat 2257482620647035479, Int.negSucc 1493336218276383325, Int.ofNat 708527394497252725, Int.negSucc 120888889471057764, Int.negSucc 193986764179662424, Int.ofNat 275251516991099844, Int.negSucc 218338809592970332, Int.ofNat 118241931348245495,
    Int.negSucc 35990806165223973, Int.negSucc 7366371483513746, Int.ofNat 18250000663270574, Int.negSucc 12935930993070271, Int.ofNat 4860654846604218, Int.negSucc 111099439480309, Int.negSucc 1022319752856869, Int.ofNat 496561043493543,
    Int.ofNat 78955693363558, Int.negSucc 200207563433560, Int.ofNat 63868999328205, Int.ofNat 49718742764661, Int.negSucc 53299754051940, Int.ofNat 7508109294297, Int.ofNat 17976239117448, Int.negSucc 12454898193132,
    Int.negSucc 1435538687718, Int.ofNat 4156315761741, Int.ofNat 1031448466466, Int.negSucc 4635830105296, Int.ofNat 2072386702327, Int.ofNat 3302393617229, Int.negSucc 4901620392096, Int.ofNat 2998721048620,
    Int.ofNat 1856967740637, Int.negSucc 3873905080378, Int.ofNat 2870234961248, Int.ofNat 284462604200, Int.negSucc 3557329485649, Int.ofNat 2437383014652, Int.ofNat 345107955396, Int.negSucc 3256792002336,
    Int.ofNat 3116685166368, Int.ofNat 1676697747589, Int.negSucc 3747543408103, Int.ofNat 2481047962376, Int.ofNat 2432710510094, Int.negSucc 4946181123880, Int.negSucc 69613974731, Int.ofNat 3960073289076,
    Int.negSucc 2191373891737, Int.negSucc 1809729599323, Int.ofNat 3861512627408, Int.ofNat 1984477538895, Int.negSucc 3513285067138, Int.negSucc 3423988922957, Int.ofNat 2064319568486, Int.ofNat 4846923213421,
    Int.ofNat 528897053797, Int.negSucc 4019751360230, Int.negSucc 2467312814964, Int.ofNat 1834280596730, Int.ofNat 4004878083554, Int.ofNat 3006964117109, Int.ofNat 283958597836, Int.negSucc 1752369468230,
    Int.negSucc 2314311576996, Int.negSucc 1931700895833, Int.negSucc 1213468502877, Int.negSucc 636104773629, Int.negSucc 281717038265, Int.negSucc 109022596124, Int.negSucc 37060170478, Int.negSucc 11181670671
]
]

private def c2_HH_4_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 563490634143070933, Int.negSucc 715202483764163093, Int.negSucc 373551184160593372, Int.ofNat 1758678607069204276, Int.negSucc 2976124128060927406, Int.ofNat 3653129902927650321, Int.negSucc 3632789751867656178, Int.ofNat 3001872641304156634,
    Int.negSucc 2022365286590091715, Int.ofNat 1008724592907933137, Int.negSucc 209732917710453822, Int.negSucc 258663410259058260, Int.ofNat 414330908373883633, Int.negSucc 360245451720904204, Int.ofNat 219612512689744050, Int.negSucc 85896736573418685,
    Int.ofNat 2956403174467646, Int.ofNat 27610414523853581, Int.negSucc 25711032746559630, Int.ofNat 13108046104686501, Int.negSucc 2943927340576020, Int.negSucc 1237764761782467, Int.ofNat 1360826340911092, Int.negSucc 331975942032628,
    Int.negSucc 254265649387203, Int.ofNat 232888275130203, Int.negSucc 19382822671646, Int.negSucc 80433294322717, Int.ofNat 46074444971757, Int.ofNat 13991343963024, Int.negSucc 30209823956209, Int.ofNat 9631708138788,
    Int.ofNat 9860143770219, Int.negSucc 12325334842776, Int.ofNat 3408079915941, Int.ofNat 3180672960841, Int.negSucc 3769348085159, Int.ofNat 2370343668799, Int.negSucc 657080844058, Int.ofNat 766988841325,
    Int.ofNat 1092970403850, Int.negSucc 2613368029137, Int.ofNat 2787863887952, Int.negSucc 808032592413, Int.negSucc 3054791621729, Int.ofNat 3769498748644, Int.negSucc 1703405889022, Int.negSucc 2345395330490,
    Int.ofNat 4408676696661, Int.negSucc 960966377018, Int.negSucc 2060571112487, Int.ofNat 3389152788441, Int.negSucc 156379214843, Int.negSucc 3394526050124, Int.ofNat 449078134206, Int.ofNat 2402431429216,
    Int.negSucc 895899734592, Int.negSucc 1842653710165, Int.ofNat 2971099331280, Int.ofNat 2871871124504, Int.negSucc 4066042648464, Int.negSucc 3892906912585, Int.ofNat 3355190088355, Int.ofNat 4668338800697,
    Int.negSucc 448817130548, Int.negSucc 3779886834969, Int.negSucc 2175253144091, Int.ofNat 2028617404424, Int.ofNat 4220923275720, Int.ofNat 2722002304918, Int.ofNat 26157569875, Int.negSucc 1849504645389,
    Int.negSucc 2348345913497, Int.negSucc 1856313730712, Int.negSucc 1155182225384, Int.negSucc 588273004091, Int.negSucc 257034234595, Int.negSucc 97609024567, Int.negSucc 32565552377, Int.negSucc 9687290253
],
  [
    Int.ofNat 1954328214642249972, Int.negSucc 4050668132955709015, Int.ofNat 4387219978074872076, Int.negSucc 4693302628715865433, Int.ofNat 4716746748912740701, Int.negSucc 4297539538894333219, Int.ofNat 3440745159505073455, Int.negSucc 2311690098497623172,
    Int.ofNat 1161972616081694442, Int.negSucc 226904152150444977, Int.negSucc 356621369763308532, Int.ofNat 579447735037744108, Int.negSucc 534009700156598021, Int.ofNat 355691161138329765, Int.negSucc 164151278251789386, Int.ofNat 28956142640607011,
    Int.ofNat 33748714682353933, Int.negSucc 42733533274286802, Int.ofNat 27296410484808250, Int.negSucc 9830482471028881, Int.negSucc 25399266124251, Int.ofNat 2426630311483287, Int.negSucc 1319620822860136, Int.negSucc 20166186704379,
    Int.ofNat 436034058794221, Int.negSucc 216173585202721, Int.negSucc 52118801739165, Int.ofNat 113759447345254, Int.negSucc 39606715237650, Int.negSucc 26268781968091, Int.ofNat 28982982078097, Int.negSucc 2343701798403,
    Int.negSucc 12545131097921, Int.ofNat 5470907734808, Int.ofNat 6142893515583, Int.negSucc 8573071558510, Int.ofNat 2353964488222, Int.ofNat 5060952297046, Int.negSucc 6244404411006, Int.ofNat 3411189158735,
    Int.ofNat 1638850408331, Int.negSucc 3836816318385, Int.ofNat 3174858420558, Int.negSucc 659959816603, Int.negSucc 2651400088027, Int.ofNat 2409110387639, Int.negSucc 584344638896, Int.negSucc 2044582776003,
    Int.ofNat 2977245676197, Int.ofNat 909706106328, Int.negSucc 2970272379808, Int.ofNat 2370335320759, Int.ofNat 1728883837400, Int.negSucc 4842898341009, Int.ofNat 501391265441, Int.ofNat 4073776650917,
    Int.negSucc 2883086505070, Int.negSucc 1471537550833, Int.ofNat 4791754819355, Int.ofNat 955603697473, Int.negSucc 4583169012251, Int.negSucc 2256761586929, Int.ofNat 3147698831788, Int.ofNat 4245673540729,
    Int.negSucc 436302387234, Int.negSucc 4228564654019, Int.negSucc 1806682009980, Int.ofNat 2634336629374, Int.ofNat 4073870897364, Int.ofNat 2507075387177, Int.negSucc 224564832823, Int.negSucc 2024936731096,
    Int.negSucc 2312577440004, Int.negSucc 1799059822328, Int.negSucc 1078129062585, Int.negSucc 539529887546, Int.negSucc 230823811038, Int.negSucc 85634619113, Int.negSucc 28175992103, Int.negSucc 8149143396
],
  [
    Int.negSucc 2729127967668141100, Int.ofNat 5415654638707020303, Int.negSucc 5249518402881418120, Int.ofNat 4871223263977936008, Int.negSucc 4205539043412096376, Int.ofNat 3254378433354089882, Int.negSucc 2123411084244537566, Int.ofNat 995559078464537711,
    Int.negSucc 64877391437473495, Int.negSucc 535208948361623491, Int.ofNat 774596131521402542, Int.negSucc 723130627617181287, Int.ofNat 508633841915230478, Int.negSucc 261026984386664181, Int.ofNat 69217182852503896, Int.ofNat 34216196316519691,
    Int.negSucc 61929786514862276, Int.ofNat 47377864936823827, Int.negSucc 22117779840407882, Int.ofNat 4010578652779860, Int.ofNat 3049649360144393, Int.negSucc 2956872598315067, Int.ofNat 834152718022187, Int.ofNat 456529761402490,
    Int.negSucc 528261700853017, Int.ofNat 119360344166366, Int.ofNat 139146491446083, Int.negSucc 122869490069274, Int.ofNat 5977483831280, Int.ofNat 53006410765471, Int.negSucc 34258788552618, Int.negSucc 4827596568042,
    Int.ofNat 18608698507333, Int.negSucc 9345508659628, Int.negSucc 2641533906936, Int.ofNat 4599877663158, Int.negSucc 421261051296, Int.negSucc 1123291181411, Int.negSucc 43799856081, Int.ofNat 2689979883230,
    Int.negSucc 1092476085455, Int.negSucc 1986448632326, Int.ofNat 3540524073282, Int.negSucc 2169683977509, Int.negSucc 2534961441400, Int.ofNat 4467332589440, Int.negSucc 2672674820606, Int.negSucc 1889509211063,
    Int.ofNat 5365488926366, Int.negSucc 2331932189311, Int.negSucc 1936699614732, Int.ofNat 4682628282129, Int.negSucc 1752900397679, Int.negSucc 3649445140094, Int.ofNat 2280766454676, Int.ofNat 1502189471253,
    Int.negSucc 1725057442566, Int.negSucc 359487746279, Int.ofNat 3028324144949, Int.ofNat 1476859674837, Int.negSucc 4320777021746, Int.negSucc 2941161992906, Int.ofNat 4287182942305, Int.ofNat 4278031922238,
    Int.negSucc 1731742086346, Int.negSucc 3967825053831, Int.negSucc 1179996941351, Int.ofNat 2774513073454, Int.ofNat 4204593430756, Int.ofNat 2173373393650, Int.negSucc 569899997106, Int.negSucc 2105129642458,
    Int.negSucc 2319370252012, Int.negSucc 1705439330368, Int.negSucc 1000365119268, Int.negSucc 488046710827, Int.negSucc 203011665230, Int.negSucc 74272859178, Int.negSucc 23625283351, Int.negSucc 6763084105
],
  [
    Int.ofNat 2087538845065647287, Int.negSucc 4056904008100410478, Int.ofNat 3698276652745107531, Int.negSucc 3099184912002767769, Int.ofNat 2291364559691397250, Int.negSucc 1359709102204410996, Int.ofNat 437996928446722592, Int.ofNat 325150646269234707,
    Int.negSucc 815535369609717235, Int.ofNat 993191263095513051, Int.negSucc 902582756425727205, Int.ofNat 648942967958211805, Int.negSucc 353888676669580414, Int.ofNat 112263780384741795, Int.ofNat 31515111567825093, Int.negSucc 81784571553856788,
    Int.ofNat 71838713590696044, Int.negSucc 39776651932043349, Int.ofNat 11824505206522042, Int.ofNat 2333681991331181, Int.negSucc 4948229041942009, Int.ofNat 2492203123385823, Int.ofNat 24009798728395, Int.negSucc 849598827286993,
    Int.ofNat 490158327860697, Int.ofNat 34805035002036, Int.negSucc 211612112634135, Int.ofNat 105648887841784, Int.ofNat 29576284284092, Int.negSucc 61624587311810, Int.ofNat 18206165364134, Int.ofNat 20158101368147,
    Int.negSucc 20893065733215, Int.negSucc 61899043761, Int.ofNat 13399784256229, Int.negSucc 10160517141024, Int.ofNat 286914497531, Int.ofNat 6807698551407, Int.negSucc 6101162330443, Int.ofNat 2809495553538,
    Int.ofNat 1088677960435, Int.negSucc 2921026792174, Int.ofNat 2979323549924, Int.negSucc 1936457471744, Int.negSucc 953963362211, Int.ofNat 2045089800661, Int.negSucc 1909745383718, Int.negSucc 12968390379,
    Int.ofNat 2411426327699, Int.negSucc 329618252810, Int.negSucc 1317239899537, Int.ofNat 1853625339330, Int.ofNat 453122771418, Int.negSucc 3936085009526, Int.ofNat 1040098883123, Int.ofNat 3680566153721,
    Int.negSucc 3211803136506, Int.negSucc 960213548787, Int.ofNat 5417580895664, Int.negSucc 290732369580, Int.negSucc 5566720649311, Int.negSucc 642367123709, Int.ofNat 4335554592160, Int.ofNat 3129945735580,
    Int.negSucc 1629913873541, Int.negSucc 4115916287266, Int.negSucc 846348369275, Int.ofNat 3474633756642, Int.ofNat 3977985647984, Int.ofNat 1796183812242, Int.negSucc 818787699318, Int.negSucc 2275625447568,
    Int.negSucc 2255391869502, Int.negSucc 1615898010623, Int.negSucc 915817002577, Int.negSucc 432431780720, Int.negSucc 177179610462, Int.negSucc 62289839671, Int.negSucc 19648423546, Int.negSucc 5382164607
],
  [
    Int.negSucc 843838572182124787, Int.ofNat 1578915857311253955, Int.negSucc 1264201687246676647, Int.ofNat 781395253457962451, Int.negSucc 199630293699336388, Int.negSucc 383703991821445665, Int.ofNat 860827611426776446, Int.negSucc 1143508000789991780,
    Int.ofNat 1192577489313924345, Int.negSucc 1031894023070052109, Int.ofNat 738330052689057703, Int.negSucc 411656010481447810, Int.ofNat 138411363277630689, Int.ofNat 33946206158025855, Int.negSucc 102977178176719737, Int.ofNat 98527610508860547,
    Int.negSucc 61110407107923231, Int.ofNat 23134957680462818, Int.negSucc 255961755227303, Int.negSucc 6825477818874840, Int.ofNat 4932238752202219, Int.negSucc 1130664633601174, Int.negSucc 935887093139789, Int.ofNat 996051644581225,
    Int.negSucc 266622570238524, Int.negSucc 228201138248235, Int.ofNat 247488176416292, Int.negSucc 51953756695971, Int.negSucc 78362608345122, Int.ofNat 71170220299033, Int.negSucc 8119098566725, Int.negSucc 27115960690355,
    Int.ofNat 18103470212403, Int.ofNat 2861907456665, Int.negSucc 9771217008231, Int.ofNat 2262409491283, Int.ofNat 5871068625729, Int.negSucc 4850031251414, Int.negSucc 546489210135, Int.ofNat 5261929832687,
    Int.negSucc 3313656757272, Int.negSucc 1331878438964, Int.ofNat 3978099747214, Int.negSucc 3262461033478, Int.negSucc 1788950067866, Int.ofNat 4548935294842, Int.negSucc 3127888738763, Int.negSucc 1278622867756,
    Int.ofNat 5769191500834, Int.negSucc 3346968883167, Int.negSucc 1803132748030, Int.ofNat 5648329342085, Int.negSucc 3255315966049, Int.negSucc 3738395924187, Int.ofNat 4293253752940, Int.ofNat 312213799163,
    Int.negSucc 2689991728773, Int.ofNat 1696434614370, Int.ofNat 2825961877960, Int.negSucc 631948818108, Int.negSucc 4070255585674, Int.negSucc 1337541004093, Int.ofNat 4877399755284, Int.ofNat 3397633586970,
    Int.negSucc 3056303366582, Int.negSucc 3859419692028, Int.ofNat 159179170555, Int.ofNat 3521578954487, Int.ofNat 3924719026444, Int.ofNat 1427283504550, Int.negSucc 1223794822649, Int.negSucc 2319011099738,
    Int.negSucc 2216639960679, Int.negSucc 1505779983199, Int.negSucc 822702472050, Int.negSucc 381280420431, Int.negSucc 149212866367, Int.negSucc 52100084336, Int.negSucc 15608235543, Int.negSucc 4250945519
],
  [
    Int.negSucc 228696902687679120, Int.ofNat 517005341961933477, Int.negSucc 682328507447815167, Int.ofNat 914078827043312639, Int.negSucc 1152427212683547185, Int.ofNat 1328828613809668604, Int.negSucc 1384384205867031831, Int.ofNat 1289564215804981972,
    Int.negSucc 1056566765533365181, Int.ofNat 737021832883567664, Int.negSucc 404255556365498024, Int.ofNat 127286335841834395, Int.ofNat 51836880349557503, Int.negSucc 127633499123986738, Int.ofNat 125071953823824810, Int.negSucc 82929049471326706,
    Int.ofNat 36017753524317243, Int.negSucc 4300467867252513, Int.negSucc 8280775226305439, Int.ofNat 7891804995193423, Int.negSucc 3049929297544630, Int.negSucc 598921392887215, Int.ofNat 1531744705783236, Int.negSucc 808167489203142,
    Int.negSucc 66116117499324, Int.ofNat 368995929479208, Int.negSucc 204582471120615, Int.negSucc 32828928224707, Int.ofNat 111340553224747, Int.negSucc 52220657606766, Int.negSucc 23263306823841, Int.ofNat 40830371398692,
    Int.negSucc 14528078632279, Int.negSucc 12858479825928, Int.ofNat 17330065753918, Int.negSucc 5759591379019, Int.negSucc 3860403310904, Int.ofNat 6553113752600, Int.negSucc 3191276552319, Int.ofNat 1158705214234,
    Int.negSucc 265759642461, Int.negSucc 802443559847, Int.ofNat 2178607863506, Int.negSucc 3501924990598, Int.ofNat 1512834923168, Int.ofNat 1364286585554, Int.negSucc 3548854031306, Int.ofNat 2756438037142,
    Int.ofNat 1381577986051, Int.negSucc 2084517834619, Int.ofNat 1324619490754, Int.ofNat 864889865165, Int.negSucc 1504548813098, Int.negSucc 1884848046867, Int.ofNat 1413249326267, Int.ofNat 2446883435656,
    Int.negSucc 2754242536503, Int.negSucc 244184379451, Int.ofNat 5213491906960, Int.negSucc 1563175444041, Int.negSucc 6028726184700, Int.ofNat 1284213065299, Int.ofNat 5346634525578, Int.ofNat 1426330971779,
    Int.negSucc 2911607481671, Int.negSucc 3460676602522, Int.ofNat 418391925539, Int.ofNat 4178244865149, Int.ofNat 3610649165631, Int.ofNat 877079302629, Int.negSucc 1442320337401, Int.negSucc 2445871152207,
    Int.negSucc 2119659954106, Int.negSucc 1383818508183, Int.negSucc 736004560402, Int.negSucc 323974887183, Int.negSucc 125968359592, Int.negSucc 41447392825, Int.negSucc 12394759107, Int.negSucc 3173323342
],
  [
    Int.ofNat 737515979253618212, Int.negSucc 1485849293472184764, Int.ofNat 1509554547322796918, Int.negSucc 1522234000347953090, Int.ofNat 1491762807839481602, Int.negSucc 1388713897471834040, Int.ofNat 1198617800620594182, Int.negSucc 930965452978601903,
    Int.ofNat 620128934490014299, Int.negSucc 316209578916261485, Int.ofNat 68634970617866674, Int.ofNat 90563215315391438, Int.negSucc 156251969282114357, Int.ofNat 148460183562284204, Int.negSucc 101087038790117876, Int.ofNat 47257133597240839,
    Int.negSucc 8321886957502951, Int.negSucc 9445961891919919, Int.ofNat 11023042543240670, Int.negSucc 5525598265664658, Int.ofNat 222577788048910, Int.ofNat 1941129013520819, Int.negSucc 1513420467849930, Int.ofNat 302092403278159,
    Int.ofNat 415214677222699, Int.negSucc 413724462225212, Int.ofNat 98657503718930, Int.ofNat 117581974498652, Int.negSucc 121452608157341, Int.ofNat 23429206693371, Int.ofNat 40735920794354, Int.negSucc 34538506486955,
    Int.negSucc 1445497123765, Int.ofNat 19882502238220, Int.negSucc 10972382016581, Int.negSucc 5698556983118, Int.ofNat 12633414869526, Int.negSucc 6250185954615, Int.negSucc 2516642030680, Int.ofNat 7182422575055,
    Int.negSucc 4458918500008, Int.negSucc 659474680243, Int.ofNat 3373359515295, Int.negSucc 3389048610685, Int.negSucc 754559224208, Int.ofNat 3327694715671, Int.negSucc 2458628340444, Int.negSucc 497094595734,
    Int.ofNat 4913098418020, Int.negSucc 3308252682412, Int.negSucc 1640192372826, Int.ofNat 5547214391699, Int.negSucc 4023611856483, Int.negSucc 3452209474392, Int.ofNat 5868269008169, Int.negSucc 911568689637,
    Int.negSucc 3548418765280, Int.ofNat 4001875127184, Int.ofNat 2270083751810, Int.negSucc 3312886173872, Int.negSucc 3073217965536, Int.ofNat 960128949430, Int.ofNat 4738522583034, Int.ofNat 1880833708833,
    Int.negSucc 4090948697659, Int.negSucc 3253270152009, Int.ofNat 1744982597847, Int.ofNat 4103229633682, Int.ofNat 3273620687847, Int.ofNat 500370254996, Int.negSucc 1853555713350, Int.negSucc 2436146397243,
    Int.negSucc 2021617996932, Int.negSucc 1262455541984, Int.negSucc 634848618489, Int.negSucc 277085414316, Int.negSucc 100735056474, Int.negSucc 33206409807, Int.negSucc 9244239729, Int.negSucc 2361238886
],
  [
    Int.negSucc 708666871983260405, Int.ofNat 1400392900109296483, Int.negSucc 1346529133097276203, Int.ofNat 1248354562489723527, Int.negSucc 1098870568137850841, Int.ofNat 897706714163031570, Int.negSucc 656332079837142492, Int.ofNat 399375424000063746,
    Int.negSucc 160264521224688313, Int.negSucc 28070938833312792, Int.ofNat 143916120603092468, Int.negSucc 184041513402191140, Int.ofNat 163951588252097374, Int.negSucc 110894027368925481, Int.ofNat 53068074891242229, Int.negSucc 10136780966698126,
    Int.negSucc 10958482444135605, Int.ofNat 14079957440640939, Int.negSucc 8164627927930071, Int.ofNat 1368934906049204, Int.ofNat 2165341293149403, Int.negSucc 2292614363749599, Int.ofNat 877618884610150, Int.ofNat 309930764999866,
    Int.negSucc 606757196558979, Int.ofNat 298121099615704, Int.ofNat 65313519207936, Int.negSucc 184237821863764, Int.ofNat 95680829120398, Int.ofNat 23712825436562, Int.negSucc 63881771172901, Int.ofNat 31223932341323,
    Int.ofNat 10397417334583, Int.negSucc 22624697054691, Int.ofNat 9750959381174, Int.ofNat 5052841510061, Int.negSucc 6748359915619, Int.ofNat 2028367580123, Int.ofNat 2377724307295, Int.negSucc 608657890226,
    Int.negSucc 2649554002688, Int.ofNat 2106044883898, Int.ofNat 1037219854340, Int.negSucc 5001106166336, Int.ofNat 4095391552446, Int.ofNat 667720404786, Int.negSucc 5102158391624, Int.ofNat 5586422224381,
    Int.ofNat 148945198837, Int.negSucc 4143292480400, Int.ofNat 4526177085731, Int.negSucc 400687574666, Int.negSucc 3966795479121, Int.ofNat 1289187968284, Int.ofNat 1506574618475, Int.ofNat 193207398001,
    Int.negSucc 1156371866584, Int.ofNat 658977758224, Int.ofNat 3604726717751, Int.negSucc 2527257458788, Int.negSucc 5388032322145, Int.ofNat 3145238796233, Int.ofNat 5735769540875, Int.negSucc 732122694486,
    Int.negSucc 3996581663161, Int.negSucc 2105303645324, Int.ofNat 1893415080027, Int.ofNat 4510574159552, Int.ofNat 2884440483191, Int.negSucc 189388318170, Int.negSucc 2011461664437, Int.negSucc 2478721906170,
    Int.negSucc 1893154215670, Int.negSucc 1114740135684, Int.negSucc 552254692787, Int.negSucc 223741388764, Int.negSucc 81702551065, Int.negSucc 24818399082, Int.negSucc 6938672900, Int.negSucc 1635814202
]
]

private def c2_HH_4_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 404992378919611267, Int.negSucc 787569423109347651, Int.ofNat 720947877323180190, Int.negSucc 612761593771795083, Int.ofNat 469555104334404342, Int.negSucc 303645854032037580, Int.ofNat 133470530558126939, Int.ofNat 18755578555134664,
    Int.negSucc 132087740134112465, Int.ofNat 193046386012460457, Int.negSucc 200284993159780373, Int.ofNat 165258088530719254, Int.negSucc 108114980206166185, Int.ofNat 50413625855090019, Int.negSucc 7906281793958586, Int.negSucc 13433664476857828,
    Int.ofNat 16799822333345845, Int.negSucc 10403695683992453, Int.ofNat 2439582277523671, Int.ofNat 2306401598204756, Int.negSucc 3068559487013606, Int.ofNat 1579034562320679, Int.ofNat 64943813633924, Int.negSucc 758517173218844,
    Int.ofNat 560248510545253, Int.negSucc 77334104492840, Int.negSucc 202421527619671, Int.ofNat 181007368293555, Int.negSucc 30677727790970, Int.negSucc 67833611809293, Int.ofNat 60240966447812, Int.negSucc 4283403455903,
    Int.negSucc 31186772994032, Int.ofNat 25582270046948, Int.negSucc 149544845054, Int.negSucc 15285668421608, Int.ofNat 13977961487894, Int.negSucc 3102017947977, Int.negSucc 4600603328187, Int.ofNat 6239887036926,
    Int.negSucc 3537859638104, Int.ofNat 354183117750, Int.ofNat 962393288759, Int.negSucc 1999918515037, Int.ofNat 708767973345, Int.ofNat 261734282745, Int.negSucc 275389891750, Int.ofNat 499519202291,
    Int.ofNat 2141137655164, Int.negSucc 1558805997666, Int.negSucc 1341694958700, Int.ofNat 3540791550644, Int.negSucc 3291259451460, Int.negSucc 2547596946109, Int.ofNat 6061844476653, Int.negSucc 1658330557725,
    Int.negSucc 3872591303372, Int.ofNat 5762188604798, Int.ofNat 1360372037813, Int.negSucc 5964856141563, Int.negSucc 1275426216703, Int.ofNat 3681618906033, Int.ofNat 3541829148718, Int.negSucc 254375258449,
    Int.negSucc 4392134600612, Int.negSucc 1991611497937, Int.ofNat 3322816141724, Int.ofNat 4304164542571, Int.ofNat 2205173906074, Int.negSucc 534433538371, Int.negSucc 2353043727557, Int.negSucc 2407406777171,
    Int.negSucc 1733100270838, Int.negSucc 990679198237, Int.negSucc 452844545423, Int.negSucc 184354771752, Int.negSucc 61406195348, Int.negSucc 18853550714, Int.negSucc 4804062089, Int.negSucc 1128629269
],
  [
    Int.negSucc 97415034513094735, Int.ofNat 179750613143163987, Int.negSucc 136324277065473342, Int.ofNat 70063078787820741, Int.ofNat 9811560117773957, Int.negSucc 90941112874124680, Int.ofNat 159512905508721184, Int.negSucc 203137719132774448,
    Int.ofNat 214288984287846819, Int.negSucc 192974049967304012, Int.ofNat 147237174265349783, Int.negSucc 90792135045018059, Int.ofNat 38457010757817722, Int.negSucc 1218339972842283, Int.negSucc 16884288248626378, Int.ofNat 18796148271992918,
    Int.negSucc 11671203786143258, Int.ofNat 2978272543178208, Int.ofNat 2536462244068498, Int.negSucc 3779846057926583, Int.ofNat 2275132098851293, Int.negSucc 252355989146676, Int.negSucc 850870292404586, Int.ofNat 833101850676209,
    Int.negSucc 276175327674709, Int.negSucc 180525283239342, Int.ofNat 275576401956391, Int.negSucc 123782218034135, Int.negSucc 42200751229680, Int.ofNat 91242588696231, Int.negSucc 43869848870548, Int.negSucc 15623523315748,
    Int.ofNat 32446056892484, Int.negSucc 12609844645694, Int.negSucc 10109213497967, Int.ofNat 14902156877265, Int.negSucc 3515700338636, Int.negSucc 6202784825232, Int.ofNat 7669423187920, Int.negSucc 1007539111286,
    Int.negSucc 5121891059298, Int.ofNat 4217244006759, Int.ofNat 126285069907, Int.negSucc 5494822926834, Int.ofNat 5309602299393, Int.ofNat 500427883853, Int.negSucc 5700523598870, Int.ofNat 7028030097931,
    Int.negSucc 645917668853, Int.negSucc 5850431165538, Int.ofNat 7009472211637, Int.negSucc 1375523798020, Int.negSucc 6234616092673, Int.ofNat 4830423518195, Int.ofNat 1308810272558, Int.negSucc 2808515443933,
    Int.ofNat 1536900864472, Int.ofNat 1628765280274, Int.ofNat 308109919223, Int.negSucc 2768629811188, Int.negSucc 3129073681321, Int.ofNat 4319266336261, Int.ofNat 4977705528960, Int.negSucc 2900569292206,
    Int.negSucc 4457232469318, Int.negSucc 80591268251, Int.ofNat 3340588838529, Int.ofNat 4233138319891, Int.ofNat 1775598411079, Int.negSucc 1270995102172, Int.negSucc 2424705297253, Int.negSucc 2335696131213,
    Int.negSucc 1581948141366, Int.negSucc 831215922549, Int.negSucc 380454742783, Int.negSucc 139909605524, Int.negSucc 47367693595, Int.negSucc 13081250905, Int.negSucc 3354749862, Int.negSucc 715856914
],
  [
    Int.negSucc 72610764366886002, Int.ofNat 150623911409039956, Int.negSucc 165386067875067625, Int.ofNat 185381048085712265, Int.negSucc 204461862375884219, Int.ofNat 215673095083696482, Int.negSucc 212960692095755427, Int.ofNat 193068058493782907,
    Int.negSucc 156977726041853256, Int.ofNat 110183788725344426, Int.negSucc 61361046184534778, Int.ofNat 19691187552513054, Int.ofNat 8184711551840586, Int.negSucc 20263054305060856, Int.ofNat 19371183733611158, Int.negSucc 11404788233264698,
    Int.ofNat 2558029223748238, Int.ofNat 3070600255027866, Int.negSucc 4427878760415349, Int.ofNat 2859073663129550, Int.negSucc 549134507726636, Int.negSucc 902437790039047, Int.ofNat 1087749585363163, Int.negSucc 508902179816591,
    Int.negSucc 104814290821928, Int.ofNat 340971500797643, Int.negSucc 224357592464676, Int.ofNat 4113551133601, Int.ofNat 112126417544960, Int.negSucc 89372455894958, Int.ofNat 7884481114967, Int.ofNat 42637284849779,
    Int.negSucc 37540683845566, Int.ofNat 6463282947241, Int.ofNat 16245832457174, Int.negSucc 15689388592750, Int.ofNat 5269352090342, Int.ofNat 3038695301616, Int.negSucc 3743802271322, Int.ofNat 1143832332378,
    Int.negSucc 921509148064, Int.ofNat 2193495317539, Int.negSucc 3129736910058, Int.ofNat 575084998938, Int.ofNat 2718177830014, Int.negSucc 4303076177326, Int.ofNat 2954793003464, Int.ofNat 1764950050955,
    Int.negSucc 2536649075931, Int.ofNat 1894343476060, Int.negSucc 684144167806, Int.negSucc 732157654805, Int.negSucc 631492217897, Int.negSucc 879809222513, Int.ofNat 3960314276411, Int.negSucc 1291351462079,
    Int.negSucc 3151956168830, Int.ofNat 5781457452982, Int.ofNat 259423614931, Int.negSucc 7442234274376, Int.ofNat 1003602748606, Int.ofNat 6084326714634, Int.ofNat 1251555196443, Int.negSucc 2670664219602,
    Int.negSucc 3545529718849, Int.negSucc 76553956912, Int.ofNat 4482972280104, Int.ofNat 3910936781802, Int.ofNat 789701672138, Int.negSucc 1539475033420, Int.negSucc 2614931767668, Int.negSucc 2205801838652,
    Int.negSucc 1373034714031, Int.negSucc 714878520199, Int.negSucc 293044764295, Int.negSucc 109957993172, Int.negSucc 33038043624, Int.negSucc 9275569201, Int.negSucc 2125793928, Int.negSucc 446177376
],
  [
    Int.ofNat 103094855708502987, Int.negSucc 205476293688382409, Int.ofNat 202702191718415443, Int.negSucc 196168463264206098, Int.ofNat 183698983420705861, Int.negSucc 163511309674338208, Int.ofNat 135170562271477852, Int.negSucc 100293968287115345,
    Int.ofNat 62656167826487087, Int.negSucc 27457235243621479, Int.negSucc 131651062617892, Int.ofNat 16673564194153497, Int.negSucc 21671837178446707, Int.ofNat 17695431521965152, Int.negSucc 9266120398946819, Int.ofNat 1031233075888751,
    Int.ofNat 3942237424487058, Int.negSucc 4931881937943290, Int.ofNat 3173428678466148, Int.negSucc 673841360871890, Int.negSucc 995736705921918, Int.ofNat 1328390625527914, Int.negSucc 744380517252333, Int.negSucc 1886804110337,
    Int.ofNat 385952714901707, Int.negSucc 336562690814411, Int.ofNat 86265851403955, Int.ofNat 101584256133447, Int.negSucc 125570511774782, Int.ofNat 43564110215559, Int.ofNat 35097545860907, Int.negSucc 50996587171160,
    Int.ofNat 18828493449412, Int.ofNat 16844278317795, Int.negSucc 25937200649974, Int.ofNat 12361393722107, Int.ofNat 5697201468719, Int.negSucc 12135064465278, Int.ofNat 8052662525993, Int.ofNat 215760244194,
    Int.negSucc 5149738384168, Int.ofNat 3402675479883, Int.negSucc 213557754868, Int.negSucc 3557187935387, Int.ofNat 3373804956859, Int.ofNat 1250431097776, Int.negSucc 4153877499246, Int.ofNat 5263371491218,
    Int.negSucc 209733128142, Int.negSucc 6085543264933, Int.ofNat 6785821348619, Int.negSucc 1237967255722, Int.negSucc 7038810686372, Int.ofNat 7086015893384, Int.ofNat 1002149251581, Int.negSucc 5566107066650,
    Int.ofNat 4483763247313, Int.ofNat 2401699252573, Int.negSucc 4135915180017, Int.negSucc 1983718357508, Int.ofNat 765413972543, Int.ofNat 4120157935420, Int.ofNat 2721815000493, Int.negSucc 4327194955862,
    Int.negSucc 3828716360857, Int.ofNat 2270607789272, Int.ofNat 4374099328116, Int.ofNat 3205291627069, Int.ofNat 373071244394, Int.negSucc 2177444834510, Int.negSucc 2587037625201, Int.negSucc 2015045316025,
    Int.negSucc 1214246664988, Int.negSucc 562582307130, Int.negSucc 235465455183, Int.negSucc 77379444373, Int.negSucc 23864533092, Int.negSucc 5885987691, Int.negSucc 1345777656, Int.negSucc 254641162
],
  [
    Int.negSucc 62877024640159641, Int.ofNat 123303258866750107, Int.negSucc 115898570665478672, Int.ofNat 103495032648381195, Int.negSucc 86322317988043751, Int.ofNat 65233586239435868, Int.negSucc 41941481239191014, Int.ofNat 18998955364769751,
    Int.ofNat 617849770309366, Int.negSucc 14252228243636492, Int.ofNat 20431956025169520, Int.negSucc 19458679031948968, Int.ofNat 13414829069561400, Int.negSucc 5462644055245407, Int.negSucc 1296515951853637, Int.ofNat 4916362282906665,
    Int.negSucc 5129205485361280, Int.ofNat 3090365874314119, Int.negSucc 533464112637630, Int.negSucc 1165070791401627, Int.ofNat 1526681548253072, Int.negSucc 918700911574670, Int.ofNat 76012391166216, Int.ofNat 427524681401878,
    Int.negSucc 443845048549991, Int.ofNat 175969972457441, Int.ofNat 81735796344238, Int.negSucc 166308445012163, Int.ofNat 97293855309945, Int.ofNat 8004237530675, Int.negSucc 59317858785616, Int.ofNat 42603611525869,
    Int.negSucc 740017982621, Int.negSucc 22413358344769, Int.ofNat 18360492900545, Int.negSucc 403257547941, Int.negSucc 8708875759888, Int.ofNat 6103018103747, Int.ofNat 1525690593563, Int.negSucc 5619698692534,
    Int.ofNat 1145902563343, Int.ofNat 4500350201297, Int.negSucc 6759185602464, Int.ofNat 2617957096231, Int.ofNat 4954512460430, Int.negSucc 8309328083993, Int.ofNat 5395435028832, Int.ofNat 3221701680484,
    Int.negSucc 7655721260315, Int.ofNat 5627489717768, Int.ofNat 585526714401, Int.negSucc 6273587874581, Int.ofNat 3325963651398, Int.ofNat 1371766499700, Int.negSucc 548555763228, Int.ofNat 533943476011,
    Int.negSucc 1106070731304, Int.ofNat 3001503968005, Int.negSucc 684673899045, Int.negSucc 6351253722569, Int.ofNat 2976266139271, Int.ofNat 6993979577315, Int.negSucc 1618068851018, Int.negSucc 4618023806533,
    Int.negSucc 1423171930928, Int.ofNat 2195952335742, Int.ofNat 4759780264973, Int.ofNat 2807348220745, Int.negSucc 753531897800, Int.negSucc 2329850603527, Int.negSucc 2568021801423, Int.negSucc 1842395342347,
    Int.negSucc 985250682193, Int.negSucc 463848391212, Int.negSucc 167929913860, Int.negSucc 57126385079, Int.negSucc 15206068061, Int.negSucc 3797022629, Int.negSucc 766476497, Int.negSucc 136886935
],
  [
    Int.ofNat 17837253522707884, Int.negSucc 33965944809069361, Int.ofNat 28998793033539712, Int.negSucc 21267928871088069, Int.ofNat 11644036540307927, Int.negSucc 1374602622116930, Int.negSucc 8017832484749379, Int.ofNat 14987542154708417,
    Int.negSucc 18341115609880726, Int.ofNat 17636058541823171, Int.negSucc 13422760939783431, Int.ofNat 7179520219280136, Int.negSucc 876092495218810, Int.negSucc 3692312836982435, Int.ofNat 5544690791647855, Int.negSucc 4805653399072657,
    Int.ofNat 2524347456757814, Int.negSucc 88588063181292, Int.negSucc 1427621502241874, Int.ofNat 1677570565223474, Int.negSucc 1010855600323497, Int.ofNat 109432751693469, Int.ofNat 463981391445478, Int.negSucc 528357493818703,
    Int.ofNat 253866187275331, Int.ofNat 54152205518561, Int.negSucc 192950680551124, Int.ofNat 142882722688936, Int.negSucc 17302102865566, Int.negSucc 67496064539882, Int.ofNat 69783029126095, Int.negSucc 20727697284153,
    Int.negSucc 22479072053601, Int.ofNat 33458138844883, Int.negSucc 16830678916552, Int.negSucc 2897237429347, Int.ofNat 11222527688743, Int.negSucc 8244679363263, Int.ofNat 2155216820281, Int.ofNat 681374217376,
    Int.negSucc 470012570254, Int.negSucc 786023310082, Int.negSucc 508104221539, Int.ofNat 1622269923875, Int.negSucc 2111071632368, Int.ofNat 2451373887255, Int.ofNat 239927260950, Int.negSucc 514224465803,
    Int.ofNat 1706028288995, Int.negSucc 3716930566830, Int.ofNat 2262825240940, Int.ofNat 552596278703, Int.negSucc 5027340814440, Int.ofNat 6030145287698, Int.ofNat 967824906441, Int.negSucc 6464834048495,
    Int.ofNat 5924293596893, Int.ofNat 2614900488172, Int.negSucc 7939152639894, Int.negSucc 276331696590, Int.ofNat 5294745124716, Int.ofNat 2206147428592, Int.negSucc 794116163398, Int.negSucc 4186450117859,
    Int.negSucc 1859606205025, Int.ofNat 4267219627623, Int.ofNat 4546740171511, Int.ofNat 1505924054913, Int.negSucc 1095025062404, Int.negSucc 2711507635835, Int.negSucc 2445951136910, Int.negSucc 1562276730813,
    Int.negSucc 836838750522, Int.negSucc 337149451029, Int.negSucc 127136877802, Int.negSucc 36664154340, Int.negSucc 10028102975, Int.negSucc 2162339190, Int.negSucc 420132432, Int.negSucc 68716183
],
  [
    Int.ofNat 3640262514719775, Int.negSucc 7818704591864607, Int.ofNat 9304854262686602, Int.negSucc 11357449071348751, Int.ofNat 13404052819205139, Int.negSucc 14768164877397163, Int.ofNat 14831779928953126, Int.negSucc 13208975015965779,
    Int.ofNat 9926992201277926, Int.negSucc 5493097408582985, Int.ofNat 826425094946678, Int.ofNat 3008209817821426, Int.negSucc 5152220837033910, Int.ofNat 5289844680946866, Int.negSucc 3771067995383706, Int.ofNat 1468671790919665,
    Int.ofNat 606278584014942, Int.negSucc 1730823942579867, Int.ofNat 1734374577865152, Int.negSucc 973766012279748, Int.ofNat 50900233607254, Int.ofNat 532814097224879, Int.negSucc 607490387291293, Int.ofNat 323568160399324,
    Int.ofNat 23061225554531, Int.negSucc 208502325443197, Int.ofNat 185905460831076, Int.negSucc 53537584551701, Int.negSucc 57988566124987, Int.ofNat 82521320424077, Int.negSucc 37793602532981, Int.negSucc 17239060641667,
    Int.ofNat 39216483998413, Int.negSucc 24264359605333, Int.negSucc 1970333623857, Int.ofNat 17794017625463, Int.negSucc 14068215456692, Int.ofNat 2076847099284, Int.ofNat 6729493132031, Int.negSucc 7751236234073,
    Int.ofNat 466131333896, Int.ofNat 5005276028369, Int.negSucc 6054710989344, Int.ofNat 1794196449916, Int.ofNat 6135340612614, Int.negSucc 8174726330079, Int.ofNat 4346117263369, Int.ofNat 4409558342255,
    Int.negSucc 10087098542332, Int.ofNat 6704453437266, Int.ofNat 2464705149022, Int.negSucc 10187981828917, Int.ofNat 6425413227722, Int.ofNat 3527217803149, Int.negSucc 5899568137465, Int.ofNat 3222661854155,
    Int.ofNat 1857645511161, Int.negSucc 2422035467531, Int.negSucc 1041945132026, Int.negSucc 1945019848750, Int.ofNat 3583167877962, Int.ofNat 5280984950471, Int.negSucc 3928995918016, Int.negSucc 5072066095871,
    Int.ofNat 1536566055486, Int.ofNat 4174966835944, Int.ofNat 3842715470296, Int.ofNat 1090719281874, Int.negSucc 2085292574202, Int.negSucc 2726160002316, Int.negSucc 2215612148672, Int.negSucc 1373007254799,
    Int.negSucc 624530926841, Int.negSucc 262671167886, Int.negSucc 82496401462, Int.negSucc 24799726894, Int.negSucc 5722790022, Int.negSucc 1212520590, Int.negSucc 210041153, Int.negSucc 28988936
],
  [
    Int.negSucc 5139752018179777, Int.ofNat 10201310776706417, Int.negSucc 9920034028880296, Int.ofNat 9313365160405426, Int.negSucc 8227318906863635, Int.ofNat 6547217099327611, Int.negSucc 4273716594655386, Int.ofNat 1584646786993016,
    Int.ofNat 1154181048163130, Int.negSucc 3450400075860646, Int.ofNat 4822699966083487, Int.negSucc 4976049316332177, Int.ofNat 3944369138595974, Int.negSucc 2123095335075633, Int.ofNat 151115141432919, Int.ofNat 1326844068138883,
    Int.negSucc 1914080059659781, Int.ofNat 1609474028922168, Int.negSucc 765709916911431, Int.negSucc 112923260191253, Int.ofNat 629355026722636, Int.negSucc 658570087834038, Int.ofNat 348917740028841, Int.ofNat 23441766838243,
    Int.negSucc 237516219647221, Int.ofNat 230987705612458, Int.negSucc 91781907195196, Int.negSucc 47539658744796, Int.ofNat 99472428207457, Int.negSucc 65937740452271, Int.ofNat 2954725560208, Int.ofNat 36727554452033,
    Int.negSucc 33618860084124, Int.ofNat 10026444876015, Int.ofNat 10565887337960, Int.negSucc 13014145461303, Int.ofNat 3569540697201, Int.ofNat 3808547862047, Int.negSucc 4299239535409, Int.negSucc 2227137194104,
    Int.ofNat 6811054446366, Int.negSucc 4967563928869, Int.negSucc 1824220873355, Int.ofNat 8220724491782, Int.negSucc 8126062163469, Int.ofNat 2447168596314, Int.ofNat 6291996774294, Int.negSucc 8141271403537,
    Int.ofNat 3902581928611, Int.ofNat 1325032732856, Int.negSucc 5679062677911, Int.ofNat 3394303266420, Int.ofNat 46297526879, Int.ofNat 788443852519, Int.ofNat 1561348881591, Int.negSucc 4107274467957,
    Int.ofNat 3884981860401, Int.ofNat 2004062563549, Int.negSucc 8389696656281, Int.ofNat 1606511624877, Int.ofNat 8285304934121, Int.negSucc 909661109642, Int.negSucc 4385965305995, Int.negSucc 2075294740297,
    Int.ofNat 1145580063894, Int.ofNat 5075410728520, Int.ofNat 3552235190463, Int.negSucc 496543867435, Int.negSucc 2294688758816, Int.negSucc 2750210870421, Int.negSucc 2025401771184, Int.negSucc 1062973046109,
    Int.negSucc 502554678170, Int.negSucc 173109803970, Int.negSucc 57425132408, Int.negSucc 14217898397, Int.negSucc 3293722488, Int.negSucc 604599219, Int.negSucc 90751261, Int.negSucc 12410670
]
]

private def c2_HH_4_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 497631347696799, Int.negSucc 847766099950099, Int.ofNat 411516894911215, Int.ofNat 297367768920795, Int.negSucc 1227738081844342, Int.ofNat 2283760360699437, Int.negSucc 3305452695469406, Int.ofNat 4089491944101795,
    Int.negSucc 4419266325947084, Int.ofNat 4141421742115539, Int.negSucc 3227848812602651, Int.ofNat 1833642586952586, Int.negSucc 273913497866084, Int.negSucc 1051210225364476, Int.ofNat 1804930153872454, Int.negSucc 1839852786882086,
    Int.ofNat 1269312891389329, Int.negSucc 414127252517750, Int.negSucc 340832474266379, Int.ofNat 718232940387703, Int.negSucc 662177471630361, Int.ofNat 321926559632358, Int.ofNat 51851438616166, Int.negSucc 264441150799499,
    Int.ofNat 256427896139092, Int.negSucc 108643727950852, Int.negSucc 47201665826877, Int.ofNat 117193296274119, Int.negSucc 88488702786869, Int.ofNat 15710216057093, Int.ofNat 41334670210328, Int.negSucc 50841223290907,
    Int.ofNat 25720087402016, Int.ofNat 5091903092695, Int.negSucc 19653613003338, Int.ofNat 15854701718341, Int.negSucc 4368449056520, Int.negSucc 3276348915742, Int.ofNat 3940628662769, Int.negSucc 1378200263572,
    Int.negSucc 1762022785800, Int.ofNat 792077709072, Int.ofNat 1192030685046, Int.negSucc 2368283869654, Int.ofNat 4243223873916, Int.negSucc 1315860501978, Int.negSucc 1485356203830, Int.ofNat 4367594892411,
    Int.negSucc 6546483509683, Int.ofNat 2348784157209, Int.ofNat 4305020112187, Int.negSucc 8704521864327, Int.ofNat 5687901162167, Int.ofNat 4571497046708, Int.negSucc 8787405346325, Int.ofNat 4840896421121,
    Int.ofNat 4399340194095, Int.negSucc 8047753471108, Int.negSucc 583192400703, Int.ofNat 4601414988754, Int.ofNat 2115240654477, Int.ofNat 825220939880, Int.negSucc 4295038373949, Int.negSucc 3254112103258,
    Int.ofNat 4247077018126, Int.ofNat 5000450515796, Int.ofNat 1829703649247, Int.negSucc 859265687078, Int.negSucc 2859782893079, Int.negSucc 2633454207740, Int.negSucc 1651734150379, Int.negSucc 886944236816,
    Int.negSucc 338345893131, Int.negSucc 124439114517, Int.negSucc 33171579362, Int.negSucc 8427320460, Int.negSucc 1640716395, Int.negSucc 268454903, Int.negSucc 38567325, Int.negSucc 3179485
],
  [
    Int.ofNat 1714925534049683, Int.negSucc 3454932562724012, Int.ofNat 3520074920470385, Int.negSucc 3588665591371596, Int.ofNat 3605611356874377, Int.negSucc 3497431033178005, Int.ofNat 3191306482050119, Int.negSucc 2632619118779498,
    Int.ofNat 1816341321333520, Int.negSucc 807935445685987, Int.negSucc 248902343311933, Int.ofNat 1155345611235651, Int.negSucc 1713632593928735, Int.ofNat 1796382906303116, Int.negSucc 1411839948339020, Int.ofNat 713720246866130,
    Int.ofNat 39197976487124, Int.negSucc 588957425900478, Int.ofNat 777067383116829, Int.negSucc 612406222024498, Int.ofNat 246838245609008, Int.ofNat 108560423515612, Int.negSucc 294739174878902, Int.ofNat 272879961741405,
    Int.negSucc 118343464221410, Int.negSucc 44254258888074, Int.ofNat 122799203684475, Int.negSucc 100662411612892, Int.ofNat 24907036191121, Int.ofNat 39569738628177, Int.negSucc 56345197043278, Int.ofNat 31781863734076,
    Int.ofNat 5218278665950, Int.negSucc 24247334999225, Int.ofNat 21254371959209, Int.negSucc 4554558909216, Int.negSucc 9135142723480, Int.ofNat 10097251386934, Int.negSucc 3755937038018, Int.negSucc 5988373641918,
    Int.ofNat 8888397594847, Int.negSucc 3586675859882, Int.negSucc 4043979076648, Int.ofNat 10932956470407, Int.negSucc 8522755549961, Int.negSucc 545412905406, Int.ofNat 10148268173299, Int.negSucc 11909846448402,
    Int.ofNat 3649225700559, Int.ofNat 6915220568082, Int.negSucc 12135551617077, Int.ofNat 5058489395064, Int.ofNat 6064032009167, Int.negSucc 6454920917618, Int.ofNat 2579356114705, Int.ofNat 1197919402246,
    Int.negSucc 2009691976327, Int.ofNat 706864036652, Int.negSucc 3547016786814, Int.ofNat 2421277827515, Int.ofNat 7257221301252, Int.negSucc 3651026951398, Int.negSucc 6078427139625, Int.ofNat 1428130361366,
    Int.ofNat 4117562629230, Int.ofNat 4134728257322, Int.ofNat 1488339342074, Int.negSucc 2216252785681, Int.negSucc 2901601191149, Int.negSucc 2319358225933, Int.negSucc 1435251463649, Int.negSucc 614707296804,
    Int.negSucc 252078331539, Int.negSucc 72681475817, Int.negSucc 20318646750, Int.negSucc 4201470266, Int.negSucc 751266893, Int.negSucc 113352000, Int.negSucc 10173377, Int.negSucc 1110484
],
  [
    Int.negSucc 885263157387100, Int.ofNat 1728143990031962, Int.negSucc 1598081934842760, Int.ofNat 1373092814406463, Int.negSucc 1045886314596828, Int.ofNat 616535921443628, Int.negSucc 100986406739006, Int.negSucc 459928961499716,
    Int.ofNat 998093507725951, Int.negSucc 1422568718487993, Int.ofNat 1640392187914238, Int.negSucc 1583431820351224, Int.ofNat 1243701150363761, Int.negSucc 689149022487920, Int.ofNat 61598953625348, Int.ofNat 467123634948524,
    Int.negSucc 751335907354583, Int.ofNat 734378388322016, Int.negSucc 470575566650143, Int.ofNat 103142611980162, Int.ofNat 201843610816764, Int.negSucc 333696713479936, Int.ofNat 276683383248359, Int.negSucc 109899041349528,
    Int.negSucc 57001068072034, Int.ofNat 138047414163110, Int.negSucc 118412023386200, Int.ofNat 40879078590102, Int.ofNat 32931155703616, Int.negSucc 59680728028834, Int.ofNat 42862331072127, Int.negSucc 5846662771377,
    Int.negSucc 18438840730651, Int.ofNat 20376086492227, Int.negSucc 8002199191348, Int.negSucc 5135416575835, Int.ofNat 6695481672939, Int.negSucc 619967701016, Int.negSucc 6459748354364, Int.ofNat 7449490469815,
    Int.negSucc 1030352541686, Int.negSucc 7132677765509, Int.ofNat 10669458513976, Int.negSucc 6156579684608, Int.negSucc 1592625155831, Int.ofNat 9536482666777, Int.negSucc 8923275386464, Int.ofNat 2064233079280,
    Int.ofNat 2936437208348, Int.negSucc 6523436881189, Int.ofNat 4711488071476, Int.negSucc 466836651169, Int.negSucc 214453188887, Int.ofNat 3823661383802, Int.negSucc 6005967506700, Int.ofNat 2880791588421,
    Int.ofNat 4772471405348, Int.negSucc 9462286431106, Int.ofNat 358707611541, Int.ofNat 9599769982030, Int.negSucc 935548835584, Int.negSucc 4534450548143, Int.negSucc 1985908312259, Int.ofNat 568881652346,
    Int.ofNat 5341133289245, Int.ofNat 4034065403144, Int.negSucc 650324438488, Int.negSucc 2452939520136, Int.negSucc 2892386305184, Int.negSucc 2109086359517, Int.negSucc 1034875122361, Int.negSucc 476471516381,
    Int.negSucc 149512668116, Int.negSucc 46172086215, Int.negSucc 10159802753, Int.negSucc 1990925597, Int.negSucc 315474849, Int.negSucc 30898745, Int.negSucc 3509131, Int.ofNat 0
],
  [
    Int.negSucc 381381572818616, Int.ofNat 790528062347245, Int.negSucc 868313464490880, Int.ofNat 989661436588056, Int.negSucc 1135592088710735, Int.ofNat 1283589509353607, Int.negSucc 1398004122331297, Int.ofNat 1441943763015651,
    Int.negSucc 1375876672894418, Int.ofNat 1175634616427862, Int.negSucc 839599182247613, Int.ofNat 402948743206178, Int.ofNat 62963643168783, Int.negSucc 463657974864517, Int.ofNat 705452532214968, Int.negSucc 734878245006525,
    Int.ofNat 556822662398890, Int.negSucc 249851598614784, Int.negSucc 71308250510879, Int.ofNat 288464026984031, Int.negSucc 341755951561117, Int.ofNat 241460637768060, Int.negSucc 65652662013820, Int.negSucc 89313588137733,
    Int.ofNat 156891041811954, Int.negSucc 125772271551684, Int.ofNat 41034917941227, Int.ofNat 39979725166849, Int.negSucc 73282221332421, Int.ofNat 56963721932179, Int.negSucc 15652499088646, Int.negSucc 18941994258147,
    Int.ofNat 29480752439808, Int.negSucc 19329834744230, Int.ofNat 3244606480236, Int.ofNat 6935245983566, Int.negSucc 7044613266058, Int.ofNat 1330322218528, Int.ofNat 2218660240168, Int.negSucc 3276122884765,
    Int.negSucc 245217538889, Int.ofNat 4472661526576, Int.negSucc 4596982521976, Int.ofNat 4522022182003, Int.ofNat 681998444965, Int.negSucc 5838266893469, Int.ofNat 7271032053882, Int.negSucc 6112118237097,
    Int.negSucc 1251725861993, Int.ofNat 9034211355077, Int.negSucc 10162686415204, Int.ofNat 2777462868181, Int.ofNat 8880263272526, Int.negSucc 10235445783919, Int.ofNat 2727745741774, Int.ofNat 6446764170227,
    Int.negSucc 8544402389392, Int.negSucc 616627878515, Int.ofNat 5094211720515, Int.ofNat 1225580292564, Int.ofNat 1518689641169, Int.negSucc 4003081175691, Int.negSucc 4199012928417, Int.ofNat 4629483870732,
    Int.ofNat 5500354963961, Int.ofNat 1641563869350, Int.negSucc 994854963533, Int.negSucc 3098612433194, Int.negSucc 2768858003005, Int.negSucc 1606839184357, Int.negSucc 837935876470, Int.negSucc 288547039277,
    Int.negSucc 98873996580, Int.negSucc 23212068507, Int.negSucc 5000538631, Int.negSucc 832345528, Int.negSucc 89198394, Int.negSucc 10527394, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 583695647915835, Int.negSucc 1161616064655395, Int.ofNat 1140033994171106, Int.negSucc 1098204537555740, Int.ofNat 1024333059329418, Int.negSucc 909492470074018, Int.ofNat 742040369134685, Int.negSucc 520696636743933,
    Int.ofNat 249980248308259, Int.ofNat 46443079711237, Int.negSucc 334589172828872, Int.ofNat 564827154305264, Int.negSucc 691888266683497, Int.ofNat 681440625974548, Int.negSucc 533361464647577, Int.ofNat 283388268197947,
    Int.negSucc 2578409934723, Int.negSucc 226413147426180, Int.ofNat 338463572989818, Int.negSucc 311520068224892, Int.ofNat 178583906259406, Int.negSucc 9364241155517, Int.negSucc 119072971530451, Int.ofNat 160516787838821,
    Int.negSucc 116493146929345, Int.ofNat 28395612777341, Int.ofNat 48423320772191, Int.negSucc 78181592353223, Int.ofNat 58318868368441, Int.negSucc 12870862814269, Int.negSucc 23813980945596, Int.ofNat 36206283857211,
    Int.negSucc 22554152067641, Int.ofNat 1104160528582, Int.ofNat 12879174631058, Int.negSucc 14358253791162, Int.ofNat 3381295450223, Int.ofNat 6268337345544, Int.negSucc 10519714280484, Int.ofNat 6448683751210,
    Int.ofNat 4413556532912, Int.negSucc 11029921082088, Int.ofNat 11836379825363, Int.negSucc 3437287830410, Int.negSucc 8473777680954, Int.ofNat 14856596327815, Int.negSucc 10273736599852, Int.negSucc 2502525063391,
    Int.ofNat 12200002928592, Int.negSucc 12828766931688, Int.ofNat 2263143831951, Int.ofNat 9854465557034, Int.negSucc 7974895825026, Int.ofNat 1621953253757, Int.ofNat 2059163863112, Int.negSucc 3207310904495,
    Int.ofNat 2265183106752, Int.negSucc 3374985739933, Int.ofNat 823224606256, Int.ofNat 8550195832238, Int.negSucc 3526317748261, Int.negSucc 7237390731479, Int.ofNat 2091050481567, Int.ofNat 4585914508444,
    Int.ofNat 4004713356565, Int.ofNat 1424886388604, Int.negSucc 2635312853385, Int.negSucc 3148544525946, Int.negSucc 2284453317109, Int.negSucc 1365031500897, Int.negSucc 521797121818, Int.negSucc 199423407808,
    Int.negSucc 50121656746, Int.negSucc 11911651653, Int.negSucc 2083839807, Int.negSucc 245040678, Int.negSucc 30022570, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 78503865327328, Int.ofNat 142618078683429, Int.negSucc 98228385429228, Int.ofNat 26101675175196, Int.ofNat 72883499581586, Int.negSucc 192222277085115, Int.ofNat 324350728759279, Int.negSucc 453635678684064,
    Int.ofNat 562613332262951, Int.negSucc 627743676900243, Int.ofNat 629712724441798, Int.negSucc 553950255173748, Int.ofNat 402721060930303, Int.negSucc 195633133000639, Int.negSucc 27818863741650, Int.ofNat 217412586507698,
    Int.negSucc 327781600453124, Int.ofNat 332046629436805, Int.negSucc 239897081128252, Int.ofNat 89013519689712, Int.ofNat 58525296266071, Int.negSucc 152079640636175, Int.ofNat 163122782187044, Int.negSucc 104905451547725,
    Int.ofNat 17239793771529, Int.ofNat 54692263542310, Int.negSucc 78923004451952, Int.ofNat 59585776079668, Int.negSucc 15255824264093, Int.negSucc 20310965757175, Int.ofNat 32680100679890, Int.negSucc 21962696460912,
    Int.ofNat 1469644115285, Int.ofNat 10409566350123, Int.negSucc 10740235470107, Int.ofNat 644991494668, Int.ofNat 8837437542032, Int.negSucc 9944041504481, Int.ofNat 3264480720989, Int.ofNat 7186325662891,
    Int.negSucc 13324405250256, Int.ofNat 10860538646102, Int.negSucc 490814753846, Int.negSucc 8702875777840, Int.ofNat 13498494711594, Int.negSucc 8511356883756, Int.negSucc 2477086195323, Int.ofNat 7606698214341,
    Int.negSucc 8549800848572, Int.ofNat 4730278381371, Int.ofNat 2188423454593, Int.negSucc 3657299304166, Int.ofNat 5543042798096, Int.negSucc 5561619254695, Int.ofNat 101295820452, Int.ofNat 7314843147784,
    Int.negSucc 9403377724636, Int.negSucc 1216434353140, Int.ofNat 11418102967888, Int.negSucc 1438410004151, Int.negSucc 5786961588195, Int.negSucc 1066642437343, Int.ofNat 874391877187, Int.ofNat 5496257182520,
    Int.ofNat 4190591529278, Int.negSucc 1309814319239, Int.negSucc 2886746554518, Int.negSucc 2939561941926, Int.negSucc 2045791252901, Int.negSucc 882473681334, Int.negSucc 378467727418, Int.negSucc 102296593424,
    Int.negSucc 26924033387, Int.negSucc 4954604468, Int.negSucc 641305418, Int.negSucc 81489833, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 253791426893326, Int.ofNat 511027130936044, Int.negSucc 521741521668705, Int.ofNat 535165660390070, Int.negSucc 547765715413617, Int.ofNat 550742164379304, Int.negSucc 537800239965255, Int.ofNat 498062068212448,
    Int.negSucc 427318207123578, Int.ofNat 319777750224102, Int.negSucc 182883812934926, Int.ofNat 25651112737944, Int.ofNat 126527432243643, Int.negSucc 250889914750003, Int.ofNat 317335497400608, Int.negSucc 313418538256087,
    Int.ofNat 236674794543649, Int.negSucc 111566133200783, Int.negSucc 25663160502697, Int.ofNat 131926245390934, Int.negSucc 175426715512957, Int.ofNat 150899317120290, Int.negSucc 75029622299468, Int.negSucc 11145017804907,
    Int.ofNat 74018923029460, Int.negSucc 89354495067172, Int.ofNat 63351275380582, Int.negSucc 17150784349949, Int.negSucc 22332977183944, Int.ofNat 37524197869587, Int.negSucc 29628879413537, Int.ofNat 10120588729867,
    Int.ofNat 6188536083697, Int.negSucc 10744227435375, Int.ofNat 5969239160909, Int.ofNat 1385927911498, Int.negSucc 5855006171296, Int.ofNat 2880107356111, Int.ofNat 2086580185382, Int.negSucc 6436028057360,
    Int.ofNat 8450345719211, Int.negSucc 3139165426284, Int.negSucc 1362676869504, Int.ofNat 6794703880424, Int.negSucc 9933900331797, Int.ofNat 5799323695485, Int.negSucc 202892798899, Int.negSucc 7187096245245,
    Int.ofNat 11891804468647, Int.negSucc 7425823070519, Int.negSucc 2871567105259, Int.ofNat 12842394583631, Int.negSucc 10010895171832, Int.negSucc 1020416629231, Int.ofNat 9424571928908, Int.negSucc 9158620550678,
    Int.negSucc 1527012014871, Int.ofNat 7500461809469, Int.negSucc 64104004593, Int.ofNat 475379683963, Int.negSucc 3139196689165, Int.negSucc 4411377893322, Int.ofNat 5342100999733, Int.ofNat 6118425120271,
    Int.ofNat 790572036741, Int.negSucc 1648363887151, Int.negSucc 3355164646847, Int.negSucc 2789656710827, Int.negSucc 1391821545242, Int.negSucc 674738699031, Int.negSucc 197311968717, Int.negSucc 57764721579,
    Int.negSucc 11195549316, Int.negSucc 1600582865, Int.negSucc 210749569, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 163861377468196, Int.negSucc 323122154939676, Int.ofNat 306464687832712, Int.negSucc 279140931367101, Int.ofNat 237432514419003, Int.negSucc 182454480363518, Int.ofNat 112081633535368, Int.negSucc 30066395612614,
    Int.negSucc 60317938266673, Int.ofNat 149616008237548, Int.negSucc 227163630825053, Int.ofNat 279405970231191, Int.negSucc 294019007270115, Int.ofNat 264384494574005, Int.negSucc 190880624536631, Int.ofNat 87590165195934,
    Int.ofNat 24663804989090, Int.negSucc 116430388632142, Int.ofNat 165526133665632, Int.negSucc 159003511730164, Int.ofNat 104413754762695, Int.negSucc 24674651511726, Int.negSucc 49215889235054, Int.ofNat 90051190163932,
    Int.negSucc 88095516712659, Int.ofNat 51512154291916, Int.negSucc 2491982780346, Int.negSucc 33798023932503, Int.ofNat 46032295480220, Int.negSucc 32222132326751, Int.ofNat 8636321046634, Int.ofNat 11750324363378,
    Int.negSucc 19160104736476, Int.ofNat 11692050283856, Int.negSucc 811867064655, Int.negSucc 9909954806804, Int.ofNat 11124479130408, Int.negSucc 4119422702404, Int.negSucc 4319443143067, Int.ofNat 13219445788227,
    Int.negSucc 12234176809223, Int.ofNat 4314583811013, Int.ofNat 6998107289535, Int.negSucc 16004803821203, Int.ofNat 14379202437464, Int.negSucc 2690862737511, Int.negSucc 11488657722709, Int.ofNat 16650835460088,
    Int.negSucc 10073691699182, Int.negSucc 3876629526786, Int.ofNat 15192385833475, Int.negSucc 9143068104208, Int.negSucc 1710729128435, Int.ofNat 5573780151858, Int.negSucc 5259359917480, Int.ofNat 2254698948155,
    Int.negSucc 654829332679, Int.negSucc 1068169486590, Int.ofNat 8443485645651, Int.negSucc 3144435903199, Int.negSucc 8525415864378, Int.ofNat 3475182845590, Int.ofNat 5852133016724, Int.ofNat 3197971846976,
    Int.ofNat 665038141612, Int.negSucc 3262461020983, Int.negSucc 3394364624225, Int.negSucc 2038593270551, Int.negSucc 1127232882677, Int.negSucc 359507706594, Int.negSucc 117650712484, Int.negSucc 24056231283,
    Int.negSucc 3813140944, Int.negSucc 519848937, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 54988420902133, Int.negSucc 114092151338173, Int.ofNat 127273659313925, Int.negSucc 147502122347997, Int.ofNat 174106531699572, Int.negSucc 203471512397064, Int.ofNat 232584842457003, Int.negSucc 255908264181388,
    Int.ofNat 268062026098945, Int.negSucc 263189127180052, Int.ofNat 236353172001723, Int.negSucc 186472925036397, Int.ofNat 114902748929025, Int.negSucc 31379685630537, Int.negSucc 53227643359745, Int.ofNat 120287973853762,
    Int.negSucc 157954234391981, Int.ofNat 154545815533180, Int.negSucc 114478650850853, Int.ofNat 48430686274414, Int.ofNat 21121956347486, Int.negSucc 71964381753530, Int.ofNat 90579104613100, Int.negSucc 72264279722845,
    Int.ofNat 33465733992391, Int.ofNat 11023666343884, Int.negSucc 37541980613407, Int.ofNat 41712037142476, Int.negSucc 25192417794305, Int.ofNat 874938696646, Int.ofNat 14828698520794, Int.negSucc 18778902276349,
    Int.ofNat 7851271206185, Int.ofNat 5572803622935, Int.negSucc 13944119181066, Int.ofNat 13056873173201, Int.negSucc 1791263558710, Int.negSucc 10076930592115, Int.ofNat 17161974173374, Int.negSucc 14231257845157,
    Int.ofNat 2626453103938, Int.ofNat 11476434191427, Int.negSucc 17473936873276, Int.ofNat 13808947373257, Int.negSucc 1787787845965, Int.negSucc 12144999487904, Int.ofNat 14076682294617, Int.negSucc 7805166820530,
    Int.negSucc 413512128929, Int.ofNat 8943874743798, Int.negSucc 7490483934285, Int.ofNat 3662669408932, Int.negSucc 1431784417971, Int.negSucc 3663884702351, Int.ofNat 8447847810536, Int.negSucc 7193948272066,
    Int.negSucc 3547317575891, Int.ofNat 13204309427211, Int.negSucc 1747554043928, Int.negSucc 8533552657217, Int.ofNat 767788090684, Int.ofNat 2621209892158, Int.ofNat 5146513657592, Int.ofNat 3686847345809,
    Int.negSucc 2433417278560, Int.negSucc 3543828759728, Int.negSucc 2755633302484, Int.negSucc 1758010969125, Int.negSucc 618271674456, Int.negSucc 227452396012, Int.negSucc 49176232850, Int.negSucc 8678626650,
    Int.negSucc 1224160400, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 118403773299436, Int.ofNat 235050092042877, Int.negSucc 234096661223386, Int.ofNat 228366713476011, Int.negSucc 221038818072112, Int.ofNat 205610762110079, Int.negSucc 184765159946154, Int.ofNat 152298209084483,
    Int.negSucc 111922716920581, Int.ofNat 60164778757285, Int.negSucc 3867262706710, Int.negSucc 55154106062725, Int.ofNat 106558395267652, Int.negSucc 143906616355075, Int.ofNat 158339864912279, Int.negSucc 145425988133389,
    Int.ofNat 107411093960874, Int.negSucc 49567977533548, Int.negSucc 11157984790649, Int.ofNat 63515661620939, Int.negSucc 89293489016199, Int.ofNat 87865074639845, Int.negSucc 58830133543879, Int.ofNat 18512623611802,
    Int.ofNat 18804803326142, Int.negSucc 39871949680018, Int.ofNat 38917076660602, Int.negSucc 23651070578731, Int.ofNat 2450753928445, Int.ofNat 11282906342421, Int.negSucc 13468025267864, Int.ofNat 6322464567161,
    Int.ofNat 4235224900120, Int.negSucc 9740155096414, Int.ofNat 7304848407878, Int.ofNat 108660542625, Int.negSucc 9319806846717, Int.ofNat 13219755163512, Int.negSucc 9313961989780, Int.ofNat 2627131850995,
    Int.ofNat 8119915253322, Int.negSucc 12406975472194, Int.ofNat 10428207913163, Int.negSucc 5831238654987, Int.negSucc 4154683091722, Int.ofNat 9642165108855, Int.negSucc 10040723599892, Int.ofNat 7998109540241,
    Int.ofNat 916925357072, Int.negSucc 9543424149204, Int.ofNat 13165843995036, Int.negSucc 5986016749489, Int.negSucc 6448894459033, Int.ofNat 12360058411193, Int.negSucc 8283830871547, Int.negSucc 4395510425149,
    Int.ofNat 11605769996802, Int.negSucc 941461913022, Int.negSucc 3315089164744, Int.negSucc 1356872288435, Int.negSucc 2987471867675, Int.ofNat 5882339488651, Int.ofNat 6480780133252, Int.negSucc 810935571362,
    Int.negSucc 2867617816859, Int.negSucc 3404153252477, Int.negSucc 2544683550362, Int.negSucc 1002375042530, Int.negSucc 417238638293, Int.negSucc 95669159197, Int.negSucc 18885324804, Int.negSucc 2754360901,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23368638018377, Int.negSucc 43892952754735, Int.ofNat 36363022081026, Int.negSucc 23081196824981, Int.ofNat 5389504700003, Int.ofNat 17689647081923, Int.negSucc 43596048758856, Int.ofNat 72646524802899,
    Int.negSucc 100113618257565, Int.ofNat 125252209662178, Int.negSucc 141207177859325, Int.ofNat 147133447246129, Int.negSucc 136482564305261, Int.ofNat 111413564295880, Int.negSucc 70302503983611, Int.ofNat 21430624893282,
    Int.ofNat 29371317414765, Int.negSucc 70175747787582, Int.ofNat 93054063396033, Int.negSucc 92666819735644, Int.ofNat 69610846815208, Int.negSucc 32650503986391, Int.negSucc 7410295259995, Int.ofNat 37060085278796,
    Int.negSucc 48565801206965, Int.ofNat 41710895939493, Int.negSucc 21149140662044, Int.negSucc 176343081709, Int.ofNat 15596451025272, Int.negSucc 18512302969299, Int.ofNat 11002241817903, Int.negSucc 912001868565,
    Int.negSucc 9019876733030, Int.ofNat 9693193768629, Int.negSucc 5388308542259, Int.negSucc 2347449443749, Int.ofNat 11114947429119, Int.negSucc 11530997786938, Int.ofNat 9289826244564, Int.ofNat 5945146253,
    Int.negSucc 10583168854965, Int.ofNat 14914331551242, Int.negSucc 13859205105908, Int.ofNat 3413343269380, Int.ofNat 10417083484917, Int.negSucc 17996400732487, Int.ofNat 14338246505619, Int.negSucc 782993296281,
    Int.negSucc 13012292871580, Int.ofNat 18632651156517, Int.negSucc 6319252371656, Int.negSucc 8888135326819, Int.ofNat 10934138182115, Int.negSucc 5848639168134, Int.negSucc 1104001811263, Int.ofNat 4990739329321,
    Int.negSucc 2418923368053, Int.ofNat 5156259011507, Int.negSucc 1851008153900, Int.negSucc 8810699419889, Int.ofNat 5095358084842, Int.ofNat 7716693586897, Int.ofNat 1380179589817, Int.negSucc 1079219669575,
    Int.negSucc 3780766951801, Int.negSucc 3386889323323, Int.negSucc 1529241487759, Int.negSucc 725701772083, Int.negSucc 177158333546, Int.negSucc 39320344157, Int.negSucc 5926049211, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 55241969213833, Int.negSucc 111499662975506, Int.ofNat 114085647710357, Int.negSucc 118128254545347, Int.ofNat 122375482185418, Int.negSucc 126297859574800, Int.ofNat 127663901838889, Int.negSucc 125850402133585,
    Int.ofNat 117869077386482, Int.negSucc 103887674886915, Int.ofNat 81256987274133, Int.negSucc 52489339293267, Int.ofNat 17087355784112, Int.ofNat 18939298325107, Int.negSucc 53015472749354, Int.ofNat 77355566060308,
    Int.negSucc 88587376885584, Int.ofNat 83076267510483, Int.negSucc 61385758217456, Int.ofNat 29831656286447, Int.ofNat 6205233907521, Int.negSucc 33397022056715, Int.ofNat 49186184119406, Int.negSucc 45425860011719,
    Int.ofNat 29772673016587, Int.negSucc 6432144644631, Int.negSucc 13898272310026, Int.ofNat 22651138594605, Int.negSucc 21333519697872, Int.ofNat 7559863300097, Int.ofNat 5600978158940, Int.negSucc 15875730805368,
    Int.ofNat 16643185903941, Int.negSucc 7032277395888, Int.negSucc 4376268465751, Int.ofNat 16816554326752, Int.negSucc 19500161282969, Int.ofNat 12952411384350, Int.ofNat 264213745901, Int.negSucc 15140090543087,
    Int.ofNat 22347089458040, Int.negSucc 16839894872695, Int.ofNat 2239404438305, Int.ofNat 13471751228485, Int.negSucc 22136648050387, Int.ofNat 14357731008176, Int.ofNat 1651179190660, Int.negSucc 11930959975052,
    Int.ofNat 15978591053591, Int.negSucc 6452163543308, Int.negSucc 4993197370110, Int.ofNat 6098063257865, Int.negSucc 5479109930354, Int.ofNat 5487211651150, Int.negSucc 1635684126636, Int.negSucc 5844834875636,
    Int.ofNat 12554567597259, Int.negSucc 921314316163, Int.negSucc 11869163970499, Int.ofNat 3218690946478, Int.ofNat 6186850339905, Int.ofNat 3622147871025, Int.ofNat 1827085718818, Int.negSucc 3660453688680,
    Int.negSucc 4078883826069, Int.negSucc 2189749800123, Int.negSucc 1195341016427, Int.negSucc 312279051758, Int.negSucc 78382299143, Int.negSucc 12200689553, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 45754135094216, Int.ofNat 89967955901421, Int.negSucc 87739962268888, Int.ofNat 82183093705868, Int.negSucc 75191778590638, Int.ofNat 64370237443315, Int.negSucc 51077538431246, Int.ofNat 33981782628959,
    Int.negSucc 14074689910084, Int.negSucc 7820082349469, Int.ofNat 30910664324004, Int.negSucc 51367181919386, Int.ofNat 69044709920214, Int.negSucc 77567722429714, Int.ofNat 79163450690984, Int.negSucc 67441092150936,
    Int.ofNat 49303222869835, Int.negSucc 21597116982531, Int.negSucc 4441017530012, Int.ofNat 28367162932109, Int.negSucc 40672576139938, Int.ofNat 41259998383796, Int.negSucc 30544282042777, Int.ofNat 11562999513122,
    Int.ofNat 5351766811679, Int.negSucc 18425078446922, Int.ofNat 18770797112924, Int.negSucc 11480936709898, Int.negSucc 1632582023149, Int.ofNat 13418775211027, Int.negSucc 16829143324653, Int.ofNat 12795534363295,
    Int.negSucc 542344650329, Int.negSucc 12313429598971, Int.ofNat 19858005860976, Int.negSucc 19051134495430, Int.ofNat 9012906275046, Int.ofNat 6338737936793, Int.negSucc 16883374559340, Int.ofNat 21341749267323,
    Int.negSucc 14040748172213, Int.negSucc 945087023660, Int.ofNat 11274518519925, Int.negSucc 17666864430270, Int.ofNat 13066632989200, Int.negSucc 806185290454, Int.negSucc 5578665632790, Int.ofNat 10916693827904,
    Int.negSucc 10616605682992, Int.ofNat 4641103882135, Int.ofNat 2712233211333, Int.negSucc 10151253841905, Int.ofNat 11470367411030, Int.negSucc 3860609216538, Int.negSucc 8682781603365, Int.ofNat 14939275610467,
    Int.negSucc 105062224704, Int.negSucc 9960610241006, Int.ofNat 1326007362524, Int.ofNat 1516222108808, Int.ofNat 5253176185722, Int.ofNat 5394058701327, Int.negSucc 2876429118538, Int.negSucc 4307894242565,
    Int.negSucc 2932122170491, Int.negSucc 1861171522438, Int.negSucc 523915292421, Int.negSucc 149689435823, Int.negSucc 24052787977, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7026948240206, Int.ofNat 16524937002977, Int.negSucc 18517375244742, Int.ofNat 25319844339578, Int.negSucc 31253797702906, Int.ofNat 41428180886919, Int.negSucc 49714487677033, Int.ofNat 60825963454801,
    Int.negSucc 68161885687878, Int.ofNat 75812066329337, Int.negSucc 77230782299486, Int.ofNat 75937854999435, Int.negSucc 66843778429480, Int.ofNat 53374218772289, Int.negSucc 33850111473122, Int.ofNat 11942405103571,
    Int.ofNat 9651400817904, Int.negSucc 28071884475629, Int.ofNat 38240521332173, Int.negSucc 40806217766463, Int.ofNat 32851649264910, Int.negSucc 19874229722186, Int.ofNat 3785195961960, Int.ofNat 9118809672174,
    Int.negSucc 15135418420421, Int.ofNat 14171508943432, Int.negSucc 5904176454073, Int.negSucc 3367358118743, Int.ofNat 10473584102728, Int.negSucc 12181554225883, Int.ofNat 6103359603098, Int.ofNat 1966623745996,
    Int.negSucc 11470416512559, Int.ofNat 16191058709554, Int.negSucc 13105959416020, Int.ofNat 7363638222294, Int.ofNat 5047558203063, Int.negSucc 12651747039129, Int.ofNat 15910213331299, Int.negSucc 14527306188865,
    Int.ofNat 3744511525961, Int.ofNat 5190342651920, Int.negSucc 13087409582872, Int.ofNat 16819922899011, Int.negSucc 9923278448246, Int.negSucc 190038274257, Int.ofNat 11566592067103, Int.negSucc 17232174301745,
    Int.ofNat 12626284087625, Int.ofNat 3052163989933, Int.negSucc 16436873444092, Int.ofNat 13391180563941, Int.negSucc 1938706534070, Int.negSucc 8104403889242, Int.ofNat 11689505974510, Int.negSucc 1250749781819,
    Int.negSucc 3221723501133, Int.ofNat 555953206940, Int.negSucc 5297852316702, Int.ofNat 5759730994255, Int.ofNat 8648990394988, Int.negSucc 1416322052825, Int.negSucc 3699865443051, Int.negSucc 3651836376777,
    Int.negSucc 2731705594010, Int.negSucc 836327446908, Int.negSucc 274018080717, Int.negSucc 45433043957, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 37703025395592, Int.negSucc 75778059937482, Int.ofNat 75731211659460, Int.negSucc 76197546736225, Int.ofNat 75604206200083, Int.negSucc 74857365706015, Int.ofNat 71887487597519, Int.negSucc 67823358126780,
    Int.ofNat 60257102537698, Int.negSucc 50867676126608, Int.ofNat 37461582349287, Int.negSucc 22576399582309, Int.ofNat 5106086259390, Int.ofNat 11683147224529, Int.negSucc 27143114846253, Int.ofNat 38502035027056,
    Int.negSucc 43685796903370, Int.ofNat 42806221212258, Int.negSucc 33798123081823, Int.ofNat 21484948042738, Int.negSucc 4985752172749, Int.negSucc 7978743098898, Int.ofNat 17690366865221, Int.negSucc 19617393502270,
    Int.ofNat 14527351736445, Int.negSucc 6210601824395, Int.negSucc 5509144418675, Int.ofNat 11138916721815, Int.negSucc 14277169210855, Int.ofNat 9093014235680, Int.negSucc 137613660117, Int.negSucc 8200547245929,
    Int.ofNat 16999844951664, Int.negSucc 15783382747924, Int.ofNat 11785883579132, Int.negSucc 733784561896, Int.negSucc 11977566122273, Int.ofNat 18602654891878, Int.negSucc 20586370226880, Int.ofNat 11426279142501,
    Int.ofNat 3792614404000, Int.negSucc 16965048155856, Int.ofNat 23188519211536, Int.negSucc 16760129367297, Int.negSucc 425253765001, Int.ofNat 17386686832281, Int.negSucc 20652782854927, Int.ofNat 13323022942315,
    Int.ofNat 4218184761763, Int.negSucc 17881399669553, Int.ofNat 11658911474732, Int.negSucc 631331156409, Int.negSucc 3544259972427, Int.ofNat 6193494245028, Int.negSucc 4999919389192, Int.ofNat 5501435210809,
    Int.ofNat 1334777244605, Int.negSucc 11943236701629, Int.ofNat 5089742056339, Int.ofNat 10287570736559, Int.ofNat 508273879791, Int.negSucc 1924728874735, Int.negSucc 4196540817093, Int.negSucc 3763482706132,
    Int.negSucc 1269540487872, Int.negSucc 481065164304, Int.negSucc 82270647166, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17201047846684, Int.ofNat 34266991188783, Int.negSucc 31860209689759, Int.ofNat 29212344311798, Int.negSucc 24007988523015, Int.ofNat 18748411122539, Int.negSucc 10571769033480, Int.ofNat 2960911964336,
    Int.ofNat 7602734550590, Int.negSucc 16196513823073, Int.ofNat 27007117410352, Int.negSucc 33574037172707, Int.ofNat 40747463672132, Int.negSucc 41257176473590, Int.ofNat 40627263508735, Int.negSucc 32608065924459,
    Int.ofNat 23099722864337, Int.negSucc 9250068696654, Int.negSucc 4067131564978, Int.ofNat 15006685071981, Int.negSucc 22611793948770, Int.ofNat 21649098597396, Int.negSucc 17638450561244, Int.ofNat 5320954522872,
    Int.ofNat 5054082038247, Int.negSucc 16006913249543, Int.ofNat 20115457733830, Int.negSucc 16815122174537, Int.ofNat 8935983546993, Int.ofNat 5734364835399, Int.negSucc 16091986421274, Int.ofNat 24114477797023,
    Int.negSucc 22251697548608, Int.ofNat 11714828887191, Int.ofNat 2882256739758, Int.negSucc 18760794684603, Int.ofNat 26970454747215, Int.negSucc 23420739006733, Int.ofNat 10471135745781, Int.ofNat 8537269977293,
    Int.negSucc 24024511209445, Int.ofNat 24880819090844, Int.negSucc 14842916901885, Int.negSucc 2854915076481, Int.ofNat 19917863522908, Int.negSucc 18721539195983, Int.ofNat 9858105187105, Int.ofNat 1810787004902,
    Int.negSucc 12348846010514, Int.ofNat 10144354698029, Int.negSucc 4484406333953, Int.ofNat 2479303414161, Int.ofNat 3312981432877, Int.negSucc 9972753896939, Int.ofNat 12075926085016, Int.ofNat 2918888937747,
    Int.negSucc 15649078988115, Int.ofNat 3796526865760, Int.ofNat 9116645583150, Int.ofNat 2469892175580, Int.ofNat 1150266125329, Int.negSucc 4393380105418, Int.negSucc 4834429794282, Int.negSucc 1831061129002,
    Int.negSucc 810340314027, Int.negSucc 142891124025, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 9131888322132, Int.ofNat 20186278147286, Int.negSucc 19779397211992, Int.ofNat 23039834849174, Int.negSucc 23884260342946, Int.ofNat 27808442315662, Int.negSucc 29128845362108, Int.ofNat 32421107099324,
    Int.negSucc 32874617387021, Int.ofNat 33667689294608, Int.negSucc 31608687545181, Int.ofNat 28068264875747, Int.negSucc 22462017524077, Int.ofNat 14158508051585, Int.negSucc 6030256209630, Int.negSucc 4492884737529,
    Int.ofNat 11214304672986, Int.negSucc 18417373729974, Int.ofNat 18586365563839, Int.negSucc 17261048043915, Int.ofNat 9254689479733, Int.negSucc 75874280102, Int.negSucc 10147615152744, Int.ofNat 18557407047680,
    Int.negSucc 20539791172857, Int.ofNat 18412007171933, Int.negSucc 8082477483117, Int.negSucc 3990944584765, Int.ofNat 16770470216681, Int.negSucc 25304120113650, Int.ofNat 25235823819101, Int.negSucc 17842029569775,
    Int.ofNat 3513911301242, Int.ofNat 13312289521436, Int.negSucc 23678503458669, Int.ofNat 27798656383467, Int.negSucc 19204615807967, Int.ofNat 2925741131704, Int.ofNat 11505193059536, Int.negSucc 23889667456132,
    Int.ofNat 21643208501975, Int.negSucc 10194250200117, Int.negSucc 1290434696031, Int.ofNat 14931490395634, Int.negSucc 15976231313329, Int.ofNat 10344656426022, Int.negSucc 4358698494349, Int.negSucc 5040198919379,
    Int.ofNat 12084545507527, Int.negSucc 12935131695153, Int.ofNat 6339454037225, Int.ofNat 5366392407651, Int.negSucc 13518327796892, Int.ofNat 13659172321881, Int.ofNat 3688836965511, Int.negSucc 14570320371936,
    Int.ofNat 2863073023736, Int.ofNat 4633078777881, Int.ofNat 3942045666932, Int.ofNat 5303350218876, Int.negSucc 4099434798181, Int.negSucc 5725801651146, Int.negSucc 2506188283686, Int.negSucc 1310248566743,
    Int.negSucc 238151873375, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13189862045808, Int.negSucc 27246122035679, Int.ofNat 26110020907661, Int.negSucc 26663365284529, Int.ofNat 24951339253563, Int.negSucc 24807725935815, Int.ofNat 21976945279212, Int.negSucc 20561484237015,
    Int.ofNat 16125415735947, Int.negSucc 13035249001352, Int.ofNat 7085158458876, Int.negSucc 2659917193226, Int.negSucc 3539376146412, Int.ofNat 7739355598064, Int.negSucc 11631373948367, Int.ofNat 13118883953470,
    Int.negSucc 12006638339122, Int.ofNat 9027292610930, Int.negSucc 2609064858609, Int.negSucc 3473418316756, Int.ofNat 10997956312852, Int.negSucc 15135076945476, Int.ofNat 16722034166140, Int.negSucc 13887018985512,
    Int.ofNat 6103709520157, Int.ofNat 2693763262588, Int.negSucc 13820169246901, Int.ofNat 20320325672485, Int.negSucc 22717359105783, Int.ofNat 19304486733179, Int.negSucc 7985757072473, Int.negSucc 2523634591095,
    Int.ofNat 16426124357003, Int.negSucc 22223229509395, Int.ofNat 21754506883884, Int.negSucc 15899495116763, Int.ofNat 951187500597, Int.ofNat 9340716415959, Int.negSucc 18594833085588, Int.ofNat 20899987059039,
    Int.negSucc 12310930962133, Int.ofNat 3686148270934, Int.ofNat 9069310007287, Int.negSucc 17830441936321, Int.ofNat 17491752223618, Int.negSucc 9589552593774, Int.negSucc 3187080771902, Int.ofNat 16563559048882,
    Int.negSucc 20361387411859, Int.ofNat 6489922589486, Int.ofNat 10016861892113, Int.negSucc 13672700935374, Int.ofNat 10726006923911, Int.ofNat 2155636932619, Int.negSucc 8974437172066, Int.ofNat 3219616986095,
    Int.negSucc 2522203224265, Int.ofNat 4506797563076, Int.ofNat 9868980090730, Int.negSucc 3264923212953, Int.negSucc 6125351419179, Int.negSucc 3249607949514, Int.negSucc 2034366237941, Int.negSucc 381042997400,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5432335040758, Int.ofNat 11262655504238, Int.negSucc 9867380348471, Int.ofNat 9330780585723, Int.negSucc 6865452159765, Int.ofNat 5471906839999, Int.negSucc 1971546689402, Int.negSucc 34975240569,
    Int.ofNat 4192524616859, Int.negSucc 6195746838796, Int.ofNat 10051909766862, Int.negSucc 10983157158198, Int.ofNat 13015567385463, Int.negSucc 11686117590740, Int.ofNat 10409514972585, Int.negSucc 6434716614769,
    Int.ofNat 1639296683196, Int.ofNat 3435174428608, Int.negSucc 9534654320672, Int.ofNat 12143240709098, Int.negSucc 15333455062763, Int.ofNat 12123605509029, Int.negSucc 9093717784582, Int.ofNat 753880559732,
    Int.ofNat 7190675481319, Int.negSucc 14327376312860, Int.ofNat 20722399601629, Int.negSucc 19067763312563, Int.ofNat 17213845688122, Int.negSucc 6154377325453, Int.negSucc 3729057676646, Int.ofNat 14542677393876,
    Int.negSucc 23050302542224, Int.ofNat 21895435508703, Int.negSucc 18122366776038, Int.ofNat 4958562652177, Int.ofNat 9315906704083, Int.negSucc 19653290474425, Int.ofNat 25826120629953, Int.negSucc 19347089885563,
    Int.ofNat 5208129351765, Int.ofNat 11087201985484, Int.negSucc 23388206973548, Int.ofNat 24813912720852, Int.negSucc 9749419387401, Int.negSucc 8019045862223, Int.ofNat 19521733780332, Int.negSucc 21495829746444,
    Int.ofNat 4868022126585, Int.ofNat 12185175993494, Int.negSucc 10823229149536, Int.ofNat 6917035969048, Int.negSucc 1927341612719, Int.negSucc 1419015230267, Int.ofNat 5178773318651, Int.negSucc 10529429655221,
    Int.ofNat 4075378529100, Int.ofNat 13791398121169, Int.negSucc 1987386881931, Int.negSucc 5663184588446, Int.negSucc 3982045284779, Int.negSucc 3034196894307, Int.negSucc 585505093566, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6581824869506, Int.ofNat 13772831770097, Int.negSucc 13682171680960, Int.ofNat 14624237629049, Int.negSucc 14993968209003, Int.ofNat 15821244790162, Int.negSucc 16338063645571, Int.ofNat 16322295879833,
    Int.negSucc 16424697430096, Int.ofNat 14644106061754, Int.negSucc 13659975994088, Int.ofNat 9342040603285, Int.negSucc 6871659968258, Int.ofNat 65506945624, Int.ofNat 3428238882488, Int.negSucc 11081281640885,
    Int.ofNat 13864723473396, Int.negSucc 18976841073876, Int.ofNat 18535200189989, Int.negSucc 17354948388268, Int.ofNat 12220567917764, Int.negSucc 3654946396830, Int.negSucc 4285311130261, Int.ofNat 15894591180457,
    Int.negSucc 21012705283913, Int.ofNat 26829506207023, Int.negSucc 23347128815928, Int.ofNat 16628425413761, Int.negSucc 4780661724599, Int.negSucc 10579075480973, Int.ofNat 21540741088613, Int.negSucc 30209576136707,
    Int.ofNat 28246113269394, Int.negSucc 17926480374807, Int.ofNat 2217894991686, Int.ofNat 16875255309203, Int.negSucc 28922146765204, Int.ofNat 29976460869790, Int.negSucc 20401617207471, Int.ofNat 69780257091,
    Int.ofNat 19627173161348, Int.negSucc 26727811797880, Int.ofNat 24728628792674, Int.negSucc 6239246706714, Int.negSucc 13330097097091, Int.ofNat 18363177836508, Int.negSucc 16923540031697, Int.ofNat 4996171435321,
    Int.ofNat 8633006561615, Int.negSucc 7601687807616, Int.ofNat 6518845837963, Int.negSucc 7166698117261, Int.ofNat 4417392146453, Int.ofNat 8130903318916, Int.negSucc 16930829416576, Int.ofNat 3008605941406,
    Int.ofNat 15859827296513, Int.negSucc 529619676256, Int.negSucc 3984619904452, Int.negSucc 4595737078831, Int.negSucc 4348422909488, Int.negSucc 864317042883, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4895666451415, Int.negSucc 11682384692399, Int.ofNat 9052305307539, Int.negSucc 10170152826861, Int.ofNat 6693478181374, Int.negSucc 6855078870796, Int.ofNat 2387476009080, Int.negSucc 1359464352039,
    Int.negSucc 4061360657447, Int.ofNat 6334068579706, Int.negSucc 12160426106983, Int.ofNat 15214509363390, Int.negSucc 20067887015302, Int.ofNat 22629838792846, Int.negSucc 24303759129097, Int.ofNat 24407207121916,
    Int.negSucc 20653257771392, Int.ofNat 16578660135268, Int.negSucc 6879252943337, Int.negSucc 1111789766951, Int.ofNat 13543685553348, Int.negSucc 21757927406647, Int.ofNat 29823669806339, Int.negSucc 31999260860965,
    Int.ofNat 28590620676748, Int.negSucc 20379677116332, Int.ofNat 5510766020992, Int.ofNat 9552797744852, Int.negSucc 24568609332232, Int.ofNat 34056174055108, Int.negSucc 33760982016392, Int.ofNat 26192016889992,
    Int.negSucc 8560313447379, Int.negSucc 10983017801810, Int.ofNat 26027909321423, Int.negSucc 34821691334309, Int.ofNat 27171659483081, Int.negSucc 11861411374177, Int.negSucc 6665509006463, Int.ofNat 24968479322087,
    Int.negSucc 25012176864359, Int.ofNat 18379558601629, Int.negSucc 4183430421759, Int.negSucc 12716669674283, Int.ofNat 15080506705937, Int.negSucc 12816092053518, Int.ofNat 8460444759577, Int.ofNat 1213810469288,
    Int.negSucc 6905217083385, Int.ofNat 11248942019950, Int.negSucc 11262296987919, Int.ofNat 5749610142759, Int.ofNat 10752741703582, Int.negSucc 19620150231416, Int.ofNat 2044275266243, Int.ofNat 15091576098637,
    Int.ofNat 719633930729, Int.negSucc 851641809582, Int.negSucc 4970805107567, Int.negSucc 5989799989320, Int.negSucc 1226124177113, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9289209628365, Int.negSucc 18316291383238, Int.ofNat 19302882675655, Int.negSucc 19622387243461, Int.ofNat 21310258647274, Int.negSucc 21896190716849, Int.ofNat 24027380174314, Int.negSucc 24329824857815,
    Int.ofNat 26294814040370, Int.negSucc 25479003236387, Int.ofNat 26245668480761, Int.negSucc 23285304808260, Int.ofNat 21551411991153, Int.negSucc 15636487390991, Int.ofNat 10414116853799, Int.negSucc 1749544449919,
    Int.negSucc 6586353983565, Int.ofNat 15879099064136, Int.negSucc 24561909676476, Int.ofNat 30311538767643, Int.negSucc 34340378205644, Int.ofNat 32100508964919, Int.negSucc 26829036321102, Int.ofNat 15689568893110,
    Int.negSucc 1489829661665, Int.negSucc 12583762903650, Int.ofNat 27192042281491, Int.negSucc 33243256868074, Int.ofNat 35570968166565, Int.negSucc 26933001090233, Int.ofNat 12293728762659, Int.ofNat 3807397825188,
    Int.negSucc 22399705173304, Int.ofNat 28990907994264, Int.negSucc 30493187289128, Int.ofNat 20757995109553, Int.negSucc 2792809773354, Int.negSucc 9296778787342, Int.ofNat 22649604418382, Int.negSucc 22307093004787,
    Int.ofNat 14297471909238, Int.negSucc 5933467769323, Int.negSucc 7304970106424, Int.ofNat 14277630650657, Int.negSucc 14777572650663, Int.ofNat 13186282009145, Int.negSucc 4342004387539, Int.negSucc 9587507631778,
    Int.ofNat 18791054762760, Int.negSucc 12478991509531, Int.ofNat 2373906326772, Int.ofNat 11695152926167, Int.negSucc 17861536487510, Int.ofNat 2020598785584, Int.ofNat 11146098172813, Int.ofNat 1343940584850,
    Int.ofNat 3750388291102, Int.negSucc 5001255871188, Int.negSucc 7932133558062, Int.negSucc 1671987514246, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10919152469350, Int.ofNat 21953869133893, Int.negSucc 21459968725118, Int.ofNat 21046381468759, Int.negSucc 20122443591168, Int.ofNat 18828256003257, Int.negSucc 17250592173787, Int.ofNat 14578653696731,
    Int.negSucc 12035908296566, Int.ofNat 7510454536509, Int.negSucc 3789162442610, Int.negSucc 2699655914124, Int.ofNat 7401104913704, Int.negSucc 15088018963724, Int.ofNat 19797949573828, Int.negSucc 26594536744886,
    Int.ofNat 29440949761863, Int.negSucc 32076889077303, Int.ofNat 30840239176788, Int.negSucc 26232129395715, Int.ofNat 19830067205145, Int.negSucc 7724761360421, Int.negSucc 1963540540950, Int.ofNat 16578908981237,
    Int.negSucc 24304386680158, Int.ofNat 32110886361851, Int.negSucc 32076109050755, Int.ofNat 25795496712787, Int.negSucc 16923205397622, Int.negSucc 142487852823, Int.ofNat 11349350043208, Int.negSucc 24349770381153,
    Int.ofNat 28332847996256, Int.negSucc 24112727330559, Int.ofNat 17451434114175, Int.negSucc 893041915320, Int.negSucc 9936220869091, Int.ofNat 19718660925372, Int.negSucc 23790129423449, Int.ofNat 17265741986269,
    Int.negSucc 7935896365958, Int.negSucc 4806888736407, Int.ofNat 18149518750076, Int.negSucc 21963556811749, Int.ofNat 15289864081856, Int.negSucc 3297563417040, Int.negSucc 13779971645487, Int.ofNat 24380409997376,
    Int.negSucc 10844465319908, Int.negSucc 3109331093449, Int.ofNat 10393429989729, Int.negSucc 12802117483462, Int.ofNat 3494570596076, Int.ofNat 4601232369262, Int.ofNat 1031754250160, Int.ofNat 9535109964544,
    Int.negSucc 4625166475132, Int.negSucc 10100793048132, Int.negSucc 2192161407567, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 323803258671, Int.negSucc 2294352738500, Int.negSucc 244912347240, Int.negSucc 442846856790, Int.negSucc 2948632007099, Int.ofNat 3326547170426, Int.negSucc 7469753411017, Int.ofNat 8997375998535,
    Int.negSucc 13576789468960, Int.ofNat 16170683086044, Int.negSucc 20460841217834, Int.ofNat 23664795033258, Int.negSucc 26393004685460, Int.ofNat 29205271364219, Int.negSucc 28671938013947, Int.ofNat 29598885549783,
    Int.negSucc 24306201829642, Int.ofNat 21878304277498, Int.negSucc 11740787797216, Int.ofNat 5551315346377, Int.ofNat 6801289459509, Int.negSucc 14970777135913, Int.ofNat 24057771430656, Int.negSucc 30066630319852,
    Int.ofNat 29987525104880, Int.negSucc 29205069818598, Int.ofNat 18400415509369, Int.negSucc 9454133219696, Int.negSucc 5697079352284, Int.ofNat 17769508126223, Int.negSucc 25655427515373, Int.ofNat 30856066083780,
    Int.negSucc 24317383153901, Int.ofNat 15831536748648, Int.negSucc 473269505733, Int.negSucc 15125030695706, Int.ofNat 24491181191291, Int.negSucc 28219215346850, Int.ofNat 21675777053647, Int.negSucc 4920890968976,
    Int.negSucc 10703161929298, Int.ofNat 23972664001993, Int.negSucc 27663516160686, Int.ofNat 12752464733406, Int.ofNat 3860396094433, Int.negSucc 16490408307505, Int.ofNat 24394455632241, Int.negSucc 8162119927621,
    Int.negSucc 6837262040088, Int.ofNat 7508394835900, Int.negSucc 7119792754074, Int.ofNat 6431079075328, Int.negSucc 3059575747459, Int.negSucc 302980856675, Int.ofNat 15901568932340, Int.negSucc 3850257078947,
    Int.negSucc 12370455689847, Int.negSucc 2764029600845, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 10644576277319, Int.negSucc 19883845399668, Int.ofNat 22105494993295, Int.negSucc 21329796466401, Int.ofNat 24415263902916, Int.negSucc 23950584605197, Int.ofNat 27741154737469, Int.negSucc 27102398060526,
    Int.ofNat 31116917461573, Int.negSucc 29620445176806, Int.ofNat 32943587574760, Int.negSucc 29757193520357, Int.ofNat 31051065478164, Int.negSucc 25432146185227, Int.ofNat 23248303066916, Int.negSucc 15043610390711,
    Int.ofNat 8579937856162, Int.ofNat 1106723193339, Int.negSucc 10907620648156, Int.ofNat 19294513478125, Int.negSucc 28923044338093, Int.ofNat 32089324075682, Int.negSucc 36074702267914, Int.ofNat 30999895155001,
    Int.negSucc 24936162855545, Int.ofNat 12495842586344, Int.ofNat 2248303203655, Int.negSucc 15578778378867, Int.ofNat 29327894948071, Int.negSucc 34008297655170, Int.ofNat 33926075260838, Int.negSucc 24673163244976,
    Int.ofNat 8047073764052, Int.ofNat 8890699382281, Int.negSucc 25539936423433, Int.ofNat 34014245581660, Int.negSucc 28914496151065, Int.ofNat 18139333064526, Int.ofNat 3708387885451, Int.negSucc 21678116039139,
    Int.ofNat 26905293874730, Int.negSucc 25938711309798, Int.ofNat 7302835559515, Int.ofNat 11758430690987, Int.negSucc 16159200190556, Int.ofNat 19212288012593, Int.negSucc 6749765450418, Int.negSucc 6130608847647,
    Int.ofNat 4682733973815, Int.negSucc 3869292649851, Int.ofNat 10129398189415, Int.negSucc 9803891797267, Int.negSucc 2462854247120, Int.ofNat 22006098974996, Int.negSucc 2765286266428, Int.negSucc 14572848998988,
    Int.negSucc 3352121005280, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 18351695268678, Int.ofNat 38488273518407, Int.negSucc 36651541921291, Int.ofNat 38202521817677, Int.negSucc 36242962888439, Int.ofNat 37104801041458, Int.negSucc 34724955858635, Int.ofNat 34176815586606,
    Int.negSucc 30906138061134, Int.ofNat 28061633365798, Int.negSucc 23390743161414, Int.ofNat 17484777890040, Int.negSucc 11143862696124, Int.ofNat 2075068488676, Int.ofNat 5530887526337, Int.negSucc 16480442860983,
    Int.ofNat 23818535519396, Int.negSucc 33474797476679, Int.ofNat 37793751645669, Int.negSucc 41544812106276, Int.ofNat 39700874257494, Int.negSucc 33672151519088, Int.ofNat 24178421176956, Int.negSucc 8898177353602,
    Int.negSucc 5508481753337, Int.ofNat 22371245777201, Int.negSucc 33889894581417, Int.ofNat 40009594903080, Int.negSucc 39475284791785, Int.ofNat 27746587577657, Int.negSucc 12918710994765, Int.negSucc 7740574365777,
    Int.ofNat 25765294807040, Int.negSucc 33806261823920, Int.ofNat 36843149894500, Int.negSucc 21946280895281, Int.ofNat 5130478492926, Int.ofNat 13063159202040, Int.negSucc 28963058273607, Int.ofNat 24977254242564,
    Int.negSucc 17535993159929, Int.ofNat 2648468231741, Int.ofNat 14874376355673, Int.negSucc 13982075979049, Int.ofNat 13038252386771, Int.negSucc 7764058825897, Int.negSucc 1303156664506, Int.ofNat 3700674637832,
    Int.negSucc 5038457733519, Int.ofNat 13449787692733, Int.negSucc 13662798617953, Int.negSucc 5003428710590, Int.ofNat 26915595075906, Int.negSucc 1530611871377, Int.negSucc 16515152716807, Int.negSucc 3910807839494,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9373798434058, Int.negSucc 19705946236461, Int.ofNat 17388481980866, Int.negSucc 16979135009262, Int.ofNat 13193824450673, Int.negSucc 11285394333392, Int.ofNat 5907272994566, Int.negSucc 2338732233178,
    Int.negSucc 4567149634449, Int.ofNat 9780075688525, Int.negSucc 17653505075130, Int.ofNat 24004231325086, Int.negSucc 31465430287596, Int.ofNat 37621724212964, Int.negSucc 42348407126278, Int.ofNat 46033667003226,
    Int.negSucc 45210552763777, Int.ofNat 43686034159905, Int.negSucc 35368526096318, Int.ofNat 26844915518373, Int.negSucc 12073172763846, Int.negSucc 2173614718690, Int.ofNat 17781718394979, Int.negSucc 31943940164875,
    Int.ofNat 39467372578225, Int.negSucc 44736502474319, Int.ofNat 37708239099404, Int.negSucc 28247273113895, Int.ofNat 10272608521235, Int.ofNat 9254042360672, Int.negSucc 23330867256189, Int.ofNat 37081129454299,
    Int.negSucc 33466317616453, Int.ofNat 27477082062767, Int.negSucc 10685599417702, Int.negSucc 8999872140975, Int.ofNat 18344848673988, Int.negSucc 27775508744105, Int.ofNat 20775766479913, Int.negSucc 8970932092218,
    Int.ofNat 820943148807, Int.ofNat 12439214581551, Int.negSucc 12848426873572, Int.ofNat 10713392829064, Int.negSucc 10309053033506, Int.ofNat 4378671424818, Int.ofNat 5515684254049, Int.negSucc 10534628530372,
    Int.ofNat 15253461209776, Int.negSucc 13386681957469, Int.negSucc 7359335548600, Int.ofNat 29808730109746, Int.negSucc 347440296311, Int.negSucc 18006868020549, Int.negSucc 4389682268820, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14726023076705, Int.negSucc 28515751323480, Int.ofNat 30741116567168, Int.negSucc 30920053127098, Int.ofNat 34401020866540, Int.negSucc 35310346596526, Int.ofNat 39731670097256, Int.negSucc 40714321640709,
    Int.ofNat 45344236210905, Int.negSucc 45412795531548, Int.ofNat 48980636951302, Int.negSucc 46872821819211, Int.ofNat 47608140237662, Int.negSucc 42105248686022, Int.ofNat 38152207542368, Int.negSucc 28768541844626,
    Int.ofNat 19142882604161, Int.negSucc 7068594672569, Int.negSucc 6981884736101, Int.ofNat 18252412449458, Int.negSucc 32251864012012, Int.ofNat 37615630191204, Int.negSucc 44638719386489, Int.ofNat 40175963300684,
    Int.negSucc 34557365833069, Int.ofNat 21522645911154, Int.negSucc 4442466807020, Int.negSucc 9074350716862, Int.ofNat 26863670834430, Int.negSucc 30655811831004, Int.ofNat 34864820471934, Int.negSucc 26271502222692,
    Int.ofNat 12873704470074, Int.negSucc 1072836251848, Int.negSucc 15983115929352, Int.ofNat 19877683267375, Int.negSucc 22048431390132, Int.ofNat 18099272451442, Int.negSucc 5743332363033, Int.ofNat 239381464109,
    Int.ofNat 9051751362061, Int.negSucc 14788973132597, Int.ofNat 13923661848407, Int.negSucc 11974849388377, Int.ofNat 6628878678240, Int.ofNat 9706757033076, Int.negSucc 18139717052795, Int.ofNat 14856442691395,
    Int.negSucc 8890378680871, Int.negSucc 9016924981894, Int.ofNat 30170167681431, Int.ofNat 587273993611, Int.negSucc 18890209189573, Int.negSucc 4740856850325, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 22963688883778, Int.ofNat 47733110645437, Int.negSucc 45709148335313, Int.ofNat 47069041464824, Int.negSucc 44775651127455, Int.ofNat 45160301034176, Int.negSucc 42319396192503, Int.ofNat 40924794863848,
    Int.negSucc 37129905676508, Int.ofNat 33016884797799, Int.negSucc 27918659264540, Int.ofNat 20347816077956, Int.negSucc 13953187018731, Int.ofNat 2957859445304, Int.ofNat 4008412320222, Int.negSucc 16926902881410,
    Int.ofNat 22800302877972, Int.negSucc 34263027172921, Int.ofNat 36711419002697, Int.negSucc 42034762145586, Int.ofNat 39128532553392, Int.negSucc 34472197033282, Int.ofNat 26343921450694, Int.negSucc 12025583438428,
    Int.ofNat 1982587598862, Int.ofNat 15303185747419, Int.negSucc 21857326597920, Int.ofNat 31339385803279, Int.negSucc 30518901379322, Int.ofNat 25225044116104, Int.negSucc 18064019815556, Int.ofNat 2703183125744,
    Int.ofNat 5666907354848, Int.negSucc 16901781964802, Int.ofNat 21612909318393, Int.negSucc 19192534802707, Int.ofNat 17399215335329, Int.negSucc 6677024104333, Int.negSucc 2635803520105, Int.ofNat 10422274288308,
    Int.negSucc 19076232673533, Int.ofNat 19719100194507, Int.negSucc 10427017870413, Int.ofNat 2778273059662, Int.ofNat 14669461245651, Int.negSucc 24482252232458, Int.ofNat 12287721955996, Int.negSucc 1304935601581,
    Int.negSucc 9668904029098, Int.ofNat 27919242343265, Int.ofNat 1127568912412, Int.negSucc 19067398671516, Int.negSucc 4926772805240, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8711157400518, Int.negSucc 19935127608769, Int.ofNat 16133368506637, Int.negSucc 17478040606155, Int.ofNat 12201017370733, Int.negSucc 12413247346447, Int.ofNat 5511576078235, Int.negSucc 4596234019135,
    Int.negSucc 3848373752361, Int.ofNat 5796628342971, Int.negSucc 15200404512760, Int.ofNat 17833156459358, Int.negSucc 26844856770465, Int.ofNat 29417703020089, Int.negSucc 35851544850280, Int.ofNat 37225624883371,
    Int.negSucc 38481549840541, Int.ofNat 37412865930685, Int.negSucc 31609140804552, Int.ofNat 27374619291906, Int.negSucc 15004727427283, Int.ofNat 8155776450231, Int.ofNat 6693949194219, Int.negSucc 13963394142114,
    Int.ofNat 24417373203519, Int.negSucc 28827862355664, Int.ofNat 28971897796447, Int.negSucc 27689031165211, Int.ofNat 17543281980439, Int.negSucc 10069358250066, Int.negSucc 2883465371148, Int.ofNat 13209132490976,
    Int.negSucc 19357328353001, Int.ofNat 25193818202889, Int.negSucc 21042916560972, Int.ofNat 15024872953638, Int.negSucc 5147200100994, Int.negSucc 9664105377061, Int.ofNat 18017402517072, Int.negSucc 22527890528645,
    Int.ofNat 22481778264234, Int.negSucc 4946812187440, Int.negSucc 6525310272270, Int.ofNat 18410833977377, Int.negSucc 26547988314773, Int.ofNat 8241859159162, Int.ofNat 7390029252920, Int.negSucc 9293128080242,
    Int.ofNat 23432258379094, Int.ofNat 1212668758496, Int.negSucc 18518377279743, Int.negSucc 4926772805240, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8606140405587, Int.negSucc 19320911922512, Int.ofNat 18306184690156, Int.negSucc 21285838968804, Int.ofNat 21462620883641, Int.negSucc 24928963838372, Int.ofNat 26252015324539, Int.negSucc 29589474834361,
    Int.ofNat 31801598559918, Int.negSucc 34107660637971, Int.ofNat 36647383556813, Int.negSucc 36772829235143, Int.ofNat 38722953823915, Int.negSucc 35512753031830, Int.ofNat 35691086281069, Int.negSucc 28496659677998,
    Int.ofNat 25797777678163, Int.negSucc 15181134228857, Int.ofNat 9204019398931, Int.ofNat 2522563299225, Int.negSucc 10724938667485, Int.ofNat 19735912485000, Int.negSucc 27245925250428, Int.ofNat 29706681398231,
    Int.negSucc 32363570398288, Int.ofNat 26858042173525, Int.negSucc 21450803234722, Int.ofNat 10736082254742, Int.ofNat 1645448595094, Int.negSucc 11494009369445, Int.ofNat 23298385677789, Int.negSucc 26432655308228,
    Int.ofNat 26876684203720, Int.negSucc 21282850452558, Int.ofNat 7085902944344, Int.ofNat 4045141102528, Int.negSucc 18805176627161, Int.ofNat 27278315338992, Int.negSucc 21727595772865, Int.ofNat 17871966884189,
    Int.ofNat 3081649215325, Int.negSucc 17568739433873, Int.ofNat 19482209227003, Int.negSucc 22986577268320, Int.ofNat 3768795736808, Int.ofNat 15008962194411, Int.negSucc 8129984409570, Int.ofNat 17450857458856,
    Int.ofNat 878169420916, Int.negSucc 17304518857538, Int.negSucc 4740856850325, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 36121218753084, Int.ofNat 74427049217848, Int.negSucc 71403634543565, Int.ofNat 72836181590891, Int.negSucc 68518114032909, Int.ofNat 68891400560269, Int.negSucc 62542860088525, Int.ofNat 61194033181404,
    Int.negSucc 51994673670862, Int.ofNat 48049255152959, Int.negSucc 35454892067779, Int.ofNat 28145674379783, Int.negSucc 12435225501220, Int.ofNat 1642457973924, Int.ofNat 15457325750951, Int.negSucc 28511977846931,
    Int.ofNat 43459619357390, Int.negSucc 55662077506647, Int.ofNat 63556315040596, Int.negSucc 70072941222293, Int.ofNat 66459502522269, Int.negSucc 62326732633450, Int.ofNat 46232119554084, Int.negSucc 29591750903871,
    Int.ofNat 6298182199334, Int.ofNat 17889774001119, Int.negSucc 37102535282373, Int.ofNat 56070912233770, Int.negSucc 59418015102937, Int.ofNat 58409660026225, Int.negSucc 42670322833492, Int.ofNat 18038316468311,
    Int.ofNat 5843727875701, Int.negSucc 35665820953311, Int.ofNat 48413062309075, Int.negSucc 52282826817460, Int.ofNat 42827237447935, Int.negSucc 12175878460840, Int.negSucc 9287474115383, Int.ofNat 36753777724031,
    Int.negSucc 46306377372169, Int.ofNat 30407173241946, Int.negSucc 17043172311598, Int.negSucc 12200914610542, Int.ofNat 30531383998920, Int.negSucc 16634425923778, Int.ofNat 16571447191151, Int.ofNat 3593505720724,
    Int.negSucc 15557403858155, Int.negSucc 4389682268820, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r0_e0_M : List (List Int) := c2_HH_4_r0_e0_p0 ++ c2_HH_4_r0_e0_p1 ++ c2_HH_4_r0_e0_p2 ++ c2_HH_4_r0_e0_p3 ++ c2_HH_4_r0_e0_p4 ++ c2_HH_4_r0_e0_p5 ++ c2_HH_4_r0_e0_p6
private def c2_HH_4_r0_e0 : List (List Int) × Nat := (c2_HH_4_r0_e0_M, 97854428852069673)
private def c2_HH_4_r0 : List (List (List Int) × Nat) := [c2_HH_4_r0_e0]

private def c2_HH_4_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 3938725199571166233, Int.negSucc 7377101288910190953, Int.ofNat 6020776302320502673, Int.negSucc 4185256625051927993, Int.ofNat 2334649465899746579, Int.negSucc 855673445900053092, Int.negSucc 55593619777958660, Int.ofNat 415586779729502928,
    Int.negSucc 391068460252684563, Int.ofNat 196658466384530405, Int.negSucc 4534113348235195, Int.negSucc 99637050385695426, Int.ofNat 110707842395835283, Int.negSucc 68045254523558885, Int.ofNat 16533423183756469, Int.ofNat 16843062401265990,
    Int.negSucc 26902827920039486, Int.ofNat 21770672874009781, Int.negSucc 12092733176972830, Int.ofNat 4553250791556714, Int.negSucc 861532981769870, Int.negSucc 141101437266633, Int.ofNat 101219191470489, Int.ofNat 32782735757942,
    Int.negSucc 37811078682904, Int.negSucc 2399797467974, Int.ofNat 14508082790077, Int.negSucc 1577097349910, Int.negSucc 7347337584773, Int.ofNat 4293717755907, Int.ofNat 2119035843798, Int.negSucc 4096907843615,
    Int.ofNat 2048378714005, Int.negSucc 397971980880, Int.negSucc 384684322199, Int.ofNat 601166459023, Int.negSucc 1502567235823, Int.ofNat 1812215556813, Int.negSucc 630860352075, Int.negSucc 1022749563662,
    Int.ofNat 2422962385941, Int.negSucc 1469696429941, Int.negSucc 248330599532, Int.ofNat 2056983313556, Int.negSucc 2044314118467, Int.ofNat 109853804701, Int.ofNat 1536467948556, Int.negSucc 2145341637337,
    Int.ofNat 294539624696, Int.ofNat 1854612773347, Int.negSucc 1494210120681, Int.negSucc 90248902348, Int.ofNat 2112163942737, Int.negSucc 924133432984, Int.negSucc 1780096609760, Int.ofNat 1459277755776,
    Int.ofNat 858448842544, Int.negSucc 2096824342757, Int.ofNat 38448296090, Int.ofNat 2917715528431, Int.ofNat 131474863639, Int.negSucc 2815973479814, Int.negSucc 718885009063, Int.ofNat 2203739514556,
    Int.ofNat 1637621872822, Int.negSucc 940853164608, Int.negSucc 1922578307383, Int.negSucc 207369738865, Int.ofNat 1872222191235, Int.ofNat 2129481584571, Int.ofNat 909042707937, Int.negSucc 505502097128,
    Int.negSucc 1279521883450, Int.negSucc 1290863134729, Int.negSucc 935935533485, Int.negSucc 545954083324, Int.negSucc 265438376480, Int.negSucc 113006107865, Int.negSucc 41439479257, Int.negSucc 13764003293
],
  [
    Int.negSucc 6374678111900572022, Int.ofNat 11893380347443597280, Int.negSucc 9580488666127635673, Int.ofNat 6472753895865019048, Int.negSucc 3380088299875615360, Int.ofNat 967110279297459328, Int.ofNat 444988501809870959, Int.negSucc 910958625252219696,
    Int.ofNat 743971244008522989, Int.negSucc 329247269669348087, Int.negSucc 35911260657107397, Int.ofNat 215556449391439622, Int.negSucc 217779969071413531, Int.ofNat 125299262719432210, Int.negSucc 23924640386207141, Int.negSucc 38101079893592941,
    Int.ofNat 54315947149771332, Int.negSucc 42254888940508156, Int.ofNat 22755033116175863, Int.negSucc 8220421401150539, Int.ofNat 1373953316926251, Int.ofNat 346368390804974, Int.negSucc 185742701406102, Int.negSucc 76084152658572,
    Int.ofNat 71932148585533, Int.ofNat 13844284826288, Int.negSucc 36292505156085, Int.ofNat 10212229159016, Int.ofNat 9441395834255, Int.negSucc 6265345081174, Int.negSucc 1632399957058, Int.ofNat 1057841636772,
    Int.ofNat 3878750108804, Int.negSucc 5614150315694, Int.ofNat 1279945799465, Int.ofNat 3164792348971, Int.negSucc 5138051883508, Int.ofNat 3451280034356, Int.negSucc 242607877750, Int.negSucc 2059254086349,
    Int.ofNat 4025911015853, Int.negSucc 2497855535151, Int.ofNat 173651923224, Int.ofNat 3113668096957, Int.negSucc 3852346601769, Int.ofNat 598840880688, Int.ofNat 2662793871518, Int.negSucc 4128035444980,
    Int.ofNat 640799496686, Int.ofNat 3858327295115, Int.negSucc 3354811497228, Int.negSucc 233588329845, Int.ofNat 4866353441848, Int.negSucc 2454056750831, Int.negSucc 3539777009759, Int.ofNat 3502795639225,
    Int.ofNat 943690163998, Int.negSucc 3939813149144, Int.ofNat 682430382669, Int.ofNat 5027783639685, Int.ofNat 386833550956, Int.negSucc 5095075390431, Int.negSucc 1946548116379, Int.ofNat 4450547106864,
    Int.ofNat 3597933967937, Int.negSucc 2185850315673, Int.negSucc 3832805271748, Int.negSucc 236253768514, Int.ofNat 3636131518814, Int.ofNat 4281318218376, Int.ofNat 1833402696578, Int.negSucc 1069550520245,
    Int.negSucc 2539916295374, Int.negSucc 2584995414255, Int.negSucc 1870497240036, Int.negSucc 1082144393163, Int.negSucc 531843861325, Int.negSucc 222517924781, Int.negSucc 83144044902, Int.negSucc 26953553037
],
  [
    Int.ofNat 2591156979754295986, Int.negSucc 4703119268829705572, Int.ofNat 3429081489204164153, Int.negSucc 1779495114988671714, Int.ofNat 251685533939775848, Int.ofNat 774781063145170440, Int.negSucc 1160963616282329001, Int.ofNat 1012447154508542408,
    Int.negSucc 581977003273408094, Int.ofNat 134113187975709754, Int.ofNat 159151620469732317, Int.negSucc 253294221527459327, Int.ofNat 201107521035979907, Int.negSucc 91778240139843123, Int.negSucc 2402962137894207, Int.ofNat 49909703287835238,
    Int.negSucc 54940833280036348, Int.ofNat 38085932950765196, Int.negSucc 18490811951522250, Int.ofNat 5673630004750001, Int.negSucc 396951761461854, Int.negSucc 522436035635428, Int.ofNat 148225954169330, Int.ofNat 100061568919800,
    Int.negSucc 65196243139911, Int.negSucc 17643100153117, Int.ofNat 28673492058206, Int.ofNat 1852421697601, Int.negSucc 16290988694260, Int.ofNat 7170872117339, Int.ofNat 5285659175427, Int.negSucc 7833699093962,
    Int.ofNat 3448574439561, Int.negSucc 805988887404, Int.negSucc 311733101765, Int.ofNat 899469216942, Int.negSucc 3056498994557, Int.ofNat 3841930417519, Int.negSucc 1402540125214, Int.negSucc 1983207016782,
    Int.ofNat 4846342042756, Int.negSucc 2997000962669, Int.negSucc 397382918653, Int.ofNat 4010244998925, Int.negSucc 4114432678181, Int.ofNat 350123538569, Int.ofNat 2965471510868, Int.negSucc 4323877574716,
    Int.ofNat 755179596452, Int.ofNat 3619149577367, Int.negSucc 3074302399333, Int.ofNat 474386504, Int.ofNat 4170997735845, Int.negSucc 2018601579142, Int.negSucc 3427843545398, Int.ofNat 2985643574152,
    Int.ofNat 1578093874738, Int.negSucc 4174043746386, Int.ofNat 213208899685, Int.ofNat 5822257382311, Int.ofNat 116644059883, Int.negSucc 5680570625025, Int.negSucc 1291772937386, Int.ofNat 4508684591094,
    Int.ofNat 3166124847413, Int.negSucc 2000799838738, Int.negSucc 3808304701996, Int.negSucc 305063767522, Int.ofNat 3808583225513, Int.ofNat 4234628405694, Int.ofNat 1740488699963, Int.negSucc 1072546571737,
    Int.negSucc 2579323874022, Int.negSucc 2572799346024, Int.negSucc 1851386148871, Int.negSucc 1074090667404, Int.negSucc 519648371567, Int.negSucc 220175828219, Int.negSucc 80409156792, Int.negSucc 26573807207
],
  [
    Int.ofNat 1701156445288377887, Int.negSucc 3417400372460362509, Int.ofNat 3417418680070756305, Int.negSucc 3295660194514553528, Int.ofNat 2953232231584483566, Int.negSucc 2366607165781080204, Int.ofNat 1613597924217968625, Int.negSucc 844095100440790145,
    Int.ofNat 214436089326749711, Int.ofNat 176999349705049773, Int.negSucc 320353330674260831, Int.ofNat 281019088483757440, Int.negSucc 157092809968818821, Int.ofNat 34023036156648153, Int.ofNat 41906870282273940, Int.negSucc 64832232607324626,
    Int.ofNat 53234167651528075, Int.negSucc 30367119438221889, Int.ofNat 11658328222749921, Int.negSucc 1930624529619680, Int.negSucc 881570791209449, Int.ofNat 664484082711592, Int.negSucc 46644235649651, Int.negSucc 138417927972388,
    Int.ofNat 46793150725520, Int.ofNat 37952158267231, Int.negSucc 33700348343668, Int.ofNat 209559344654, Int.ofNat 11607543332513, Int.negSucc 2616714665697, Int.negSucc 4180444566020, Int.ofNat 519942649710,
    Int.ofNat 5185780929119, Int.negSucc 5945951530169, Int.ofNat 972791854275, Int.ofNat 3232390402123, Int.negSucc 4841482260548, Int.ofNat 3367885503654, Int.negSucc 561667727814, Int.negSucc 1640862953201,
    Int.ofNat 3949459199038, Int.negSucc 2823934624661, Int.ofNat 574891211499, Int.ofNat 2958060672156, Int.negSucc 4076095896456, Int.ofNat 940418564124, Int.ofNat 2465432098201, Int.negSucc 4235923607561,
    Int.ofNat 971138346633, Int.ofNat 3713945183069, Int.negSucc 3486049850709, Int.ofNat 11633604550, Int.ofNat 4803198439613, Int.negSucc 2713845129048, Int.negSucc 3394113064253, Int.ofNat 3708758708634,
    Int.ofNat 698939296464, Int.negSucc 4031254139590, Int.ofNat 1063168133545, Int.ofNat 5036047237636, Int.negSucc 42002182014, Int.negSucc 5115718134735, Int.negSucc 1599516718920, Int.ofNat 4561622391778,
    Int.ofNat 3401920783519, Int.negSucc 2388653554585, Int.negSucc 3792578272190, Int.negSucc 4874795400, Int.ofNat 3772273212825, Int.ofNat 4215735828539, Int.ofNat 1683549056314, Int.negSucc 1190535434623,
    Int.negSucc 2582146720514, Int.negSucc 2564007088710, Int.negSucc 1830223698192, Int.negSucc 1046692381316, Int.negSucc 509365078013, Int.negSucc 211241096133, Int.negSucc 78167615047, Int.negSucc 25145076284
],
  [
    Int.negSucc 4643241638949158222, Int.ofNat 8914852138745828518, Int.negSucc 7863533424182092935, Int.ofNat 6310871725654407774, Int.negSucc 4514012924253389215, Int.ofNat 2754261232286077051, Int.negSucc 1274953979903004633, Int.ofNat 228774954474833607,
    Int.ofNat 348313630664681061, Int.negSucc 527469993205454968, Int.ofNat 446460845048051909, Int.negSucc 255575225766321179, Int.ofNat 71548009606650118, Int.ofNat 45074004717594544, Int.negSucc 86358267922676200, Int.ofNat 76158943890558550,
    Int.negSucc 45981761135584284, Int.ofNat 18559731896326074, Int.negSucc 2875569464296662, Int.negSucc 2303837175505967, Int.ofNat 2067790767120828, Int.negSucc 655557254310124, Int.negSucc 108559349686243, Int.ofNat 169366098502810,
    Int.negSucc 15566592118000, Int.negSucc 50875144037205, Int.ofNat 21024609328882, Int.ofNat 16902020621307, Int.negSucc 18670944964721, Int.ofNat 2088610538950, Int.ofNat 7751772386067, Int.negSucc 6146515679652,
    Int.ofNat 1552922790716, Int.negSucc 1098801728707, Int.ofNat 1125386309116, Int.ofNat 88960810873, Int.negSucc 3256278572886, Int.ofNat 4432709191472, Int.negSucc 1764010045195, Int.negSucc 1778690717227,
    Int.ofNat 4779141843779, Int.negSucc 3128043749051, Int.negSucc 81116798622, Int.ofNat 3646759442532, Int.negSucc 4157289971959, Int.ofNat 747346214415, Int.ofNat 2611107853750, Int.negSucc 4390190835979,
    Int.ofNat 1252809544726, Int.ofNat 3321526897880, Int.negSucc 3311622475951, Int.ofNat 547454281450, Int.ofNat 3985672143849, Int.negSucc 2520852583881, Int.negSucc 3005087851940, Int.ofNat 3168374084070,
    Int.ofNat 1142135122390, Int.negSucc 4080988187988, Int.ofNat 630152297734, Int.ofNat 5737430291105, Int.negSucc 323018365425, Int.negSucc 5785148784736, Int.negSucc 850116958682, Int.ofNat 4785921175936,
    Int.ofNat 2826035090967, Int.negSucc 2348033919400, Int.negSucc 3678367290827, Int.ofNat 28875078283, Int.ofNat 3987472923693, Int.ofNat 4149152952755, Int.ofNat 1505595768368, Int.negSucc 1252724976814,
    Int.negSucc 2634234273752, Int.negSucc 2542614660411, Int.negSucc 1789389859524, Int.negSucc 1021340382477, Int.negSucc 486920313038, Int.negSucc 203348383275, Int.negSucc 73360123821, Int.negSucc 23877187254
],
  [
    Int.ofNat 5229059943394229864, Int.negSucc 9890410932466777994, Int.ofNat 8321822738674270516, Int.negSucc 6112950500933975311, Int.ofNat 3737694087433971888, Int.negSucc 1642882113518208210, Int.ofNat 130520411442704740, Int.ofNat 699293440029488747,
    Int.negSucc 933234024375059824, Int.ofNat 774266667765640401, Int.negSucc 450911223777271994, Int.ofNat 142568898559335207, Int.ofNat 56571205440957638, Int.negSucc 132947056942669982, Int.ofNat 122841758805404109, Int.negSucc 76112331298450082,
    Int.ofNat 30583480905016206, Int.negSucc 3053901942672073, Int.negSucc 6592739572362100, Int.ofNat 6027737552171484, Int.negSucc 2674732478260045, Int.ofNat 358943516961728, Int.ofNat 324632556510318, Int.negSucc 179381650573157,
    Int.negSucc 34022585305592, Int.ofNat 72062962515160, Int.negSucc 15920672327905, Int.negSucc 18834928027779, Int.ofNat 11140371087528, Int.ofNat 5932361083618, Int.negSucc 7809968325399, Int.negSucc 1562782602872,
    Int.ofNat 7466019496557, Int.negSucc 5973249614857, Int.ofNat 250245871701, Int.ofNat 3084702447058, Int.negSucc 4030876790384, Int.ofNat 3210105964942, Int.negSucc 1281105609338, Int.negSucc 775173783562,
    Int.ofNat 3788836685465, Int.negSucc 3450219379428, Int.ofNat 1340482390315, Int.ofNat 2631247621977, Int.negSucc 4454428383511, Int.ofNat 1585974668675, Int.ofNat 2036309459768, Int.negSucc 4377697134558,
    Int.ofNat 1608056861912, Int.ofNat 3363883444228, Int.negSucc 3674229498875, Int.ofNat 505143311166, Int.ofNat 4588668420189, Int.negSucc 3180432293869, Int.negSucc 3052214294468, Int.ofNat 4051886736772,
    Int.ofNat 211204529942, Int.negSucc 4156440512884, Int.ofNat 1805305686358, Int.ofNat 5002633753471, Int.negSucc 900946858771, Int.negSucc 5105410828141, Int.negSucc 876494780585, Int.ofNat 4734919699843,
    Int.ofNat 2967474174817, Int.negSucc 2763127320391, Int.negSucc 3670211099923, Int.ofNat 459080448983, Int.ofNat 4020480729648, Int.ofNat 4060822381629, Int.ofNat 1378128671135, Int.negSucc 1422054800874,
    Int.negSucc 2654963983647, Int.negSucc 2515725087806, Int.negSucc 1748422679371, Int.negSucc 977388466606, Int.negSucc 466292313300, Int.negSucc 190014049233, Int.negSucc 68940391354, Int.negSucc 21837262261
],
  [
    Int.negSucc 3695101638471123366, Int.ofNat 6838929371215779248, Int.negSucc 5341526807824330212, Int.ofNat 3309425229521936021, Int.negSucc 1260830069005474928, Int.negSucc 354636864556084771, Int.ofNat 1287555947514334488, Int.negSucc 1530716983595949614,
    Int.ofNat 1268621809788496122, Int.negSucc 770473039406396761, Int.ofNat 279568506859020093, Int.ofNat 57434606793116729, Int.negSucc 204711675933150004, Int.ofNat 206190596862966516, Int.negSucc 136274358489791268, Int.ofNat 58611032778947227,
    Int.negSucc 6734015629574250, Int.negSucc 14267529590424151, Int.ofNat 14925449983791205, Int.negSucc 8244403296304248, Int.ofNat 2407556231787874, Int.ofNat 196037590401691, Int.negSucc 514162548517600, Int.ofNat 128897100312677,
    Int.ofNat 100580141867689, Int.negSucc 76250544996863, Int.negSucc 9911060890037, Int.ofNat 37549456053437, Int.negSucc 14483647561831, Int.negSucc 7647840535371, Int.ofNat 9058754786287, Int.negSucc 1707036293337,
    Int.negSucc 1081055158567, Int.negSucc 2422329437774, Int.ofNat 3551196997286, Int.negSucc 872829251734, Int.negSucc 3684004425020, Int.ofNat 5157392315842, Int.negSucc 2164200537806, Int.negSucc 1361069388514,
    Int.ofNat 4437306040585, Int.negSucc 3215683425945, Int.ofNat 505987536447, Int.ofNat 2880596116828, Int.negSucc 4119181971363, Int.ofNat 1418448344015, Int.ofNat 1927303492823, Int.negSucc 4389787745455,
    Int.ofNat 2065570960163, Int.ofNat 2745323040257, Int.negSucc 3632936000738, Int.ofNat 1455302837065, Int.ofNat 3597925735846, Int.negSucc 3314974405388, Int.negSucc 2227327470100, Int.ofNat 3407467544468,
    Int.ofNat 362047561874, Int.negSucc 3814948157420, Int.ofNat 1343354417945, Int.ofNat 5447165347130, Int.negSucc 1051007100623, Int.negSucc 5818973850521, Int.negSucc 109345460727, Int.ofNat 5153771008845,
    Int.ofNat 2223135646428, Int.negSucc 2886472750422, Int.negSucc 3399765165984, Int.ofNat 596885081973, Int.ofNat 4238843130683, Int.ofNat 3966388953041, Int.ofNat 1109546198066, Int.negSucc 1536952738099,
    Int.negSucc 2706301604680, Int.negSucc 2481666783667, Int.negSucc 1684787600493, Int.negSucc 935975086042, Int.negSucc 435542781674, Int.negSucc 177500208106, Int.negSucc 62747933285, Int.negSucc 19897858332
],
  [
    Int.ofNat 1201726476498216285, Int.negSucc 2018941473568069938, Int.ofNat 1001472489453661862, Int.ofNat 297950184122093934, Int.negSucc 1457529045034711683, Int.ofNat 2148017465658673077, Int.negSucc 2242632619156012059, Int.ofNat 1831991562764282424,
    Int.negSucc 1150842138464940311, Int.ofNat 462371723064895429, Int.ofNat 42837359068897186, Int.negSucc 294080166970309260, Int.ofNat 327766566687501740, Int.negSucc 236821846352557566, Int.ofNat 115206560371715218, Int.negSucc 22714467625507591,
    Int.negSucc 22284028298649304, Int.ofNat 29944617037257268, Int.negSucc 20033290018326992, Int.ofNat 8181291678884759, Int.negSucc 1194102439621962, Int.negSucc 895249962181366, Int.ofNat 610995568943374, Int.negSucc 14191858233746,
    Int.negSucc 168096613658513, Int.ofNat 69397132779085, Int.ofNat 31669168859490, Int.negSucc 36658805424383, Int.negSucc 808066303792, Int.ofNat 18737621081566, Int.negSucc 8730115560677, Int.negSucc 6320801290030,
    Int.ofNat 9392218693997, Int.negSucc 4541762190894, Int.negSucc 790908653233, Int.ofNat 2110181063824, Int.negSucc 2416674131457, Int.ofNat 3070225865833, Int.negSucc 2501187509478, Int.ofNat 512084765364,
    Int.ofNat 3538610472521, Int.negSucc 4272644256426, Int.ofNat 2348611979175, Int.ofNat 2105414909309, Int.negSucc 4820175616446, Int.ofNat 2432391419574, Int.ofNat 1317671650278, Int.negSucc 4393954227637,
    Int.ofNat 2480964150958, Int.ofNat 2694807829005, Int.negSucc 3762218013180, Int.ofNat 1237836399322, Int.ofNat 4050756306705, Int.negSucc 3732353930858, Int.negSucc 2422819680537, Int.ofNat 4379689649491,
    Int.negSucc 497818961540, Int.negSucc 4190102427343, Int.ofNat 2841605145410, Int.ofNat 4825347158285, Int.negSucc 2161210668741, Int.negSucc 4961922814945, Int.ofNat 256452046096, Int.ofNat 4870295955373,
    Int.ofNat 2222344019423, Int.negSucc 3238704593767, Int.negSucc 3384080862580, Int.ofNat 1148279779545, Int.ofNat 4327838387777, Int.ofNat 3772941645655, Int.ofNat 910536804752, Int.negSucc 1741253873931,
    Int.negSucc 2735503311978, Int.negSucc 2429046070763, Int.negSucc 1623657528020, Int.negSucc 877777293761, Int.negSucc 406369557625, Int.negSucc 161330125356, Int.negSucc 56784330655, Int.negSucc 17576764750
]
]

private def c2_HH_4_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 917554888022088038, Int.negSucc 2005001450435511871, Int.ofNat 2422629717922325860, Int.negSucc 2857651649471703874, Int.ofNat 3054450008938840940, Int.negSucc 2853316145807237244, Int.ofNat 2259274341720643048, Int.negSucc 1429178941059402982,
    Int.ofNat 591762549297460148, Int.ofNat 52996290363605970, Int.negSucc 405387764915556094, Int.ofNat 481177558412578100, Int.negSucc 375753160905422233, Int.ofNat 205581273710584984, Int.negSucc 58999073670652137, Int.negSucc 24935030564784001,
    Int.ofNat 49688485165045134, Int.negSucc 39836446552153153, Int.ofNat 20366502018846066, Int.negSucc 5759850482511019, Int.negSucc 593580241600173, Int.ofNat 1442240125115992, Int.negSucc 495399998171751, Int.negSucc 173641561978413,
    Int.ofNat 219778074452066, Int.negSucc 31757905406573, Int.negSucc 68248882861134, Int.ofNat 44903673647625, Int.ofNat 5221394440329, Int.negSucc 18579458544163, Int.ofNat 4286790096146, Int.ofNat 6092260597470,
    Int.negSucc 2674259135041, Int.negSucc 5620597407150, Int.ofNat 6385382315396, Int.negSucc 1303511609565, Int.negSucc 4247333021336, Int.ofNat 5484378155813, Int.negSucc 2340366988338, Int.negSucc 563048020827,
    Int.ofNat 3498759694492, Int.negSucc 3104882462788, Int.ofNat 1438473924724, Int.ofNat 1534890496845, Int.negSucc 3860137619835, Int.ofNat 2335036158777, Int.ofNat 827420745247, Int.negSucc 4160814113181,
    Int.ofNat 3117364720735, Int.ofNat 1813623306140, Int.negSucc 3907064935502, Int.ofNat 2657082361497, Int.ofNat 2912512679067, Int.negSucc 4289748502883, Int.negSucc 1032489521214, Int.ofNat 3595062466509,
    Int.negSucc 798043502431, Int.negSucc 3226515591454, Int.ofNat 2349023307304, Int.ofNat 4743192042214, Int.negSucc 2034557553554, Int.negSucc 5568205963419, Int.ofNat 911279881290, Int.ofNat 5453149377479,
    Int.ofNat 1326496689487, Int.negSucc 3533447832708, Int.negSucc 2890248976834, Int.ofNat 1398557325832, Int.ofNat 4488026859086, Int.ofNat 3631300162532, Int.ofNat 553848455700, Int.negSucc 1897296762895,
    Int.negSucc 2767788773605, Int.negSucc 2376532974784, Int.negSucc 1537409390976, Int.negSucc 822459220791, Int.negSucc 370150382917, Int.negSucc 145656131233, Int.negSucc 50057344833, Int.negSucc 15283031683
],
  [
    Int.negSucc 1851535842280901962, Int.ofNat 3700786043729944976, Int.negSucc 3648934958885366611, Int.ofNat 3442484867188531978, Int.negSucc 2987953317429108917, Int.ofNat 2273256256971508891, Int.negSucc 1394171109134959880, Int.ofNat 522330199133133562,
    Int.ofNat 166249377602440489, Int.negSucc 562461589228898546, Int.ofNat 659285638066425477, Int.negSucc 538160692971331351, Int.ofNat 320739998442154979, Int.negSucc 115025850337236672, Int.negSucc 18497472027139699, Int.ofNat 71047895551496191,
    Int.negSucc 67341418837627013, Int.ofNat 40784509373465226, Int.negSucc 15690485804684956, Int.ofNat 1717495977102794, Int.ofNat 2325012314878402, Int.negSucc 1583632961550532, Int.ofNat 171479084044619, Int.ofNat 364957654405302,
    Int.negSucc 213190927275241, Int.negSucc 30841423639637, Int.ofNat 92069243994701, Int.negSucc 26740093954368, Int.negSucc 29047737973468, Int.ofNat 27740144792462, Int.negSucc 1568319602364, Int.negSucc 12633499392214,
    Int.ofNat 8024751187759, Int.negSucc 724160616350, Int.negSucc 1308463627033, Int.negSucc 471966032628, Int.ofNat 3634373205, Int.ofNat 3193391756372, Int.negSucc 4161223221909, Int.ofNat 1990753860176,
    Int.ofNat 3187534715904, Int.negSucc 5009849192461, Int.ofNat 3321513963067, Int.ofNat 1341812867089, Int.negSucc 4870966103905, Int.ofNat 3271694913391, Int.ofNat 256234260225, Int.negSucc 4035922524092,
    Int.ofNat 3435472663589, Int.ofNat 1571834912285, Int.negSucc 3511103020014, Int.ofNat 2158685197447, Int.ofNat 2960349752706, Int.negSucc 4160343526306, Int.negSucc 1402184292263, Int.ofNat 4440458699869,
    Int.negSucc 1352244950495, Int.negSucc 3930111380515, Int.ofNat 4005247742547, Int.ofNat 4351877706715, Int.negSucc 3703096913978, Int.negSucc 4540256059382, Int.ofNat 1787205908756, Int.ofNat 4817462080608,
    Int.ofNat 1095023942198, Int.negSucc 3693102746694, Int.negSucc 2822234132536, Int.ofNat 2028338849499, Int.ofNat 4605752552418, Int.ofNat 3297720071982, Int.ofNat 282769612169, Int.negSucc 2110078521870,
    Int.negSucc 2791236685942, Int.negSucc 2291104685846, Int.negSucc 1456248217970, Int.negSucc 753839040413, Int.negSucc 335052603534, Int.negSucc 128520322949, Int.negSucc 43373918343, Int.negSucc 13021331568
],
  [
    Int.ofNat 1579337653562234882, Int.negSucc 3070722117822105177, Int.ofNat 2797255586927617328, Int.negSucc 2324666848645414419, Int.ofNat 1669389887203497061, Int.negSucc 904236454637252033, Int.ofNat 154096140841438626, Int.ofNat 442142754059134936,
    Int.negSucc 784415374727327954, Int.ofNat 850086314340592855, Int.negSucc 697808260021236699, Int.ofNat 436347705488894014, Int.negSucc 176878723207825889, Int.negSucc 6606729539317150, Int.ofNat 92356625082470333, Int.negSucc 100539164158787267,
    Int.ofNat 69311889848279487, Int.negSucc 32367194870359517, Int.ofNat 7571811056530176, Int.ofNat 2463650765192519, Int.negSucc 3242527752757748, Int.ofNat 1137857857611878, Int.ofNat 315695320813254, Int.negSucc 502376013957979,
    Int.ofNat 141338838716857, Int.ofNat 109937171472430, Int.negSucc 106431867602805, Int.ofNat 9174670378667, Int.ofNat 37047511185927, Int.negSucc 18331914899827, Int.negSucc 10576152790677, Int.ofNat 13927647837813,
    Int.negSucc 147310949857, Int.negSucc 10344703769416, Int.ofNat 7865923948616, Int.negSucc 473022437534, Int.negSucc 4329619130231, Int.ofNat 4596352434999, Int.negSucc 2110814491656, Int.ofNat 890628170462,
    Int.ofNat 1654863660606, Int.negSucc 2686755768625, Int.ofNat 2751167924474, Int.negSucc 469300053531, Int.negSucc 3243441675636, Int.ofNat 3364286269336, Int.negSucc 688253305538, Int.negSucc 3501356628172,
    Int.ofNat 4202411131001, Int.ofNat 515437765111, Int.negSucc 3922725603885, Int.ofNat 3941166328650, Int.ofNat 1852571092908, Int.negSucc 5205916565014, Int.ofNat 561721369168, Int.ofNat 3573211880661,
    Int.negSucc 2291059427932, Int.negSucc 2160113750587, Int.ofNat 3575171129269, Int.ofNat 3390076534609, Int.negSucc 3177690036658, Int.negSucc 4751776157159, Int.ofNat 2134181966795, Int.ofNat 5442248299734,
    Int.ofNat 141131942580, Int.negSucc 4135815839960, Int.negSucc 2062119160337, Int.ofNat 2398017624550, Int.ofNat 4626627578002, Int.ofNat 3080882921334, Int.negSucc 143786700524, Int.negSucc 2288916109129,
    Int.negSucc 2783790331906, Int.negSucc 2213617642466, Int.negSucc 1350073123564, Int.negSucc 687960551461, Int.negSucc 296851431724, Int.negSucc 111486217815, Int.negSucc 36960044188, Int.negSucc 10717992209
],
  [
    Int.negSucc 658541983043225376, Int.ofNat 1223983594362659988, Int.negSucc 953461553584510906, Int.ofNat 536610211257155394, Int.negSucc 35166832605364653, Int.negSucc 459418142924366418, Int.ofNat 844800897236453549, Int.negSucc 1040457607036437132,
    Int.ofNat 1018557908652201123, Int.negSucc 815444019263787241, Int.ofNat 516034380441291113, Int.negSucc 218616313870069545, Int.negSucc 2086109608571812, Int.ofNat 116215158100273233, Int.negSucc 137329371759141340, Int.ofNat 103702451674832936,
    Int.negSucc 55228287724082770, Int.ofNat 17672116371335945, Int.ofNat 1026604869862764, Int.negSucc 5181465373003918, Int.ofNat 2924322151405293, Int.negSucc 235813172017334, Int.negSucc 751154764923193, Int.ofNat 476505958836205,
    Int.ofNat 13958825767258, Int.negSucc 183872356492910, Int.ofNat 88883887407554, Int.ofNat 31556957867576, Int.negSucc 56114230722236, Int.ofNat 17008981949029, Int.ofNat 14356824505680, Int.negSucc 14292698678685,
    Int.ofNat 131516831556, Int.ofNat 4408426514548, Int.ofNat 464113896230, Int.negSucc 4835432057957, Int.ofNat 2449420090708, Int.ofNat 3840552349170, Int.negSucc 5716672299629, Int.ofNat 3106629545230,
    Int.ofNat 2647529556014, Int.negSucc 5107703182237, Int.ofNat 3799422566709, Int.ofNat 288316298000, Int.negSucc 4178377822605, Int.ofNat 3778548691369, Int.negSucc 1140765849259, Int.negSucc 3009609455296,
    Int.ofNat 4205567874513, Int.negSucc 88124639594, Int.negSucc 2647886022026, Int.ofNat 3135383305716, Int.ofNat 1113173230781, Int.negSucc 4170583375890, Int.ofNat 66138719424, Int.ofNat 3899017030554,
    Int.negSucc 2181213714045, Int.negSucc 3112504841143, Int.ofNat 4974065538427, Int.ofNat 3400785924872, Int.negSucc 5238255259844, Int.negSucc 3678767593185, Int.ofNat 3580368567538, Int.ofNat 4392474174246,
    Int.negSucc 429661688317, Int.negSucc 3945716689134, Int.negSucc 1867883632683, Int.ofNat 3013954783637, Int.ofNat 4726954304745, Int.ofNat 2586421072807, Int.negSucc 481454918546, Int.negSucc 2473840729581,
    Int.negSucc 2783845213455, Int.negSucc 2091680332745, Int.negSucc 1250606739916, Int.negSucc 614270996067, Int.negSucc 259091457229, Int.negSucc 95258616310, Int.negSucc 30414264978, Int.negSucc 8790273251
],
  [
    Int.negSucc 231519209957184895, Int.ofNat 516771799796786045, Int.negSucc 665209405711157529, Int.ofNat 870789592030186378, Int.negSucc 1075513273646447275, Int.ofNat 1212831753427281776, Int.negSucc 1227385980709535775, Int.ofNat 1096142059781573011,
    Int.negSucc 840267018801473592, Int.ofNat 519644488133692792, Int.negSucc 210728503890170057, Int.negSucc 22203950819427592, Int.ofNat 148563030542085306, Int.negSucc 176293969607147697, Int.ofNat 140078211337292358, Int.negSucc 81339694194591664,
    Int.ofNat 31022739981853109, Int.negSucc 2231389985783024, Int.negSucc 6965577963134769, Int.ofNat 5438588857137076, Int.negSucc 1471053077103978, Int.negSucc 785281709721453, Int.ofNat 955862111877147, Int.negSucc 282961068414192,
    Int.negSucc 186382627453798, Int.ofNat 209734679637967, Int.negSucc 38696923997120, Int.negSucc 65739529904719, Int.ofNat 49037754701516, Int.ofNat 6779926803797, Int.negSucc 29344100328516, Int.ofNat 13108004688087,
    Int.ofNat 7932246464274, Int.negSucc 13170918813577, Int.ofNat 5443900222907, Int.ofNat 1435123205625, Int.negSucc 2616066327224, Int.ofNat 1840438681745, Int.negSucc 1664802046254, Int.ofNat 3217355706897,
    Int.negSucc 1074342384038, Int.negSucc 2011110205601, Int.ofNat 4290148254134, Int.negSucc 2896852114042, Int.negSucc 2200005738158, Int.ofNat 4178500024935, Int.negSucc 2405355018609, Int.negSucc 2226138109434,
    Int.ofNat 4915836072743, Int.negSucc 995371608976, Int.negSucc 3395669553562, Int.ofNat 4868593344006, Int.ofNat 430606341328, Int.negSucc 5651942029580, Int.ofNat 2349830966525, Int.ofNat 3157503434058,
    Int.negSucc 3885986970483, Int.negSucc 545098780406, Int.ofNat 4815167156820, Int.ofNat 1233988654204, Int.negSucc 4279720298168, Int.negSucc 3094734558442, Int.ofNat 3382972877710, Int.ofNat 4818699487236,
    Int.negSucc 1244508483431, Int.negSucc 4453785332268, Int.negSucc 860097556344, Int.ofNat 3492055061966, Int.ofNat 4520357930690, Int.ofNat 2264143671433, Int.negSucc 937438354133, Int.negSucc 2648938636930,
    Int.negSucc 2718076096587, Int.negSucc 1984243138614, Int.negSucc 1130581819737, Int.negSucc 542499547557, Int.negSucc 222596557503, Int.negSucc 78733005042, Int.negSucc 24989772589, Int.negSucc 6771906643
],
  [
    Int.ofNat 673329885063773678, Int.negSucc 1355509013595073374, Int.ofNat 1373252173043843141, Int.negSucc 1375847253874213454, Int.ofNat 1331302467331335193, Int.negSucc 1211419929669293924, Int.ofNat 1005056242368274437, Int.negSucc 727297395764263190,
    Int.ofNat 418867983514353769, Int.negSucc 134028258419348749, Int.negSucc 78620640935114334, Int.ofNat 193533983085587560, Int.negSucc 215432490403227473, Int.ofNat 173384300385949655, Int.negSucc 105816778291904404, Int.ofNat 44722295892629031,
    Int.negSucc 6432600252684992, Int.negSucc 8422465415910375, Int.ofNat 8406988751447857, Int.negSucc 3398193131589234, Int.negSucc 419842292213229, Int.ofNat 1439475361671700, Int.negSucc 770714299372095, Int.negSucc 55867495594440,
    Int.ofNat 333399524079035, Int.negSucc 176903274204856, Int.negSucc 33730732369285, Int.ofNat 95010774513348, Int.negSucc 39630432165495, Int.negSucc 18939189517053, Int.ofNat 25433045584139, Int.negSucc 2429848059119,
    Int.negSucc 12779751632241, Int.ofNat 6355170937769, Int.ofNat 5752018813839, Int.negSucc 9170049221316, Int.ofNat 3292226878279, Int.ofNat 4723642095646, Int.negSucc 5884771763779, Int.ofNat 3121389038673,
    Int.ofNat 1623900997229, Int.negSucc 3801463174452, Int.ofNat 3271050570207, Int.negSucc 1101573636674, Int.negSucc 2338134175074, Int.ofNat 3580036693271, Int.negSucc 2709357119090, Int.negSucc 1122299858603,
    Int.ofNat 4434118196583, Int.negSucc 2181072655452, Int.negSucc 1005609595511, Int.ofNat 3920744117059, Int.negSucc 1499989453652, Int.negSucc 3451358382758, Int.ofNat 1893191994136, Int.ofNat 2432195340506,
    Int.negSucc 2697876305513, Int.negSucc 1487733913435, Int.ofNat 5255811654154, Int.ofNat 1822013722267, Int.negSucc 6254040614084, Int.negSucc 2257100182717, Int.ofNat 5292659273851, Int.ofNat 3424633141451,
    Int.negSucc 2230337063670, Int.negSucc 3772129925927, Int.negSucc 450319784361, Int.ofNat 3948190491083, Int.ofNat 4535603581685, Int.ofNat 1620037946829, Int.negSucc 1323127379689, Int.negSucc 2764130787710,
    Int.negSucc 2676467150906, Int.negSucc 1828317708728, Int.negSucc 1017168853871, Int.negSucc 470145850158, Int.negSucc 185726741314, Int.negSucc 64951307961, Int.negSucc 19305335170, Int.negSucc 5332609081
],
  [
    Int.negSucc 631406275286387608, Int.ofNat 1244677204817995260, Int.negSucc 1187192957009790316, Int.ofNat 1083034248073789072, Int.negSucc 925870995023916421, Int.ofNat 717224154736844464, Int.negSucc 471953185080084353, Int.ofNat 218935128085655450,
    Int.ofNat 4959735674138731, Int.negSucc 166206503629436206, Int.ofNat 246480372744713800, Int.negSucc 249186885393155147, Int.ofNat 197152264298419982, Int.negSucc 122594884330839463, Int.ofNat 54510544058028823, Int.negSucc 9574984569771756,
    Int.negSucc 9887654490960708, Int.ofNat 11503353487521723, Int.negSucc 5750985219574469, Int.ofNat 332376570200470, Int.ofNat 1836350500025006, Int.negSucc 1423243625383428, Int.ofNat 275000148719407, Int.ofNat 375190707567558,
    Int.negSucc 350608645431077, Int.ofNat 62154363259791, Int.ofNat 113786171821462, Int.negSucc 96508692160192, Int.ofNat 4068760693634, Int.ofNat 44407004585898, Int.negSucc 30395666835700, Int.negSucc 2785147425305,
    Int.ofNat 15653580785514, Int.negSucc 8085148764370, Int.negSucc 1511258224582, Int.ofNat 2252691250433, Int.ofNat 2068075459502, Int.negSucc 2232220629546, Int.negSucc 1688425095813, Int.ofNat 6064557109313,
    Int.negSucc 3911540225785, Int.negSucc 1315655309933, Int.ofNat 5486503406257, Int.negSucc 4993480327023, Int.negSucc 781808064144, Int.ofNat 4211323949674, Int.negSucc 3799453557567, Int.negSucc 272133739652,
    Int.ofNat 4660527674613, Int.negSucc 2322479735540, Int.negSucc 2039364994116, Int.ofNat 4772795607757, Int.negSucc 1166525668602, Int.negSucc 5076525302971, Int.ofNat 3842660140438, Int.ofNat 2208525969520,
    Int.negSucc 5076603556057, Int.ofNat 1462837780230, Int.ofNat 5669738776965, Int.negSucc 1614047512008, Int.negSucc 5009327444077, Int.negSucc 484542569471, Int.ofNat 4357650575282, Int.ofNat 3306790620064,
    Int.negSucc 2611833357419, Int.negSucc 4178929601502, Int.ofNat 684289052526, Int.ofNat 4483012451268, Int.ofNat 4033750404994, Int.ofNat 1171715310566, Int.negSucc 1744655431213, Int.negSucc 2901377761394,
    Int.negSucc 2541939803759, Int.negSucc 1690172705044, Int.negSucc 892755036570, Int.negSucc 398250993993, Int.negSucc 154196068703, Int.negSucc 50552335207, Int.negSucc 15249550260, Int.negSucc 3783038106
],
  [
    Int.ofNat 326664200121104326, Int.negSucc 630011680175959690, Int.ofNat 560884107086089035, Int.negSucc 449280922838478461, Int.ofNat 303154311310020649, Int.negSucc 137049841058706222, Int.negSucc 27854052079088052, Int.ofNat 166971636655411266,
    Int.negSucc 258595624409683748, Int.ofNat 291038962528781225, Int.negSucc 267225400409653031, Int.ofNat 204002024903700121, Int.negSucc 125931405531305449, Int.ofNat 56282349088872917, Int.negSucc 9438079405771718, Int.negSucc 11933269849804878,
    Int.ofNat 14380165167436909, Int.negSucc 8032202588015840, Int.ofNat 1232763433000607, Int.ofNat 2123180380087324, Int.negSucc 2141359920073578, Int.ofNat 761688736596038, Int.ofNat 320711332288876, Int.negSucc 545965620743310,
    Int.ofNat 241459937558752, Int.ofNat 73091409429648, Int.negSucc 152251414598687, Int.ofNat 62203730677266, Int.ofNat 31993414800476, Int.negSucc 47469876952409, Int.ofNat 9492272668895, Int.ofNat 20953147529165,
    Int.negSucc 19691079457334, Int.ofNat 206026955275, Int.ofNat 11788499564653, Int.negSucc 9296974350850, Int.ofNat 1370602247214, Int.ofNat 4297071892492, Int.negSucc 3092079519503, Int.ofNat 1729504205040,
    Int.negSucc 383336482179, Int.negSucc 576516866306, Int.ofNat 1532583494203, Int.negSucc 2756919586469, Int.ofNat 658472426133, Int.ofNat 2442338152321, Int.negSucc 4003952144532, Int.ofNat 1447555819930,
    Int.ofNat 3784000271785, Int.negSucc 4237130315339, Int.ofNat 1231104473435, Int.ofNat 4156934629485, Int.negSucc 4445262129467, Int.negSucc 1840813514856, Int.ofNat 3731444556641, Int.negSucc 53041286650,
    Int.negSucc 2546982467915, Int.ofNat 1006774973495, Int.ofNat 4290269210645, Int.negSucc 385953849392, Int.negSucc 6057880013539, Int.negSucc 292454975858, Int.ofNat 6334929926812, Int.ofNat 1844189388928,
    Int.negSucc 3966870941745, Int.negSucc 2957723448987, Int.ofNat 1377611421853, Int.ofNat 4600113708939, Int.ofNat 3880927465594, Int.ofNat 437381393499, Int.negSucc 2140287743949, Int.negSucc 2908865506103,
    Int.negSucc 2444300210498, Int.negSucc 1510753196103, Int.negSucc 772875529354, Int.negSucc 333651872139, Int.negSucc 121524409218, Int.negSucc 40128670647, Int.negSucc 10879354383, Int.negSucc 2851679331
]
]

private def c2_HH_4_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 19158908892287284, Int.ofNat 23125897219771369, Int.ofNat 20341948810473399, Int.negSucc 85695825162190430, Int.ofNat 162318684771417097, Int.negSucc 236186390864927708, Int.ofNat 292054825527348577, Int.negSucc 317047788260394869,
    Int.ofNat 304702843807892228, Int.negSucc 257752406142236472, Int.ofNat 187951535726288108, Int.negSucc 112433244642927555, Int.ofNat 47832946157570343, Int.negSucc 4758251888881600, Int.negSucc 14881812408458472, Int.ofNat 16674936641627095,
    Int.negSucc 9673202977742618, Int.ofNat 1902400822982500, Int.ofNat 2382319408010244, Int.negSucc 2839029009602077, Int.ofNat 1327521685962793, Int.ofNat 163856593541113, Int.negSucc 704735636990052, Int.ofNat 456552457079980,
    Int.negSucc 15525725295528, Int.negSucc 198330280784154, Int.ofNat 146275216339407, Int.negSucc 7346428852819, Int.negSucc 64800574285753, Int.ofNat 45073697814817, Int.ofNat 1587453264861, Int.negSucc 21919543495651,
    Int.ofNat 10038222779667, Int.ofNat 6564915133898, Int.negSucc 8067036054972, Int.negSucc 1053384168201, Int.ofNat 8411946908728, Int.negSucc 5055310304409, Int.negSucc 2723827139933, Int.ofNat 7826682761090,
    Int.negSucc 5225280211170, Int.negSucc 813058036648, Int.ofNat 5255966464527, Int.negSucc 5558455916862, Int.ofNat 831825775958, Int.ofNat 2819507278510, Int.negSucc 4117933907767, Int.ofNat 2149223234567,
    Int.ofNat 2860448180434, Int.negSucc 2877543248452, Int.ofNat 254793308538, Int.ofNat 2978272655826, Int.negSucc 2529044187959, Int.negSucc 2989962199265, Int.ofNat 4287926507445, Int.ofNat 759121497635,
    Int.negSucc 5097798934698, Int.ofNat 3338477615866, Int.ofNat 5561433462452, Int.negSucc 4565372287135, Int.negSucc 4935828940797, Int.ofNat 2797626540018, Int.ofNat 4661728975555, Int.ofNat 832756515094,
    Int.negSucc 3596314608829, Int.negSucc 3018546706951, Int.ofNat 2394700894990, Int.ofNat 5078791536127, Int.ofNat 3075917993494, Int.negSucc 130537110356, Int.negSucc 2448783071653, Int.negSucc 2971134540294,
    Int.negSucc 2244725317881, Int.negSucc 1347707123536, Int.negSucc 655580747209, Int.negSucc 267773178620, Int.negSucc 97129272007, Int.negSucc 28925289181, Int.negSucc 8234085876, Int.negSucc 1819121962
],
  [
    Int.negSucc 144994885350698880, Int.ofNat 294535555352405009, Int.negSucc 306520137618481373, Int.ofNat 321244940554529531, Int.negSucc 331811486492743470, Int.ofNat 330640165623728611, Int.negSucc 311585907307403794, Int.ofNat 272188024164447629,
    Int.negSucc 215218225263953224, Int.ofNat 148630520443043715, Int.negSucc 83505701517515724, Int.ofNat 30530193756078361, Int.ofNat 3587863893810886, Int.negSucc 18111539496547842, Int.ofNat 17764672766226911, Int.negSucc 10049738771397710,
    Int.ofNat 1883328200974345, Int.ofNat 2797000445681645, Int.negSucc 3479927061278190, Int.ofNat 1864623422108541, Int.negSucc 33122493783552, Int.negSucc 829191337429646, Int.ofNat 694477512426057, Int.negSucc 166151327969420,
    Int.negSucc 196381654296332, Int.ofNat 223122336577185, Int.negSucc 65728998335888, Int.negSucc 64323748520454, Int.ofNat 77852451441806, Int.negSucc 20082070922076, Int.negSucc 28522939416198, Int.ofNat 31542258179655,
    Int.negSucc 8020218055616, Int.negSucc 10416015545448, Int.ofNat 10622127206177, Int.negSucc 2153980419679, Int.negSucc 1576494116141, Int.ofNat 315142552185, Int.ofNat 2760373432224, Int.negSucc 150629131055,
    Int.negSucc 3548593710803, Int.ofNat 3920985205682, Int.negSucc 884436755636, Int.negSucc 4225617174738, Int.ofNat 3936088192039, Int.ofNat 513713520981, Int.negSucc 4235945303038, Int.ofNat 3870110108005,
    Int.ofNat 2145733180440, Int.negSucc 5315468312614, Int.ofNat 3278261762786, Int.ofNat 3465293466100, Int.negSucc 6648675659289, Int.ofNat 419083672520, Int.ofNat 4929941783008, Int.negSucc 3102824284951,
    Int.negSucc 1477814202632, Int.ofNat 3989529422972, Int.ofNat 1745752941167, Int.negSucc 2914757040262, Int.negSucc 4023379111966, Int.ofNat 1944356631748, Int.ofNat 5974564924657, Int.negSucc 199426555218,
    Int.negSucc 5055810541986, Int.negSucc 1400106087301, Int.ofNat 3356055190651, Int.ofNat 4700261717914, Int.ofNat 2679394591705, Int.negSucc 843220258638, Int.negSucc 2795268859272, Int.negSucc 2850195948575,
    Int.negSucc 2086350273807, Int.negSucc 1162596815454, Int.negSucc 539262040350, Int.negSucc 215961810708, Int.negSucc 71094640896, Int.negSucc 22012224051, Int.negSucc 5296322342, Int.negSucc 1308163571
],
  [
    Int.ofNat 160604950600999830, Int.negSucc 319071443890378823, Int.ofNat 311967742469451017, Int.negSucc 298086101996052514, Int.ofNat 275223374000312284, Int.negSucc 241855890212345272, Int.ofNat 198276762889153471, Int.negSucc 147358668485107659,
    Int.ofNat 94499902760549891, Int.negSucc 46504430032964161, Int.ofNat 9629991046576540, Int.ofNat 12484525947704435, Int.negSucc 20055182203927855, Int.ofNat 16901881405235789, Int.negSucc 8755261651147617, Int.ofNat 942401515632701,
    Int.ofNat 3426963277954912, Int.negSucc 3968317442141614, Int.ofNat 2211441351562123, Int.negSucc 147813294560573, Int.negSucc 952984821554208, Int.ofNat 926781442208718, Int.negSucc 336449175156002, Int.negSucc 170971241154133,
    Int.ofNat 304969403804426, Int.negSucc 157210730659209, Int.negSucc 29065344261372, Int.ofNat 97637688738275, Int.negSucc 54136321756177, Int.negSucc 14001577946027, Int.ofNat 37080642155759, Int.negSucc 16514766171542,
    Int.negSucc 11882077609820, Int.ofNat 19125846488946, Int.negSucc 5887659498484, Int.negSucc 7407533509264, Int.ofNat 10926135534597, Int.negSucc 3478056500840, Int.negSucc 3711911521026, Int.ofNat 5832887773004,
    Int.negSucc 3467699330164, Int.negSucc 306327783552, Int.ofNat 2486800736968, Int.negSucc 3615169055811, Int.ofNat 2349150929452, Int.negSucc 170601382757, Int.negSucc 2791139055624, Int.ofNat 4397859244911,
    Int.negSucc 516741161897, Int.negSucc 2180823793957, Int.ofNat 3125455030808, Int.negSucc 652486887549, Int.negSucc 3101694102575, Int.ofNat 611832583026, Int.ofNat 2956872099949, Int.negSucc 847922583584,
    Int.negSucc 3196383119338, Int.ofNat 4178752895260, Int.ofNat 3919141027046, Int.negSucc 6465438808218, Int.negSucc 3671846033977, Int.ofNat 5871083152158, Int.ofNat 3924333530302, Int.negSucc 2241364241795,
    Int.negSucc 3747715319654, Int.negSucc 864182287947, Int.ofNat 3920297946497, Int.ofNat 4949365403219, Int.ofNat 1660941966277, Int.negSucc 1479130503071, Int.negSucc 2918580868731, Int.negSucc 2806967466203,
    Int.negSucc 1842561426133, Int.negSucc 987853137577, Int.negSucc 440026138116, Int.negSucc 161412769142, Int.negSucc 54482581101, Int.negSucc 14343066610, Int.negSucc 3826533340, Int.negSucc 723557655
],
  [
    Int.negSucc 100246887223211221, Int.ofNat 196646009870793171, Int.negSucc 185110101664362865, Int.ofNat 166033689754448456, Int.negSucc 140041769472232936, Int.ofNat 108634396141829647, Int.negSucc 74439019757705534, Int.ofNat 41087842996552003,
    Int.negSucc 12601475335577908, Int.negSucc 7631671513172333, Int.ofNat 17934336826321611, Int.negSucc 18980417305313423, Int.ofNat 13614494059565456, Int.negSucc 5808024139782085, Int.negSucc 807685583945126, Int.ofNat 4173513728523816,
    Int.negSucc 4201577600000830, Int.ofNat 2261424546246726, Int.negSucc 105074203337284, Int.negSucc 1088446198685390, Int.ofNat 1113197206033725, Int.negSucc 479936310815362, Int.negSucc 139657169068473, Int.ofNat 371511776033819,
    Int.negSucc 246467269556735, Int.ofNat 11754077736917, Int.ofNat 118957047149121, Int.negSucc 101865102258149, Int.ofNat 16713940861240, Int.ofNat 40066172445621, Int.negSucc 38074838662332, Int.ofNat 6710121701459,
    Int.ofNat 14082559238483, Int.negSucc 10486902406433, Int.negSucc 2496709878359, Int.ofNat 7751145049139, Int.negSucc 919404111179, Int.negSucc 6903544042815, Int.ofNat 8207815557297, Int.negSucc 626153185587,
    Int.negSucc 6593656246478, Int.ofNat 7213328429615, Int.negSucc 2715595367592, Int.negSucc 4436042342300, Int.ofNat 5629582968536, Int.negSucc 1572134387477, Int.negSucc 2508324996092, Int.ofNat 4713397836310,
    Int.negSucc 142998986986, Int.negSucc 4230102359376, Int.ofNat 3798211834140, Int.ofNat 1661801395996, Int.negSucc 6551358182295, Int.ofNat 2484659398242, Int.ofNat 4703850348186, Int.negSucc 5485524657125,
    Int.ofNat 352635936021, Int.ofNat 6425956478351, Int.negSucc 2003475757527, Int.negSucc 5023756061715, Int.negSucc 85033085464, Int.ofNat 3859334713171, Int.ofNat 3672653410610, Int.negSucc 2240463506510,
    Int.negSucc 4795728821633, Int.ofNat 757561859526, Int.ofNat 4982932245443, Int.ofNat 4027384370116, Int.ofNat 993824532975, Int.negSucc 2025142069993, Int.negSucc 3144621252745, Int.negSucc 2566657856797,
    Int.negSucc 1633448077030, Int.negSucc 818319538294, Int.negSucc 337944661926, Int.negSucc 124775473860, Int.negSucc 36142414241, Int.negSucc 10422524488, Int.negSucc 2139315418, Int.negSucc 494492748
],
  [
    Int.ofNat 36657112305826373, Int.negSucc 70625141220902406, Int.ofNat 62809911453659002, Int.negSucc 50637391240224736, Int.ofNat 35435588997463482, Int.negSucc 19057599650276664, Int.ofNat 3716826415702969, Int.ofNat 8390693576543918,
    Int.negSucc 15600376731331338, Int.ofNat 17305289045523382, Int.negSucc 14226313714406358, Int.ofNat 8263791500578235, Int.negSucc 1869903528960777, Int.negSucc 2812783449449016, Int.ofNat 4697068073514817, Int.negSucc 3999518752713563,
    Int.ofNat 1904118708448514, Int.ofNat 171152291681156, Int.negSucc 1277236194699039, Int.ofNat 1256318602256650, Int.negSucc 577389107247561, Int.negSucc 116567942180541, Int.ofNat 423465784511943, Int.negSucc 327420700263372,
    Int.ofNat 65003965417981, Int.ofNat 119353352861000, Int.negSucc 134519100136539, Int.ofNat 43657977914144, Int.ofNat 40600687411611, Int.negSucc 58463173174709, Int.ofNat 22971034244660, Int.ofNat 15116780693797,
    Int.negSucc 25798919495470, Int.ofNat 12236725033441, Int.ofNat 4692750796107, Int.negSucc 8244640952198, Int.ofNat 3983137954750, Int.ofNat 1948673159671, Int.negSucc 1690041282942, Int.negSucc 1175635065561,
    Int.ofNat 887937401574, Int.ofNat 762005058831, Int.negSucc 2568652962188, Int.ofNat 422314716281, Int.ofNat 3288288187917, Int.negSucc 3643488786273, Int.negSucc 97575120262, Int.ofNat 5383747779914,
    Int.negSucc 4284417652272, Int.negSucc 393913181919, Int.ofNat 5481901009782, Int.negSucc 4983366103646, Int.negSucc 2469192521018, Int.ofNat 4736819046975, Int.negSucc 228509038187, Int.negSucc 1949397247250,
    Int.ofNat 753222203613, Int.ofNat 3037793850715, Int.ofNat 600343695388, Int.negSucc 5893353796869, Int.negSucc 1153813913410, Int.ofNat 7305101505394, Int.ofNat 2034187462239, Int.negSucc 4958938006283,
    Int.negSucc 2705100156629, Int.ofNat 1992448947779, Int.ofNat 4781705148700, Int.ofNat 3858194901568, Int.negSucc 40766786892, Int.negSucc 2625046429536, Int.negSucc 3046421962534, Int.negSucc 2407184515186,
    Int.negSucc 1380300984624, Int.negSucc 650580165444, Int.negSucc 264041252321, Int.negSucc 84728633684, Int.negSucc 26444756038, Int.negSucc 5916989700, Int.negSucc 1469536584, Int.negSucc 223324926
],
  [
    Int.negSucc 2778878812676566, Int.ofNat 4515240960520484, Int.negSucc 1591776898557740, Int.negSucc 2625285041968387, Int.ofNat 7243100121058598, Int.negSucc 11212798291334473, Int.ofNat 13550283573784078, Int.negSucc 13602299992160025,
    Int.ofNat 11280709615494652, Int.negSucc 7163619228369219, Int.ofNat 2375754317065742, Int.ofNat 1760993877516995, Int.negSucc 4196201029652304, Int.ofNat 4545653797117872, Int.negSucc 3206712432825365, Int.ofNat 1132634466510414,
    Int.ofNat 644172385211911, Int.negSucc 1470480000879269, Int.ofNat 1299759960329837, Int.negSucc 564911032073181, Int.negSucc 156270480848947, Int.ofNat 490392786674375, Int.negSucc 404201326757064, Int.ofNat 117079495588191,
    Int.ofNat 114607191590859, Int.negSucc 169303872820873, Int.ofNat 84612798647551, Int.ofNat 20156816911512, Int.negSucc 63372397885051, Int.ofNat 37754638435327, Int.ofNat 7527106510224, Int.negSucc 27674195045430,
    Int.ofNat 16436038536335, Int.ofNat 6762771534523, Int.negSucc 16071938746425, Int.ofNat 8973670610380, Int.ofNat 4642348821280, Int.negSucc 11109917215732, Int.ofNat 7432854863955, Int.ofNat 939063496745,
    Int.negSucc 6404265186069, Int.ofNat 6077110177011, Int.negSucc 2822574313390, Int.negSucc 2119829039914, Int.ofNat 3921547292642, Int.negSucc 2934479713631, Int.ofNat 1378796892852, Int.ofNat 2762661960705,
    Int.negSucc 2256861740795, Int.negSucc 383656100324, Int.ofNat 1635280979974, Int.negSucc 934088494625, Int.negSucc 2973564913786, Int.ofNat 3070014569919, Int.ofNat 2632308242334, Int.negSucc 5433240963299,
    Int.ofNat 2101917639782, Int.ofNat 6766556590324, Int.negSucc 5471728879670, Int.negSucc 5634914660990, Int.ofNat 4681321382227, Int.ofNat 4631650553673, Int.negSucc 362058548738, Int.negSucc 3522190062286,
    Int.negSucc 2714225506158, Int.ofNat 3027681556404, Int.ofNat 5606941258697, Int.ofNat 2535333237859, Int.negSucc 908783535548, Int.negSucc 2873585314998, Int.negSucc 3090668501243, Int.negSucc 2090530135997,
    Int.negSucc 1146281003574, Int.negSucc 515037498780, Int.negSucc 184650151413, Int.negSucc 62500050913, Int.negSucc 15319744404, Int.negSucc 4088401563, Int.negSucc 672318179, Int.negSucc 144447541
],
  [
    Int.negSucc 4540566997777731, Int.ofNat 9175253676987751, Int.negSucc 9370574523085841, Int.ofNat 9439972810806965, Int.negSucc 9076593415088188, Int.ofNat 8009904164189610, Int.negSucc 6114387933881824, Int.ofNat 3515481297253207,
    Int.negSucc 604025343152954, Int.negSucc 2029632044153221, Int.ofNat 3787572292403406, Int.negSucc 4278640055373182, Int.ofNat 3508091075315442, Int.negSucc 1894060649639054, Int.ofNat 122209491295735, Int.ofNat 1151589046670529,
    Int.negSucc 1568241804206311, Int.ofNat 1195832338383084, Int.negSucc 429810513106810, Int.negSucc 253299461426885, Int.ofNat 548670563042091, Int.negSucc 441098738077324, Int.ofNat 132596541860996, Int.ofNat 127142573263517,
    Int.negSucc 204892458047794, Int.ofNat 122378707807244, Int.ofNat 4822188754347, Int.negSucc 75712028674123, Int.ofNat 65217390544892, Int.negSucc 13916270663588, Int.negSucc 24011418030398, Int.ofNat 25932303360428,
    Int.negSucc 6187017317939, Int.negSucc 9129123594812, Int.ofNat 8253092191870, Int.ofNat 3168024415239, Int.negSucc 8472113979070, Int.ofNat 4901011938606, Int.ofNat 4498490973426, Int.negSucc 9290468314427,
    Int.ofNat 4444851074398, Int.ofNat 2218271659910, Int.negSucc 6908978284982, Int.ofNat 4144532976331, Int.ofNat 2833310650851, Int.negSucc 4953852607915, Int.ofNat 2468664112378, Int.ofNat 3940132633211,
    Int.negSucc 5899608140494, Int.ofNat 1294073098538, Int.ofNat 5658649500198, Int.negSucc 7337777913964, Int.negSucc 801336072570, Int.ofNat 7281693981118, Int.negSucc 3973813808652, Int.negSucc 1874693662203,
    Int.ofNat 5488800804158, Int.negSucc 276927578525, Int.negSucc 3561130300279, Int.negSucc 2061210262093, Int.ofNat 2023749709990, Int.ofNat 5706845790404, Int.negSucc 582733550556, Int.negSucc 5927912050852,
    Int.negSucc 471392101192, Int.ofNat 4727174937487, Int.ofNat 4530688712931, Int.ofNat 1843187642039, Int.negSucc 1699596857395, Int.negSucc 3299920830654, Int.negSucc 2795137709597, Int.negSucc 1834962608816,
    Int.negSucc 922519159972, Int.negSucc 373522291790, Int.negSucc 137511398558, Int.negSucc 37142691517, Int.negSucc 10655879541, Int.negSucc 1903417216, Int.negSucc 437218193, Int.negSucc 47564371
],
  [
    Int.ofNat 1375822559482004, Int.negSucc 2622671534660540, Int.ofNat 2227719092219358, Int.negSucc 1549613800909156, Int.ofNat 594821568730045, Int.ofNat 574576918650443, Int.negSucc 1812128735972520, Int.ofNat 2893892347270042,
    Int.negSucc 3561140719750197, Int.ofNat 3605484044553840, Int.negSucc 2961623903777500, Int.ofNat 1770045894615314, Int.negSucc 362651906936651, Int.negSucc 841184733147048, Int.ofNat 1495971606748805, Int.negSucc 1475985561927115,
    Int.ofNat 926239545466432, Int.negSucc 183649977131369, Int.negSucc 393146389012809, Int.ofNat 596520501497145, Int.negSucc 442995500539050, Int.ofNat 123098848984134, Int.ofNat 141362658580959, Int.negSucc 223834935805817,
    Int.ofNat 141285436986818, Int.negSucc 3387267063793, Int.negSucc 84223611182710, Int.ofNat 81355923889798, Int.negSucc 24658427278382, Int.negSucc 28663729914627, Int.ofNat 41440909883190, Int.negSucc 19517464263391,
    Int.negSucc 6853160152803, Int.ofNat 18491134498243, Int.negSucc 10013092326061, Int.negSucc 1593108773558, Int.ofNat 7047238436078, Int.negSucc 4491065865994, Int.negSucc 1003688749526, Int.ofNat 1926303958990,
    Int.negSucc 774630033517, Int.negSucc 1211492658, Int.negSucc 1330695992044, Int.ofNat 2505745203402, Int.negSucc 749745213744, Int.negSucc 2940602078226, Int.ofNat 5736568400052, Int.negSucc 1435923626400,
    Int.negSucc 3220540638368, Int.ofNat 4942291908020, Int.negSucc 2732291933913, Int.negSucc 3300394057814, Int.ofNat 3364923154646, Int.ofNat 1263827846955, Int.negSucc 671683773511, Int.negSucc 1743720474827,
    Int.ofNat 2379634949899, Int.ofNat 3772131602176, Int.negSucc 6294184655525, Int.negSucc 3848189628408, Int.ofNat 7903700983837, Int.ofNat 3593566701255, Int.negSucc 4691528546717, Int.negSucc 3259287221098,
    Int.ofNat 928073205680, Int.ofNat 4623281628572, Int.ofNat 4703735358615, Int.ofNat 466593273470, Int.negSucc 2580392669884, Int.negSucc 3196321622787, Int.negSucc 2636879287291, Int.negSucc 1508414343848,
    Int.negSucc 699576994393, Int.negSucc 281303652493, Int.negSucc 84322170532, Int.negSucc 26028858714, Int.negSucc 5072617008, Int.negSucc 1245120339, Int.negSucc 146127650, Int.negSucc 28987235
]
]

private def c2_HH_4_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 1147035164382479, Int.negSucc 2339309547840801, Int.ofNat 2466173196255428, Int.negSucc 2641010862183195, Int.ofNat 2808969059856846, Int.negSucc 2889569487300893, Int.ofNat 2794806056075758, Int.negSucc 2446235785799429,
    Int.ofNat 1816677562751413, Int.negSucc 952962658184250, Int.negSucc 3017870167731, Int.ofNat 849237233467877, Int.negSucc 1374905342890210, Int.ofNat 1454581808628722, Int.negSucc 1100229996008460, Int.ofNat 482005963353394,
    Int.ofNat 146263733105514, Int.negSucc 547362703859654, Int.ofNat 612669374628893, Int.negSucc 396219209602623, Int.ofNat 70100359233619, Int.ofNat 177959074568975, Int.negSucc 249028502422534, Int.ofNat 159834295251265,
    Int.negSucc 15291416975969, Int.negSucc 83866280878784, Int.ofNat 91886718460666, Int.negSucc 36990259678138, Int.negSucc 21452321957669, Int.ofNat 42591032575904, Int.negSucc 22714207065563, Int.negSucc 7538790837811,
    Int.ofNat 22599569003048, Int.negSucc 13966458451023, Int.negSucc 4387569825910, Int.ofNat 15398192619224, Int.negSucc 11798065600194, Int.ofNat 421632252325, Int.ofNat 9145450126011, Int.negSucc 10165632589374,
    Int.ofNat 3700795137384, Int.ofNat 2155715291734, Int.negSucc 6005179264654, Int.ofNat 4601072368635, Int.ofNat 191456974777, Int.negSucc 1658531367249, Int.ofNat 2956239842298, Int.negSucc 174139954839,
    Int.negSucc 2904472522131, Int.ofNat 1160806301651, Int.ofNat 2444355725234, Int.negSucc 4762188721416, Int.ofNat 870757311136, Int.ofNat 6002963746846, Int.negSucc 5567327352668, Int.negSucc 619731310114,
    Int.ofNat 8174182379849, Int.negSucc 4268822304823, Int.negSucc 6537944281129, Int.ofNat 3915314460584, Int.ofNat 4496892258620, Int.ofNat 892115590283, Int.negSucc 2846786275205, Int.negSucc 4012900408006,
    Int.ofNat 2338472923644, Int.ofNat 6141722384812, Int.ofNat 3004739253515, Int.negSucc 650088358659, Int.negSucc 2909094126540, Int.negSucc 3330257518719, Int.negSucc 2230728389934, Int.negSucc 1208342561927,
    Int.negSucc 533932846234, Int.negSucc 179156429004, Int.negSucc 59588478675, Int.negSucc 12734481264, Int.negSucc 3339395342, Int.negSucc 424261648, Int.negSucc 89561232, Int.negSucc 5243958
],
  [
    Int.negSucc 848096689938091, Int.ofNat 1668090789047406, Int.negSucc 1576659985136603, Int.ofNat 1413420229837860, Int.negSucc 1161183355622802, Int.ofNat 812654210544215, Int.negSucc 369942398068804, Int.negSucc 134601423422681,
    Int.ofNat 641512065673314, Int.negSucc 1060409327146163, Int.ofNat 1296502058059196, Int.negSucc 1277813474913318, Int.ofNat 994222891956433, Int.negSucc 516242501174531, Int.negSucc 15875646307331, Int.ofNat 435480046699163,
    Int.negSucc 619693105271633, Int.ofNat 537995093319672, Int.negSucc 272163060845561, Int.negSucc 32186373403913, Int.ofNat 232533740719609, Int.negSucc 263689537031861, Int.ofNat 155457577940777, Int.negSucc 2538472528650,
    Int.negSucc 100093341206953, Int.ofNat 111587894669685, Int.negSucc 54509266619983, Int.negSucc 13774806756674, Int.ofNat 46621996747526, Int.negSucc 36114540400423, Int.ofNat 5076107551165, Int.ofNat 16223786738830,
    Int.negSucc 14530450147989, Int.ofNat 777045762465, Int.ofNat 11223538067499, Int.negSucc 8392851765828, Int.negSucc 1798172865187, Int.ofNat 9352300173579, Int.negSucc 8900634346658, Int.negSucc 559482611279,
    Int.ofNat 6610134830783, Int.negSucc 6155309054690, Int.ofNat 534242469432, Int.ofNat 5949131929899, Int.negSucc 4387658210238, Int.negSucc 1528846181302, Int.ofNat 6775355958185, Int.negSucc 4631740569328,
    Int.negSucc 2597042961532, Int.ofNat 8023766412706, Int.negSucc 6106277495450, Int.negSucc 4017183807306, Int.ofNat 8799400801930, Int.negSucc 2169846994518, Int.negSucc 3369530220295, Int.ofNat 4467985449956,
    Int.ofNat 232136781821, Int.negSucc 2036450826680, Int.negSucc 2680192190842, Int.ofNat 145190692298, Int.ofNat 6899536226792, Int.ofNat 856050786329, Int.negSucc 6836962697053, Int.negSucc 1154255712771,
    Int.ofNat 4794490751362, Int.ofNat 4742906882960, Int.ofNat 2271466448348, Int.negSucc 1638588205358, Int.negSucc 3541312411316, Int.negSucc 2938210473384, Int.negSucc 1912976691862, Int.negSucc 937280319805,
    Int.negSucc 355856522951, Int.negSucc 127803552074, Int.negSucc 30128953163, Int.negSucc 8440838821, Int.negSucc 1165446804, Int.negSucc 261566574, Int.negSucc 16472168, Int.negSucc 2996942
],
  [
    Int.negSucc 205561536599416, Int.ofNat 436162343961103, Int.negSucc 509730111050239, Int.ofNat 624854183800274, Int.negSucc 769217235625759, Int.ofNat 921656382693112, Int.negSucc 1052708839928895, Int.ofNat 1125238086441176,
    Int.negSucc 1101690667879774, Int.ofNat 954791251837155, Int.negSucc 681334865399139, Int.ofNat 314126585606609, Int.ofNat 78534070375695, Int.negSucc 404593424618995, Int.ofNat 581298814432215, Int.negSucc 564786189502912,
    Int.ofNat 379065875483149, Int.negSucc 106471838421545, Int.negSucc 138781607255103, Int.ofNat 266331322488074, Int.negSucc 246077967944034, Int.ofNat 119797743902060, Int.ofNat 26561021525654, Int.negSucc 116608730311553,
    Int.ofNat 116177873558036, Int.negSucc 52830120440110, Int.negSucc 21723078004771, Int.ofNat 58978060521428, Int.negSucc 48106437158380, Int.ofNat 11792999041460, Int.ofNat 20577614169966, Int.negSucc 26104353149708,
    Int.ofNat 13106495857942, Int.ofNat 5229433331320, Int.negSucc 12772152017117, Int.ofNat 7654910266969, Int.ofNat 294930756236, Int.negSucc 5393710457938, Int.ofNat 3852568255633, Int.negSucc 550283612051,
    Int.negSucc 236481883496, Int.negSucc 988006966769, Int.ofNat 962231758821, Int.ofNat 1496132522033, Int.negSucc 3861500865469, Int.ofNat 4792565498759, Int.ofNat 905838118877, Int.negSucc 5031062507539,
    Int.ofNat 3966757830870, Int.negSucc 1272036533492, Int.negSucc 3167530538245, Int.ofNat 2843912247834, Int.ofNat 1121457815823, Int.ofNat 673088515766, Int.negSucc 2494265030952, Int.ofNat 617618508792,
    Int.ofNat 5803029903804, Int.negSucc 5725142796874, Int.negSucc 5928525968264, Int.ofNat 8445225313991, Int.ofNat 4650203489463, Int.negSucc 4994197647216, Int.negSucc 3363986591599, Int.ofNat 575381595291,
    Int.ofNat 4517095248647, Int.ofNat 5248643187481, Int.ofNat 556242718386, Int.negSucc 2830734015540, Int.negSucc 3351616585846, Int.negSucc 2748670977575, Int.negSucc 1514227728230, Int.negSucc 659597404327,
    Int.negSucc 256574470201, Int.negSucc 67193005198, Int.negSucc 20117704928, Int.negSucc 3032100063, Int.negSucc 722932261, Int.negSucc 49120283, Int.negSucc 9470338, Int.ofNat 0
],
  [
    Int.ofNat 452488100749037, Int.negSucc 900969650992589, Int.ofNat 890536449483307, Int.negSucc 864015901214874, Int.ofNat 815821666624595, Int.negSucc 731469726427539, Int.ofNat 604667628934548, Int.negSucc 427161327786551,
    Int.ofNat 207198518345486, Int.ofNat 39544149970024, Int.negSucc 276745500173039, Int.ofNat 462911834716512, Int.negSucc 553194596839513, Int.ofNat 522339129857470, Int.negSucc 374823278383512, Int.ofNat 152144975104266,
    Int.ofNat 74682789731301, Int.negSucc 234728770218855, Int.ofNat 278250706771418, Int.negSucc 209698931864980, Int.ofNat 73087940452604, Int.ofNat 56920594063132, Int.negSucc 125375093993343, Int.ofNat 112445115874548,
    Int.negSucc 45685328437248, Int.negSucc 24620581853330, Int.ofNat 59489608758104, Int.negSucc 46232029783174, Int.ofNat 8627888112198, Int.ofNat 24247908484113, Int.negSucc 30452668945013, Int.ofNat 13102975528006,
    Int.ofNat 9815449608212, Int.negSucc 20862111942753, Int.ofNat 15061365452337, Int.ofNat 501578372028, Int.negSucc 11847533472360, Int.ofNat 13156754692718, Int.negSucc 6426443581482, Int.negSucc 3460623729573,
    Int.ofNat 6894452721182, Int.negSucc 5778809926182, Int.ofNat 2080601679953, Int.ofNat 3278109051664, Int.negSucc 2390786376746, Int.ofNat 834067899789, Int.ofNat 1440813736329, Int.negSucc 2802323162359,
    Int.negSucc 1026067713114, Int.ofNat 4806662007438, Int.negSucc 4051434995660, Int.negSucc 2338207037398, Int.ofNat 8274158811494, Int.negSucc 4192403110540, Int.negSucc 3520179792397, Int.ofNat 8875489654491,
    Int.negSucc 3242443347353, Int.negSucc 7363426894100, Int.ofNat 4209688383342, Int.ofNat 4353231997906, Int.ofNat 982828701017, Int.negSucc 2209424605039, Int.negSucc 4672483613413, Int.ofNat 2066098672005,
    Int.ofNat 6798836633963, Int.ofNat 3059130671224, Int.negSucc 905780449873, Int.negSucc 3114940964093, Int.negSucc 3524896310945, Int.negSucc 2234441124348, Int.negSucc 1137658636942, Int.negSucc 481412491199,
    Int.negSucc 141237660068, Int.negSucc 45221847973, Int.negSucc 7477435602, Int.negSucc 1892779828, Int.negSucc 139238990, Int.negSucc 28411015, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 73855918032981, Int.ofNat 135733781302414, Int.negSucc 100926050792513, Int.ofNat 42559636709032, Int.ofNat 36614708718430, Int.negSucc 134140312915079, Int.ofNat 241044092342623, Int.negSucc 347013551375765,
    Int.ofNat 433445693458506, Int.negSucc 483110831557125, Int.ofNat 475680544546902, Int.negSucc 403312479685983, Int.ofNat 267281893197198, Int.negSucc 92135400406301, Int.negSucc 86200371719290, Int.ofNat 220571977657857,
    Int.negSucc 276222900270614, Int.ofNat 239999943273862, Int.negSucc 132477902836027, Int.ofNat 319329678085, Int.ofNat 103468195389808, Int.negSucc 140859540895044, Int.ofNat 109417545977017, Int.negSucc 37169069306918,
    Int.negSucc 31704067944773, Int.ofNat 63273334178893, Int.negSucc 51487954075058, Int.ofNat 14260759217351, Int.ofNat 18238090565693, Int.negSucc 27092012408361, Int.ofNat 14123326414470, Int.ofNat 7362566502719,
    Int.negSucc 16479334746870, Int.ofNat 11714634877722, Int.ofNat 2767086839370, Int.negSucc 13433008458250, Int.ofNat 11125664109428, Int.negSucc 2691909451956, Int.negSucc 7679541579991, Int.ofNat 9293391942047,
    Int.negSucc 2417107208219, Int.negSucc 3921091170801, Int.ofNat 6932472991153, Int.negSucc 1548941836822, Int.negSucc 5540698331560, Int.ofNat 7462279812663, Int.negSucc 1312003352693, Int.negSucc 6701962633330,
    Int.ofNat 8792183292985, Int.negSucc 3423656478004, Int.negSucc 7165525312482, Int.ofNat 10034373427968, Int.negSucc 395378719695, Int.negSucc 5240856350823, Int.ofNat 4406648379048, Int.ofNat 123005101170,
    Int.negSucc 1673438109916, Int.negSucc 1882889682828, Int.negSucc 1054171167486, Int.ofNat 7188305454793, Int.ofNat 1904578366692, Int.negSucc 7809107449792, Int.negSucc 1351786113627, Int.ofNat 5580805193573,
    Int.ofNat 4772693675154, Int.ofNat 2090102605309, Int.negSucc 1946183654063, Int.negSucc 3907093595847, Int.negSucc 2975303694128, Int.negSucc 1817985597446, Int.negSucc 842236625159, Int.negSucc 279674827253,
    Int.negSucc 95867666576, Int.negSucc 17491073454, Int.negSucc 4698458483, Int.negSucc 375641432, Int.negSucc 81024005, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 188726999220659, Int.ofNat 380813132212158, Int.negSucc 388893960268150, Int.ofNat 400311203039989, Int.negSucc 409534776376731, Int.ofNat 412016398212719, Int.negSucc 399302895119342, Int.ofNat 365868818179677,
    Int.negSucc 304497680941350, Int.ofNat 215475811151171, Int.negSucc 101589709351900, Int.negSucc 22488863851777, Int.ofNat 138827994736956, Int.negSucc 221913617641540, Int.ofNat 252923474930662, Int.negSucc 221446229190053,
    Int.ofNat 136514917013998, Int.negSucc 24649330229199, Int.negSucc 78050886374143, Int.ofNat 135692267485013, Int.negSucc 134562201505732, Int.ofNat 80077510833304, Int.negSucc 5928834665048, Int.negSucc 54846410315890,
    Int.ofNat 75076678072382, Int.negSucc 54291409700297, Int.ofNat 12975164826057, Int.ofNat 24398255142689, Int.negSucc 35100638976024, Int.ofNat 23980414972798, Int.negSucc 351230137432, Int.negSucc 15218979327485,
    Int.ofNat 15748708607878, Int.negSucc 6300645672540, Int.negSucc 5590394244117, Int.ofNat 8525707634091, Int.negSucc 4885865283315, Int.negSucc 474847065434, Int.ofNat 2882558397471, Int.negSucc 510609523399,
    Int.negSucc 2012243238705, Int.ofNat 714705953700, Int.ofNat 3354937212131, Int.negSucc 4792585376291, Int.ofNat 3783419223124, Int.ofNat 3103325970931, Int.negSucc 7326327369266, Int.ofNat 3738417283412,
    Int.ofNat 250683760587, Int.negSucc 4091373127738, Int.ofNat 4036885220724, Int.ofNat 604659040837, Int.ofNat 345019164578, Int.negSucc 1436835939001, Int.negSucc 1248552572794, Int.ofNat 6295532869225,
    Int.negSucc 4344239244333, Int.negSucc 7491396388347, Int.ofNat 9123226516757, Int.ofNat 5642446513898, Int.negSucc 6364113608038, Int.negSucc 3353083492700, Int.ofNat 1371300938627, Int.ofNat 4614075713508,
    Int.ofNat 5364932846833, Int.ofNat 138171457594, Int.negSucc 3470695779724, Int.negSucc 3500394720348, Int.negSucc 2673604382266, Int.negSucc 1369081221518, Int.negSucc 521224642907, Int.negSucc 191593586616,
    Int.negSucc 38829386136, Int.negSucc 11065247240, Int.negSucc 965556367, Int.negSucc 219922301, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 115233267962035, Int.negSucc 226031654324182, Int.ofNat 213124469365775, Int.negSucc 190308793033135, Int.ofNat 157035455552467, Int.negSucc 112316478440367, Int.ofNat 56347143158214, Int.ofNat 8384824867804,
    Int.negSucc 78160204223643, Int.ofNat 144021965825081, Int.negSucc 197913721231001, Int.ofNat 226248903993550, Int.negSucc 223154154474396, Int.ofNat 181259135790093, Int.negSucc 109867063513684, Int.ofNat 19305514726467,
    Int.ofNat 63723849975296, Int.negSucc 120424153828170, Int.ofNat 131538766106226, Int.negSucc 99008438190332, Int.ofNat 37104727096855, Int.ofNat 27394660005029, Int.negSucc 66759390696569, Int.ofNat 70117318024152,
    Int.negSucc 38774619763374, Int.negSucc 2944250890437, Int.ofNat 34924582984986, Int.negSucc 40061040847851, Int.ofNat 21643044832809, Int.ofNat 5292158105530, Int.negSucc 24168385673422, Int.ofNat 24611176551861,
    Int.negSucc 10379598253616, Int.negSucc 6498943596470, Int.ofNat 16530735627817, Int.negSucc 14405210431295, Int.ofNat 4719357925499, Int.ofNat 3515696544286, Int.negSucc 8500905035282, Int.ofNat 6221369503887,
    Int.negSucc 1511200741681, Int.negSucc 330361223655, Int.ofNat 3249311080825, Int.negSucc 1011297766621, Int.negSucc 801714727957, Int.ofNat 323741000580, Int.negSucc 444466739867, Int.negSucc 2601780242316,
    Int.ofNat 4465860024684, Int.negSucc 1000561925347, Int.negSucc 5168890078496, Int.ofNat 8504016689356, Int.negSucc 1575393946288, Int.negSucc 6452129568686, Int.ofNat 9112712334456, Int.negSucc 1970364210805,
    Int.negSucc 8924625014634, Int.ofNat 5626556658407, Int.ofNat 5048455453980, Int.negSucc 621823744605, Int.negSucc 1995080134614, Int.negSucc 4302487981289, Int.ofNat 2290597359446, Int.ofNat 7559334684503,
    Int.ofNat 2635877187901, Int.negSucc 1857838899300, Int.negSucc 3488560487389, Int.negSucc 3579453259860, Int.negSucc 2056811491606, Int.negSucc 912849804001, Int.negSucc 360684621448, Int.negSucc 81834301064,
    Int.negSucc 24736891427, Int.negSucc 2367078136, Int.negSucc 568764572, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 55659012745155, Int.negSucc 115344426619736, Int.ofNat 123732861174454, Int.negSucc 139054460302108, Int.ofNat 156421281092283, Int.negSucc 176776438064980, Int.ofNat 193662081003090, Int.negSucc 205984096900156,
    Int.ofNat 206326613350479, Int.negSucc 192872077644756, Int.ofNat 160606974740000, Int.negSucc 111210039900153, Int.ofNat 47716049040171, Int.ofNat 20582097331743, Int.negSucc 81086645869999, Int.ofNat 121278813507458,
    Int.negSucc 129763492875027, Int.ofNat 106034761295822, Int.negSucc 55764670829122, Int.negSucc 2336387434723, Int.ofNat 49865409677639, Int.negSucc 69988755783771, Int.ofNat 58726856845601, Int.negSucc 25798786534913,
    Int.negSucc 11576462572170, Int.ofNat 33759491941117, Int.negSucc 32949290429226, Int.ofNat 13614492645827, Int.ofNat 11289036856783, Int.negSucc 23823441686356, Int.ofNat 21317366331403, Int.negSucc 4136921799766,
    Int.negSucc 12685414830995, Int.ofNat 19086431906760, Int.negSucc 14352760070619, Int.negSucc 399973189131, Int.ofNat 9951901585510, Int.negSucc 11880082486601, Int.ofNat 5884830087621, Int.ofNat 4603115152933,
    Int.negSucc 7138020185119, Int.ofNat 4388778911947, Int.ofNat 2863975549324, Int.negSucc 7971724882875, Int.ofNat 5009701971920, Int.ofNat 3575237739545, Int.negSucc 9778833586012, Int.ofNat 7390925133611,
    Int.ofNat 1043749452091, Int.negSucc 10446378135798, Int.ofNat 10562866742257, Int.ofNat 2292390887808, Int.negSucc 8490396251804, Int.ofNat 5184084185591, Int.ofNat 627625188920, Int.negSucc 3353582993798,
    Int.ofNat 218921369912, Int.negSucc 785850872782, Int.ofNat 6021424184418, Int.ofNat 2401810853284, Int.negSucc 8564045632096, Int.negSucc 1131053623129, Int.ofNat 7257900698028, Int.ofNat 4580393335464,
    Int.ofNat 982097767468, Int.negSucc 2640889645143, Int.negSucc 4280590130638, Int.negSucc 2832471205618, Int.negSucc 1498839450981, Int.negSucc 638759541384, Int.negSucc 163760441357, Int.negSucc 52512326605,
    Int.negSucc 5539641657, Int.negSucc 1402952612, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r1_e0_p4 : List (List Int) := [
  [
    Int.negSucc 82439419303114, Int.ofNat 164480716209744, Int.negSucc 160881402274572, Int.ofNat 155539549237156, Int.negSucc 145252143221959, Int.ofNat 130825265379835, Int.negSucc 109002380762326, Int.ofNat 80888020096570,
    Int.negSucc 44851785523744, Int.ofNat 3938695871154, Int.ofNat 39666236148388, Int.negSucc 79982845999251, Int.ofNat 110678217349090, Int.negSucc 125572009895869, Int.ofNat 118831622056815, Int.negSucc 91654368836407,
    Int.ofNat 46254131185771, Int.ofNat 3867923662447, Int.negSucc 48904171987693, Int.ofNat 72787345410702, Int.negSucc 72282181061717, Int.ofNat 47532683449031, Int.negSucc 10822532274581, Int.negSucc 21458473770130,
    Int.ofNat 39006829744089, Int.negSucc 32861297000785, Int.ofNat 14655696462798, Int.ofNat 8887975972685, Int.negSucc 20559885606491, Int.ofNat 18350327126998, Int.negSucc 6162976431776, Int.negSucc 8671337815289,
    Int.ofNat 13084332507358, Int.negSucc 9854365572935, Int.ofNat 209374946128, Int.ofNat 6955305238469, Int.negSucc 5886664366303, Int.ofNat 1041636998016, Int.ofNat 4442266440186, Int.negSucc 4380298357401,
    Int.negSucc 1306897565523, Int.ofNat 7169192802363, Int.negSucc 6147424427327, Int.ofNat 1032574229924, Int.ofNat 7249705436116, Int.negSucc 10434236239126, Int.ofNat 2818080358750, Int.ofNat 4144055171130,
    Int.negSucc 7251338446592, Int.ofNat 5868810435631, Int.ofNat 1970596171606, Int.negSucc 3095343157143, Int.ofNat 698597317129, Int.negSucc 1719620103753, Int.ofNat 4584050232706, Int.negSucc 2069635717452,
    Int.negSucc 8086390395315, Int.ofNat 9287667698176, Int.ofNat 6784777502641, Int.negSucc 8754028189039, Int.negSucc 3458330212373, Int.ofNat 3812972803102, Int.ofNat 4900113083642, Int.ofNat 4564245971233,
    Int.negSucc 859086003199, Int.negSucc 4402080955375, Int.negSucc 3528021081799, Int.negSucc 2299067183148, Int.negSucc 1062013577664, Int.negSucc 311139490765, Int.negSucc 105872245025, Int.negSucc 12386691201,
    Int.negSucc 3303727119, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1182039057364, Int.negSucc 1496327684683, Int.negSucc 5441027468480, Int.ofNat 13903246184630, Int.negSucc 28098795177725, Int.ofNat 42775049813238, Int.negSucc 61681538310208, Int.ofNat 78213509770346,
    Int.negSucc 95227695571510, Int.ofNat 104711809738727, Int.negSucc 108927957577920, Int.ofNat 100173310877039, Int.negSucc 82006180419274, Int.ofNat 50873359021536, Int.negSucc 14057928566663, Int.negSucc 24785476856018,
    Int.ofNat 56138356296571, Int.negSucc 72390218744631, Int.ofNat 70411959252354, Int.negSucc 47951743890490, Int.ofNat 16103573075884, Int.ofNat 19111879106243, Int.negSucc 40437688429414, Int.ofNat 45571325436891,
    Int.negSucc 30588945926745, Int.ofNat 5885648691692, Int.ofNat 17064827987801, Int.negSucc 29222094163829, Int.ofNat 24531951514900, Int.negSucc 10124787018025, Int.negSucc 6725354460170, Int.ofNat 16728746119625,
    Int.negSucc 15597448867173, Int.ofNat 8051127922337, Int.ofNat 1089982490468, Int.negSucc 6675615933934, Int.ofNat 5570303575674, Int.negSucc 3491358840940, Int.ofNat 1246186571552, Int.ofNat 322528645741,
    Int.ofNat 2025254664788, Int.ofNat 311724534557, Int.negSucc 1389849102884, Int.ofNat 1762939822242, Int.negSucc 3768896983202, Int.ofNat 1224332883895, Int.negSucc 94549415925, Int.ofNat 483103987544,
    Int.ofNat 2798402624331, Int.negSucc 5277028841562, Int.ofNat 5150300535086, Int.ofNat 1860890890786, Int.negSucc 8223047905696, Int.ofNat 8031963200579, Int.ofNat 199240427083, Int.negSucc 11079505219786,
    Int.ofNat 7448954185347, Int.ofNat 7216610457058, Int.negSucc 4331210148658, Int.negSucc 2611521127552, Int.negSucc 1955377246866, Int.ofNat 3056551472352, Int.ofNat 7811859543285, Int.ofNat 1570281131550,
    Int.negSucc 3531177760123, Int.negSucc 3880578274252, Int.negSucc 3276705177602, Int.negSucc 1652696565522, Int.negSucc 561093779987, Int.negSucc 202715734825, Int.negSucc 26483405937, Int.negSucc 7433386018,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 45127136053424, Int.negSucc 90820446273104, Int.ofNat 91497154071568, Int.negSucc 92703847744025, Int.ofNat 93142563996986, Int.negSucc 92340348549547, Int.ofNat 89150077677712, Int.negSucc 82152571500815,
    Int.ofNat 71141666890379, Int.negSucc 54284106665868, Int.ofNat 33613492538309, Int.negSucc 8028756720469, Int.negSucc 17054756848319, Int.ofNat 41290275254970, Int.negSucc 56836634317491, Int.ofNat 63528019416909,
    Int.negSucc 55733352782595, Int.ofNat 37316145004033, Int.negSucc 10224678778244, Int.negSucc 16923793464832, Int.ofNat 36343088593896, Int.negSucc 42384798049502, Int.ofNat 32019072157161, Int.negSucc 11108261060651,
    Int.negSucc 12930708963294, Int.ofNat 29626273503621, Int.negSucc 31490567912313, Int.ofNat 20694901885060, Int.negSucc 137038523856, Int.negSucc 16605024739133, Int.ofNat 24391361475437, Int.negSucc 20020380983872,
    Int.ofNat 5630339068697, Int.ofNat 6279392404266, Int.negSucc 14633646907891, Int.ofNat 12183910789317, Int.negSucc 3590037864584, Int.negSucc 2666630516263, Int.ofNat 8070177812288, Int.negSucc 3990372593980,
    Int.negSucc 1528500261121, Int.ofNat 4754299354952, Int.negSucc 5248215393317, Int.negSucc 924802153426, Int.ofNat 7533218926594, Int.negSucc 8360054941498, Int.ofNat 2410432085228, Int.ofNat 6503118581093,
    Int.negSucc 11972181264458, Int.ofNat 8165675470576, Int.ofNat 6679172569254, Int.negSucc 12352584561600, Int.ofNat 5286323455406, Int.ofNat 3108101705738, Int.negSucc 7221646677995, Int.ofNat 2996406659668,
    Int.ofNat 2079011412414, Int.ofNat 2346269832905, Int.ofNat 1733117932607, Int.negSucc 7753544013363, Int.negSucc 362140278384, Int.ofNat 9317134806665, Int.ofNat 3906739345236, Int.negSucc 1381172618630,
    Int.negSucc 3584644140016, Int.negSucc 4302160320586, Int.negSucc 2396430200958, Int.negSucc 959781821048, Int.negSucc 368507679429, Int.negSucc 54181354867, Int.negSucc 15993042645, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24113621770287, Int.ofNat 47542324900600, Int.negSucc 44385927646725, Int.ofNat 39660236730411, Int.negSucc 32338455416123, Int.ofNat 23063703459813, Int.negSucc 11400177528067, Int.negSucc 2141814334879,
    Int.ofNat 16696585540783, Int.negSucc 31720330671760, Int.ofNat 44495314483651, Int.negSucc 54680038352227, Int.ofNat 58107432091827, Int.negSucc 55836745524493, Int.ofNat 44270206206646, Int.negSucc 27641467153012,
    Int.ofNat 5577881209546, Int.ofNat 14723847251273, Int.negSucc 30287903461415, Int.ofNat 36075368689141, Int.negSucc 29776657808128, Int.ofNat 15664553773575, Int.ofNat 4965301556593, Int.negSucc 19478129843482,
    Int.ofNat 27838886693273, Int.negSucc 21588893730719, Int.ofNat 7978562438821, Int.ofNat 8464368126135, Int.negSucc 20690309967057, Int.ofNat 19942985840279, Int.negSucc 12620505972752, Int.negSucc 2262301204048,
    Int.ofNat 11944303517476, Int.negSucc 13392984774141, Int.ofNat 8150720229080, Int.ofNat 3235681122141, Int.negSucc 8333898446032, Int.ofNat 7507065553303, Int.negSucc 389266199132, Int.negSucc 8042360030135,
    Int.ofNat 9889802026755, Int.negSucc 3114195437358, Int.negSucc 5915954888975, Int.ofNat 12353355020168, Int.negSucc 10358530237533, Int.negSucc 2221368798064, Int.ofNat 11106397740367, Int.negSucc 10616746697969,
    Int.ofNat 4891437954708, Int.ofNat 7284435048474, Int.negSucc 9352789256381, Int.ofNat 1771134862110, Int.ofNat 1393040057376, Int.ofNat 29416334104, Int.ofNat 607227781041, Int.negSucc 6008931716383,
    Int.ofNat 7332140104801, Int.ofNat 7332191998093, Int.negSucc 10796683256675, Int.negSucc 3566367752844, Int.ofNat 7929300850777, Int.ofNat 5125542978815, Int.ofNat 1998758914094, Int.negSucc 2407722749902,
    Int.negSucc 5128464475715, Int.negSucc 3215412593538, Int.negSucc 1555637540818, Int.negSucc 635610987663, Int.negSucc 106137870889, Int.negSucc 32926852505, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 20017565305862, Int.ofNat 39443378155915, Int.negSucc 42511657083793, Int.ofNat 44208337657017, Int.negSucc 48987706845560, Int.ofNat 51776188890675, Int.negSucc 56331616104558, Int.ofNat 57803597532510,
    Int.negSucc 58928520293719, Int.ofNat 55739643558501, Int.negSucc 49822072353128, Int.ofNat 39368592884758, Int.negSucc 25011152943757, Int.ofNat 8697142235678, Int.ofNat 9754915103290, Int.negSucc 24050350902366,
    Int.ofNat 36087088737515, Int.negSucc 37408627227818, Int.ofNat 33738339618344, Int.negSucc 19101370949780, Int.ofNat 3473195065181, Int.ofNat 13825288936392, Int.negSucc 23975321900756, Int.ofNat 25250163260827,
    Int.negSucc 18514702388293, Int.ofNat 4002935186920, Int.ofNat 7871934691829, Int.negSucc 16895743249074, Int.ofNat 15882817926345, Int.negSucc 8743482294965, Int.negSucc 116723334387, Int.ofNat 7526130927731,
    Int.negSucc 7311791025787, Int.ofNat 3321064627722, Int.ofNat 1643294146816, Int.negSucc 4270448377468, Int.ofNat 972552391501, Int.ofNat 4464509365847, Int.negSucc 6174969668827, Int.ofNat 5740928382139,
    Int.ofNat 2256654868281, Int.negSucc 8691923315295, Int.ofNat 8073639599783, Int.negSucc 5425575025563, Int.negSucc 3378361443228, Int.ofNat 8500878772449, Int.negSucc 4698099378695, Int.ofNat 2744143887384,
    Int.ofNat 503677576516, Int.negSucc 2299819094699, Int.ofNat 3670634605304, Int.negSucc 5578792561586, Int.ofNat 4276019719524, Int.ofNat 2788907886357, Int.negSucc 11723457482655, Int.ofNat 7907988804246,
    Int.ofNat 10389145822210, Int.negSucc 9419349003688, Int.negSucc 4312478062145, Int.ofNat 3455402728972, Int.ofNat 4357201413984, Int.ofNat 6057545232315, Int.negSucc 348574723453, Int.negSucc 5399925833153,
    Int.negSucc 3947817245290, Int.negSucc 2385282468298, Int.negSucc 1039144075677, Int.negSucc 199204244758, Int.negSucc 64912937797, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22619621064902, Int.negSucc 43748238604078, Int.ofNat 43779135385805, Int.negSucc 40585210452266, Int.ofNat 38723906537673, Int.negSucc 33017472858218, Int.ofNat 28419268708925, Int.negSucc 19354484890772,
    Int.ofNat 11512291163351, Int.ofNat 710958866020, Int.negSucc 10705014231350, Int.ofNat 23451340844791, Int.negSucc 31783814968812, Int.ofNat 39516298082846, Int.negSucc 40394041891086, Int.ofNat 37186994803923,
    Int.negSucc 27107281204064, Int.ofNat 12605066764180, Int.ofNat 3711312096157, Int.negSucc 19769579944606, Int.ofNat 29309171153541, Int.negSucc 32658319371325, Int.ofNat 25862836842880, Int.negSucc 13238953442864,
    Int.negSucc 2323512002587, Int.ofNat 16076626478509, Int.negSucc 21823947819117, Int.ofNat 20931347255720, Int.negSucc 11999214360727, Int.ofNat 1129385091259, Int.ofNat 6787443161494, Int.negSucc 11454425435459,
    Int.ofNat 8197974409352, Int.negSucc 4302647313329, Int.ofNat 241092682652, Int.ofNat 2967340863200, Int.ofNat 115192052388, Int.ofNat 528876486391, Int.ofNat 1186066381084, Int.negSucc 813188504891,
    Int.negSucc 3056801018914, Int.ofNat 2474288206811, Int.negSucc 3838962208837, Int.ofNat 3487346486667, Int.ofNat 1001645148345, Int.negSucc 3949474786759, Int.ofNat 7379232696810, Int.negSucc 7258684458931,
    Int.ofNat 1207528052106, Int.ofNat 10257555835956, Int.negSucc 12519735784654, Int.ofNat 2600430036487, Int.ofNat 7218468535983, Int.negSucc 11324942183798, Int.ofNat 4814634145798, Int.ofNat 8112455980636,
    Int.negSucc 4326445958589, Int.negSucc 1259032639197, Int.negSucc 2926694458878, Int.ofNat 1452848221264, Int.ofNat 9740029783411, Int.ofNat 2225261357552, Int.negSucc 4714595794614, Int.negSucc 4349248401434,
    Int.negSucc 3451535904565, Int.negSucc 1607720860253, Int.negSucc 358406258967, Int.negSucc 122613326950, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5478143211437, Int.negSucc 11428541133875, Int.ofNat 12807606037382, Int.negSucc 15133027790580, Int.ofNat 18062136638602, Int.negSucc 21865247102771, Int.ofNat 25541078529642, Int.negSucc 29748988104798,
    Int.ofNat 32536833292193, Int.negSucc 35084082321281, Int.ofNat 34493030523098, Int.negSucc 32636627102768, Int.ofNat 26294060977578, Int.negSucc 18223304556254, Int.ofNat 6228035741691, Int.ofNat 6222719361011,
    Int.negSucc 18831057405190, Int.ofNat 28763113626182, Int.negSucc 33009909561595, Int.ofNat 32187713727120, Int.negSucc 22479584006453, Int.ofNat 10164409814010, Int.ofNat 6845620387354, Int.negSucc 19248125017686,
    Int.ofNat 27078490241962, Int.negSucc 26361955551263, Int.ofNat 16636969729546, Int.negSucc 5150841466552, Int.negSucc 9492042996261, Int.ofNat 15377326789184, Int.negSucc 16482950375998, Int.ofNat 10323829940420,
    Int.ofNat 327983336730, Int.negSucc 5433925092893, Int.ofNat 9863409796962, Int.negSucc 4809541986700, Int.negSucc 1558152698659, Int.ofNat 5781345794351, Int.negSucc 7916718146375, Int.ofNat 1944523461993,
    Int.ofNat 5697615554812, Int.negSucc 10039618169575, Int.ofNat 9635180366674, Int.negSucc 1603216653281, Int.negSucc 10083385135011, Int.ofNat 14588040296706, Int.negSucc 8084753650786, Int.negSucc 1730143523275,
    Int.ofNat 14376721371468, Int.negSucc 13656460898291, Int.negSucc 1277115900840, Int.ofNat 8714269973487, Int.negSucc 6093536233943, Int.ofNat 1854070009858, Int.ofNat 1065228048414, Int.ofNat 1542602410926,
    Int.ofNat 4858921335041, Int.negSucc 8922269611371, Int.negSucc 2636470595448, Int.ofNat 11737446125568, Int.ofNat 4553583927950, Int.negSucc 2746729487000, Int.negSucc 4132685468501, Int.negSucc 4696133712454,
    Int.negSucc 2348330748709, Int.negSucc 618474394363, Int.negSucc 222029537991, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13507349980418, Int.ofNat 26761302867378, Int.negSucc 26843110808515, Int.ofNat 26402306633629, Int.negSucc 25855436893924, Int.ofNat 24766317518347, Int.negSucc 22719814633770, Int.ofNat 20224278474943,
    Int.negSucc 15667149822346, Int.ofNat 11142317834248, Int.negSucc 3609666631803, Int.negSucc 2597679060768, Int.ofNat 11949141100185, Int.negSucc 17605036156099, Int.ofNat 25242838522810, Int.negSucc 26351491992492,
    Int.ofNat 27443737870572, Int.negSucc 20831725577575, Int.ofNat 13130234743887, Int.negSucc 942579215381, Int.negSucc 10883223373481, Int.ofNat 19555651949852, Int.negSucc 25321363854848, Int.ofNat 21449481178815,
    Int.negSucc 15503309367844, Int.ofNat 2072117641520, Int.ofNat 7949609346369, Int.negSucc 15455817186225, Int.ofNat 16508786706633, Int.negSucc 9071621131157, Int.ofNat 1483551667649, Int.ofNat 8535151026669,
    Int.negSucc 10600813512619, Int.ofNat 7041248158431, Int.ofNat 434815723581, Int.negSucc 9349947242389, Int.ofNat 11680894528547, Int.negSucc 6448299850972, Int.negSucc 2281406474214, Int.ofNat 12681057131827,
    Int.negSucc 15223570755692, Int.ofNat 6880695861709, Int.ofNat 3301634100707, Int.negSucc 14166690716012, Int.ofNat 15973338276632, Int.negSucc 3202418985916, Int.negSucc 5658911230609, Int.ofNat 11126585050848,
    Int.negSucc 9218468388877, Int.negSucc 930315661339, Int.ofNat 4364054225859, Int.negSucc 1442927350509, Int.ofNat 2802232210379, Int.negSucc 6755127534368, Int.ofNat 4759265236235, Int.ofNat 11184663363419,
    Int.negSucc 12108785742556, Int.negSucc 6000484510454, Int.ofNat 10972412293686, Int.ofNat 5652401420176, Int.ofNat 592381003048, Int.negSucc 3054579124287, Int.negSucc 5974180470796, Int.negSucc 3226691472711,
    Int.negSucc 1024089512271, Int.negSucc 385630250195, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 4464584777012, Int.negSucc 6575690775746, Int.ofNat 7716924407673, Int.negSucc 4145681933538, Int.ofNat 4008560279616, Int.ofNat 780110595585, Int.negSucc 2216501262847, Int.ofNat 7950751196822,
    Int.negSucc 10368339676816, Int.ofNat 16115517062180, Int.negSucc 18506720348019, Int.ofNat 22411523356907, Int.negSucc 23022340890775, Int.ofNat 22690719157861, Int.negSucc 19791369566268, Int.ofNat 13817841322485,
    Int.negSucc 7457998704325, Int.negSucc 2338779611731, Int.ofNat 8808726580808, Int.negSucc 16687512220762, Int.ofNat 17966160611787, Int.negSucc 17882564206393, Int.ofNat 12006611102615, Int.negSucc 4313152504557,
    Int.negSucc 3004473694203, Int.ofNat 9713772870093, Int.negSucc 9917594050384, Int.ofNat 8110160884862, Int.negSucc 1753255932731, Int.negSucc 4065562664592, Int.ofNat 6063991214807, Int.negSucc 5193812968152,
    Int.negSucc 960511583860, Int.ofNat 7289935449789, Int.negSucc 8934596805841, Int.ofNat 8286184400621, Int.ofNat 985276590614, Int.negSucc 8694422778444, Int.ofNat 11951066630365, Int.negSucc 11907574080243,
    Int.ofNat 978693012271, Int.ofNat 7180756914426, Int.negSucc 10118478014442, Int.ofNat 10871314583693, Int.negSucc 1472183346175, Int.negSucc 3744362512434, Int.ofNat 4287898105573, Int.negSucc 5462385597041,
    Int.ofNat 5562097575723, Int.negSucc 3201060308872, Int.negSucc 2016654417574, Int.ofNat 8038403185110, Int.negSucc 10644903870043, Int.ofNat 3758889312910, Int.ofNat 14195917971886, Int.negSucc 11245157472700,
    Int.negSucc 6548134948490, Int.ofNat 7151084365527, Int.ofNat 4680369539778, Int.ofNat 5009600820559, Int.negSucc 1035329282414, Int.negSucc 7041551736676, Int.negSucc 4147495151653, Int.negSucc 1627821387632,
    Int.negSucc 642717083659, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10254224814749, Int.negSucc 21273210702972, Int.ofNat 21241823645219, Int.negSucc 22755479388704, Int.ofNat 23145616293404, Int.negSucc 25093815651050, Int.ofNat 25270895325620, Int.negSucc 26936048275047,
    Int.ofNat 25943135163319, Int.negSucc 26222753357951, Int.ofNat 22991721846632, Int.negSucc 20728170287483, Int.ofNat 14696164486583, Int.negSucc 9470573226789, Int.ofNat 1537007185526, Int.ofNat 5340211416339,
    Int.negSucc 12221216738794, Int.ofNat 17506792241309, Int.negSucc 19383427798900, Int.ofNat 19666509196189, Int.negSucc 14832185348319, Int.ofNat 9841156057498, Int.negSucc 1922745912114, Int.negSucc 4023248124030,
    Int.ofNat 7861493149297, Int.negSucc 9692691718366, Int.ofNat 6357649478270, Int.negSucc 4272871296389, Int.negSucc 394472336720, Int.ofNat 1734999411161, Int.negSucc 303420604774, Int.negSucc 50770309778,
    Int.ofNat 4908474412429, Int.negSucc 2882114903205, Int.ofNat 2114610025000, Int.ofNat 1384777908670, Int.negSucc 7138709579278, Int.ofNat 5839089087359, Int.negSucc 6486655409568, Int.ofNat 2387781314114,
    Int.ofNat 3550547849771, Int.negSucc 4267148186976, Int.ofNat 7615106160073, Int.negSucc 7198830323124, Int.ofNat 3212126596943, Int.ofNat 2110825117591, Int.negSucc 7725841097227, Int.ofNat 13092423002527,
    Int.negSucc 8017342306636, Int.negSucc 7193736094946, Int.ofNat 13930367923889, Int.negSucc 8867206917809, Int.ofNat 97375312885, Int.ofNat 11959693738082, Int.negSucc 7139088837126, Int.negSucc 3145615060762,
    Int.ofNat 1105597258121, Int.ofNat 1390270449424, Int.ofNat 9776414227773, Int.ofNat 1722876542913, Int.negSucc 7568081045524, Int.negSucc 4942185344201, Int.negSucc 2484811512310, Int.negSucc 1028347333855,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12446172531273, Int.ofNat 24982970747098, Int.negSucc 24110480023394, Int.ofNat 23456467498639, Int.negSucc 21518546503388, Int.ofNat 19937107604372, Int.negSucc 16493675682177, Int.ofNat 13727131523760,
    Int.negSucc 8430592754108, Int.ofNat 4441009867963, Int.ofNat 2523564618945, Int.negSucc 7141859079062, Int.ofNat 14539611788360, Int.negSucc 18265030309032, Int.ofNat 23629513158993, Int.negSucc 24330124833397,
    Int.ofNat 24762467043431, Int.negSucc 21054390277922, Int.ofNat 15272808032084, Int.negSucc 8439121151673, Int.negSucc 1048470376607, Int.ofNat 6583075755624, Int.negSucc 13805548624325, Int.ofNat 13572869559304,
    Int.negSucc 13497048767627, Int.ofNat 8167657107012, Int.negSucc 1975957632321, Int.negSucc 1783152769462, Int.ofNat 7202765656635, Int.negSucc 4227465569125, Int.ofNat 3884160483287, Int.ofNat 1616107773923,
    Int.negSucc 4971370903415, Int.ofNat 4233552210540, Int.negSucc 4200767366634, Int.negSucc 2498951062380, Int.ofNat 6605919296255, Int.negSucc 8683106671422, Int.ofNat 9044004322393, Int.negSucc 1777376062872,
    Int.negSucc 6171978849537, Int.ofNat 11936449231181, Int.negSucc 13936685802780, Int.ofNat 7444857688733, Int.ofNat 7220712918993, Int.negSucc 14274305872317, Int.ofNat 14924919512791, Int.negSucc 6631399537216,
    Int.negSucc 11552090920169, Int.ofNat 15842615266438, Int.negSucc 4221902081503, Int.negSucc 2527266626186, Int.ofNat 5672045076134, Int.negSucc 2411393138130, Int.ofNat 3509442523205, Int.negSucc 5328356282958,
    Int.negSucc 3548935393477, Int.ofNat 13832013401577, Int.ofNat 4677257220738, Int.negSucc 7185976938517, Int.negSucc 5373659717022, Int.negSucc 3643734836523, Int.negSucc 1580143464216, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4150981588697, Int.ofNat 10123285086508, Int.negSucc 9395965480251, Int.ofNat 12177320275010, Int.negSucc 12543758410413, Int.ofNat 15965308660298, Int.negSucc 17238309659425, Int.ofNat 20659308457293,
    Int.negSucc 22341041073814, Int.ofNat 24670890988913, Int.negSucc 25866567310671, Int.ofNat 25631369774204, Int.negSucc 25198494897632, Int.ofNat 21062058308951, Int.negSucc 18195852598485, Int.ofNat 10047381576086,
    Int.negSucc 5221693806289, Int.negSucc 4633113556745, Int.ofNat 9088338006708, Int.negSucc 15937948901874, Int.ofNat 16829462713382, Int.negSucc 16156711866600, Int.ofNat 12343275919240, Int.negSucc 4316441653347,
    Int.negSucc 779343411527, Int.ofNat 9263550923797, Int.negSucc 9702910317073, Int.ofNat 10235265647768, Int.negSucc 4521587571927, Int.negSucc 2898199517964, Int.ofNat 7871172290529, Int.negSucc 12419144243470,
    Int.ofNat 8897343951905, Int.negSucc 2208114191700, Int.negSucc 6113982010104, Int.ofNat 14871477438333, Int.negSucc 15196747952733, Int.ofNat 9366146572562, Int.ofNat 601830720452, Int.negSucc 14224446088367,
    Int.ofNat 18788652401597, Int.negSucc 13200890908058, Int.ofNat 4042701525288, Int.ofNat 13289230351161, Int.negSucc 18242992747692, Int.ofNat 10279927938953, Int.negSucc 1669191030385, Int.negSucc 10210297035886,
    Int.ofNat 12324685202970, Int.negSucc 1888298827732, Int.negSucc 1001259498129, Int.negSucc 808987629290, Int.negSucc 103062359792, Int.ofNat 10913929476359, Int.negSucc 9964497965880, Int.negSucc 8584649097911,
    Int.ofNat 16058742646724, Int.ofNat 6999849504556, Int.negSucc 5573393123608, Int.negSucc 5165770092175, Int.negSucc 5134518362562, Int.negSucc 2332592732891, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10285684322116, Int.negSucc 22493159762911, Int.ofNat 20422766655695, Int.negSucc 22220870367346, Int.ofNat 19765261522366, Int.negSucc 21230126964356, Int.ofNat 18003357929977, Int.negSucc 18715908377479,
    Int.ofNat 14325913920972, Int.negSucc 13786268048514, Int.ofNat 8118197748726, Int.negSucc 6042024584407, Int.negSucc 324039235752, Int.ofNat 3571739490488, Int.negSucc 9017245038776, Int.ofNat 12116978081426,
    Int.negSucc 14214347705957, Int.ofNat 15236420244053, Int.negSucc 12098220051826, Int.ofNat 9872551279933, Int.negSucc 2395893300746, Int.negSucc 1725362372598, Int.ofNat 8635403877682, Int.negSucc 10688143712647,
    Int.ofNat 10806536245299, Int.negSucc 7599473827010, Int.ofNat 37380736841, Int.ofNat 6090408643182, Int.negSucc 12887593825244, Int.ofNat 14516720320029, Int.negSucc 10268267773925, Int.ofNat 3728829005863,
    Int.ofNat 8433526562708, Int.negSucc 15498133268248, Int.ofNat 18012218713522, Int.negSucc 14744723400532, Int.ofNat 892153834580, Int.ofNat 9278996591802, Int.negSucc 17908985021585, Int.ofNat 19357026824769,
    Int.negSucc 6227501776616, Int.negSucc 2719437892628, Int.ofNat 13002625550227, Int.negSucc 15673835553423, Int.ofNat 5428218351350, Int.ofNat 781474548704, Int.negSucc 3918920535655, Int.ofNat 6675004044095,
    Int.negSucc 5069065760846, Int.ofNat 4704446887733, Int.negSucc 3403783956807, Int.negSucc 1856613217646, Int.ofNat 15883235934560, Int.negSucc 11225437769578, Int.negSucc 11767610314817, Int.ofNat 15667570342746,
    Int.ofNat 7771010210322, Int.negSucc 2558970508148, Int.negSucc 4059571052017, Int.negSucc 6954569370585, Int.negSucc 3309026900147, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2626183976376, Int.ofNat 4964229392244, Int.negSucc 4667961800610, Int.ofNat 3922980118803, Int.negSucc 2907825107002, Int.ofNat 1841180405823, Int.negSucc 20705291036, Int.negSucc 1154751614259,
    Int.ofNat 3692487392534, Int.negSucc 4592867727842, Int.ofNat 7421906046254, Int.negSucc 7454066807169, Int.ofNat 9724181278957, Int.negSucc 8242656457642, Int.ofNat 8873713728705, Int.negSucc 5663384722131,
    Int.ofNat 3992252301802, Int.ofNat 31786543737, Int.negSucc 3328255458313, Int.ofNat 5841533481201, Int.negSucc 8377822306601, Int.ofNat 6817846627109, Int.negSucc 5826486189386, Int.ofNat 229395299061,
    Int.ofNat 4473314621118, Int.negSucc 9345390458721, Int.ofNat 13547471681665, Int.negSucc 11120084653681, Int.ofNat 9410860784858, Int.ofNat 370221025038, Int.negSucc 7487559039215, Int.ofNat 14006197586726,
    Int.negSucc 18143492269240, Int.ofNat 11480100268367, Int.negSucc 6231488898830, Int.negSucc 5793581341879, Int.ofNat 14123781489294, Int.negSucc 13528684913734, Int.ofNat 13415516609812, Int.negSucc 2294406498275,
    Int.negSucc 4917114539070, Int.ofNat 7455625310946, Int.negSucc 10286200347922, Int.ofNat 6713796072048, Int.negSucc 2493719696345, Int.ofNat 1345890233746, Int.ofNat 4231592025655, Int.negSucc 12112737496617,
    Int.ofNat 11276011141691, Int.negSucc 643028331975, Int.negSucc 6817710310975, Int.ofNat 16278009450831, Int.negSucc 8953379879749, Int.negSucc 11563882055923, Int.ofNat 12557833852424, Int.ofNat 6277861173850,
    Int.ofNat 1780843525306, Int.negSucc 1888567623601, Int.negSucc 9056529883134, Int.negSucc 4512309409292, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1060622679135, Int.ofNat 3158693422748, Int.negSucc 2399748308480, Int.ofNat 3597992179803, Int.negSucc 3160876898159, Int.ofNat 4303132702453, Int.negSucc 4164492053094, Int.ofNat 4909118987941,
    Int.negSucc 4979965430295, Int.ofNat 4879875408741, Int.negSucc 5031544477435, Int.ofNat 3669636576217, Int.negSucc 3820321137445, Int.ofNat 1112657576956, Int.negSucc 1365971419981, Int.negSucc 2040431642107,
    Int.ofNat 1328824387383, Int.negSucc 3884354435116, Int.ofNat 2351817505759, Int.negSucc 2174300825498, Int.ofNat 121397601883, Int.ofNat 3476614374847, Int.negSucc 4488850318798, Int.ofNat 9424694512803,
    Int.negSucc 7263927611331, Int.ofNat 9182969072366, Int.negSucc 3711885367662, Int.negSucc 186019108065, Int.ofNat 4997295793882, Int.negSucc 11672262005753, Int.ofNat 10536316733435, Int.negSucc 12567344182589,
    Int.ofNat 6006867332874, Int.negSucc 100410833654, Int.negSucc 4287707625975, Int.ofNat 11639753895658, Int.negSucc 9617120180639, Int.ofNat 9443310368063, Int.negSucc 5719194407556, Int.negSucc 1316532081091,
    Int.ofNat 4958602173453, Int.negSucc 9231624164143, Int.ofNat 13256212080496, Int.negSucc 8336666380801, Int.ofNat 148369523403, Int.ofNat 7658564855484, Int.negSucc 17769162445932, Int.ofNat 14419721837899,
    Int.ofNat 5206122130639, Int.negSucc 12065396449841, Int.ofNat 12337509925594, Int.negSucc 4608295490605, Int.negSucc 7643109334786, Int.ofNat 7488778346794, Int.ofNat 2323382633536, Int.ofNat 7067226026140,
    Int.ofNat 1345391809039, Int.negSucc 11341328311025, Int.negSucc 5916139003294, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2801858028774, Int.negSucc 8063391758970, Int.ofNat 5570589938636, Int.negSucc 8004892160414, Int.ofNat 5403917611903, Int.negSucc 7719407336875, Int.ofNat 4923869114410, Int.negSucc 6915031929869,
    Int.ofNat 3916922091289, Int.negSucc 5295655013090, Int.ofNat 2294249810522, Int.negSucc 2781400038835, Int.ofNat 314133381810, Int.ofNat 211338110481, Int.negSucc 1256648242486, Int.ofNat 2618765012232,
    Int.negSucc 1305722014863, Int.ofNat 3033639759297, Int.ofNat 888450589681, Int.ofNat 677297333639, Int.ofNat 4532426432581, Int.negSucc 3356647411507, Int.ofNat 6828127463903, Int.negSucc 5850286277990,
    Int.ofNat 4516625600959, Int.negSucc 3479477513439, Int.negSucc 2642838716083, Int.ofNat 3575625880275, Int.negSucc 9698313345971, Int.ofNat 9897255485297, Int.negSucc 9695006666477, Int.ofNat 8310590647841,
    Int.negSucc 879408495902, Int.negSucc 2696921401617, Int.ofNat 9943312482632, Int.negSucc 13745215580690, Int.ofNat 12311460977886, Int.negSucc 9583840402491, Int.ofNat 925611658150, Int.ofNat 10564297760320,
    Int.negSucc 14678416696583, Int.ofNat 17717760120060, Int.negSucc 10315440942346, Int.negSucc 6976848717178, Int.ofNat 14504038477514, Int.negSucc 17669206446162, Int.ofNat 12116502588923, Int.ofNat 9712604628822,
    Int.negSucc 14418621672284, Int.ofNat 6719702402446, Int.negSucc 658816042825, Int.negSucc 1226358595109, Int.ofNat 1948335467685, Int.negSucc 3581522196317, Int.ofNat 12637650960354, Int.ofNat 5420875615100,
    Int.negSucc 13660054518672, Int.negSucc 7459479612849, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 882638860670, Int.ofNat 2063628106743, Int.negSucc 1350087648639, Int.ofNat 1442178386090, Int.negSucc 113970854768, Int.ofNat 222718474800, Int.ofNat 1870833938661, Int.negSucc 1477709136995,
    Int.ofNat 4347366238614, Int.negSucc 3329484705804, Int.ofNat 6718460888366, Int.negSucc 4688533671986, Int.ofNat 7972008109744, Int.negSucc 4645320120426, Int.ofNat 6883496010220, Int.negSucc 2395230025981,
    Int.ofNat 2685390089905, Int.ofNat 2017026193154, Int.negSucc 3873334319942, Int.ofNat 6913195573889, Int.negSucc 9755759324874, Int.ofNat 9019322369310, Int.negSucc 10417603034956, Int.ofNat 5250873151365,
    Int.negSucc 3018856262890, Int.negSucc 4035439323034, Int.ofNat 9287674829272, Int.negSucc 12909493714801, Int.ofNat 16483516019180, Int.negSucc 12598790848923, Int.ofNat 8862477355515, Int.ofNat 203214019596,
    Int.negSucc 10236859492711, Int.ofNat 15780693679404, Int.negSucc 20521647471451, Int.ofNat 15987032786249, Int.negSucc 5001853841126, Int.negSucc 4531645158277, Int.ofNat 19479071638920, Int.negSucc 21059659798193,
    Int.ofNat 14399580569219, Int.negSucc 5278752094712, Int.negSucc 13978074085486, Int.ofNat 19341934154567, Int.negSucc 12155019681328, Int.ofNat 6209424618225, Int.ofNat 9532426899668, Int.negSucc 12507708768226,
    Int.ofNat 3078054323482, Int.ofNat 600099774655, Int.ofNat 5261787963103, Int.negSucc 2280095958636, Int.negSucc 10250200262509, Int.ofNat 17649423812144, Int.ofNat 9894403312990, Int.negSucc 15826687507758,
    Int.negSucc 9046602934732, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4671315299337, Int.ofNat 11852185649385, Int.negSucc 9359098110406, Int.ofNat 11785186923281, Int.negSucc 9298296874094, Int.ofNat 11395647689444, Int.negSucc 8831404253301, Int.ofNat 10190441857097,
    Int.negSucc 7441117665103, Int.ofNat 7529339870624, Int.negSucc 4549522607997, Int.ofNat 2880266402709, Int.ofNat 170422375876, Int.negSucc 3691687853236, Int.ofNat 6279316620763, Int.negSucc 10890742178875,
    Int.ofNat 12043011851530, Int.negSucc 15835126532118, Int.ofNat 14420299530703, Int.negSucc 14758406248292, Int.ofNat 10291521094282, Int.negSucc 5414978946600, Int.negSucc 850456162551, Int.ofNat 9463078828485,
    Int.negSucc 14143950250659, Int.ofNat 20686317479240, Int.negSucc 19884472339392, Int.ofNat 17337781425183, Int.negSucc 10255269204873, Int.negSucc 2047897990943, Int.ofNat 10455887912594, Int.negSucc 21568031738754,
    Int.ofNat 23394035487666, Int.negSucc 18763160640300, Int.ofNat 11526931269228, Int.ofNat 6747640347791, Int.negSucc 14914693169534, Int.ofNat 22656419983699, Int.negSucc 21195242858498, Int.ofNat 5520749407343,
    Int.ofNat 3438698558114, Int.negSucc 15254823983168, Int.ofNat 18596502835583, Int.negSucc 6026944156795, Int.ofNat 1004213527381, Int.ofNat 4954561159843, Int.negSucc 7741091680304, Int.ofNat 3940461357316,
    Int.negSucc 1777863944547, Int.ofNat 9155308367674, Int.negSucc 3716062016712, Int.negSucc 16106684667696, Int.ofNat 21251752224499, Int.ofNat 14159607581015, Int.negSucc 17641131855208, Int.negSucc 10554370090521,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1031332449542, Int.ofNat 838608528721, Int.negSucc 2699436187543, Int.ofNat 2031283011569, Int.negSucc 4609650749393, Int.ofNat 4433754714647, Int.negSucc 7737290922256, Int.ofNat 7975581005712,
    Int.negSucc 11805662887200, Int.ofNat 12292320565322, Int.negSucc 16070664173740, Int.ofNat 16460160668148, Int.negSucc 19098170540486, Int.ofNat 18818063040730, Int.negSucc 18809503270390, Int.ofNat 17172529384033,
    Int.negSucc 13153542236659, Int.ofNat 9744871113735, Int.negSucc 1629851311752, Int.negSucc 3067569110120, Int.ofNat 12793112236895, Int.negSucc 16932132629671, Int.ofNat 23023970387447, Int.negSucc 23842213960252,
    Int.ofNat 20837771515436, Int.negSucc 16546000039915, Int.ofNat 4048256178892, Int.ofNat 3686302319980, Int.negSucc 17055275840134, Int.ofNat 22703915685287, Int.negSucc 23765499175891, Int.ofNat 21992757273511,
    Int.negSucc 7248269134606, Int.negSucc 781559382597, Int.ofNat 15695851019199, Int.negSucc 21438706608315, Int.ofNat 17531553595255, Int.negSucc 14161743027873, Int.negSucc 1389553236373, Int.ofNat 9444426774135,
    Int.negSucc 11144434872027, Int.ofNat 13648477011009, Int.negSucc 4352726314967, Int.negSucc 71479903830, Int.negSucc 204119330653, Int.negSucc 3480015678391, Int.ofNat 9163711184340, Int.negSucc 6846078779547,
    Int.ofNat 8704158096438, Int.negSucc 1718657671105, Int.negSucc 19650343087675, Int.ofNat 22783117671926, Int.ofNat 17561806858797, Int.negSucc 18919023624376, Int.negSucc 11846741938340, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10313013532206, Int.negSucc 20188571047055, Int.ofNat 20795480314626, Int.negSucc 20304745472677, Int.ofNat 21154426428733, Int.negSucc 20235149153991, Int.ofNat 21240597422895, Int.negSucc 19370450282560,
    Int.ofNat 20264514234394, Int.negSucc 16838965719668, Int.ofNat 17180034332530, Int.negSucc 11708924799068, Int.ofNat 10973869085793, Int.negSucc 3466689896739, Int.ofNat 1295399892642, Int.ofNat 7215590664250,
    Int.negSucc 10626869618205, Int.ofNat 17720443004390, Int.negSucc 21253843354878, Int.ofNat 23506030858498, Int.negSucc 25187761918278, Int.ofNat 19915469259529, Int.negSucc 17849637523842, Int.ofNat 5965563387853,
    Int.negSucc 49646146759, Int.negSucc 12075535500795, Int.ofNat 18859472840216, Int.negSucc 22001658406391, Int.ofNat 24690153713603, Int.negSucc 14870806197056, Int.ofNat 10642681147488, Int.ofNat 3849193256008,
    Int.negSucc 11683815393434, Int.ofNat 15996944705309, Int.negSucc 19661039606221, Int.ofNat 10585461408592, Int.negSucc 5927362685746, Int.negSucc 1941666835443, Int.ofNat 9710289180936, Int.negSucc 7421023714239,
    Int.ofNat 9412189982762, Int.negSucc 7988108168681, Int.ofNat 2857355755756, Int.negSucc 1330993600574, Int.negSucc 2917665671109, Int.ofNat 15932550485254, Int.negSucc 12162506588460, Int.ofNat 3870272301263,
    Int.ofNat 3258764220573, Int.negSucc 19936404959090, Int.ofNat 21936366570002, Int.ofNat 19541370934061, Int.negSucc 19522316015525, Int.negSucc 12794481293407, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3639597775854, Int.ofNat 10489141101851, Int.negSucc 6654024848972, Int.ofNat 9142776875147, Int.negSucc 4727343546594, Int.ofNat 6309856203308, Int.negSucc 1390321002346, Int.ofNat 1806965704755,
    Int.ofNat 3383384674710, Int.negSucc 4381375837428, Int.ofNat 9298408176699, Int.negSucc 11775048566519, Int.ofNat 15442835347725, Int.negSucc 19032758131849, Int.ofNat 20092087742970, Int.negSucc 23788198386510,
    Int.ofNat 20909905885745, Int.negSucc 23101391304338, Int.ofNat 15879902542973, Int.negSucc 14902456291282, Int.ofNat 4968754469241, Int.negSucc 219984745909, Int.negSucc 8339988729701, Int.ofNat 15241206127325,
    Int.negSucc 17449143426514, Int.ofNat 22639370373405, Int.negSucc 16417826518260, Int.ofNat 15956199058363, Int.negSucc 5476864123416, Int.negSucc 999711173776, Int.ofNat 7334147901963, Int.negSucc 14767485402056,
    Int.ofNat 12696505471940, Int.negSucc 14043294168463, Int.ofNat 8836841144958, Int.negSucc 2302224066503, Int.ofNat 354238299017, Int.ofNat 7355902232288, Int.negSucc 9353617838939, Int.ofNat 9732600961049,
    Int.negSucc 12705174547278, Int.ofNat 6185232891441, Int.ofNat 3621946210440, Int.negSucc 7023694924369, Int.ofNat 20324260765783, Int.negSucc 14940405725302, Int.negSucc 3636081679768, Int.ofNat 9806833271454,
    Int.negSucc 16888794719197, Int.ofNat 18839683495428, Int.ofNat 19765855090658, Int.negSucc 19383685911600, Int.negSucc 13296225657854, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6641902834268, Int.ofNat 11767606135546, Int.negSucc 13832943672128, Int.ofNat 12604232240874, Int.negSucc 15394125692358, Int.ofNat 14122898267987, Int.negSucc 17676081305634, Int.ofNat 15969913798250,
    Int.negSucc 20100517526415, Int.ofNat 17531647406665, Int.negSucc 21725298879086, Int.ofNat 17921409683554, Int.negSucc 21279375289598, Int.ofNat 16113894144337, Int.negSucc 17457927224109, Int.ofNat 11325044169773,
    Int.negSucc 9587605717976, Int.ofNat 3629125187134, Int.ofNat 1448788812467, Int.negSucc 5447859648643, Int.ofNat 12568741447195, Int.negSucc 12913686711002, Int.ofNat 19057404443196, Int.negSucc 15412884094375,
    Int.ofNat 16989258820600, Int.negSucc 11256276094665, Int.ofNat 6613469961328, Int.negSucc 1997294011587, Int.negSucc 6249709140138, Int.ofNat 8026269249569, Int.negSucc 13580034645218, Int.ofNat 13766859291663,
    Int.negSucc 11448286629810, Int.ofNat 10973121310285, Int.negSucc 2457837068216, Int.negSucc 1776566984965, Int.ofNat 8070071544775, Int.negSucc 16233198095000, Int.ofNat 13779542959410, Int.negSucc 12646055989632,
    Int.ofNat 5563811397731, Int.ofNat 12587225921833, Int.negSucc 13860589289474, Int.ofNat 19492653980194, Int.negSucc 13364420043866, Int.negSucc 11099063811874, Int.ofNat 16039237528444, Int.negSucc 11321581252676,
    Int.ofNat 14026867012312, Int.ofNat 18210897902819, Int.negSucc 18518827286630, Int.negSucc 13296225657854, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8105866769191, Int.negSucc 19236782435110, Int.ofNat 16231016200713, Int.negSucc 19113895062102, Int.ofNat 16203461374569, Int.negSucc 18655681890727, Int.ofNat 15874928260851, Int.negSucc 17456336432097,
    Int.ofNat 14839440960901, Int.negSucc 14982210568509, Int.ofNat 12600726765153, Int.negSucc 10728504907812, Int.ofNat 8716994143983, Int.negSucc 4500260042624, Int.ofNat 3050746887285, Int.ofNat 3216087215479,
    Int.negSucc 3913887006467, Int.ofNat 10956699110716, Int.negSucc 10823368261380, Int.ofNat 16367691611384, Int.negSucc 15505179523899, Int.ofNat 16973071159763, Int.negSucc 15539572704339, Int.ofNat 11565446950526,
    Int.negSucc 9414581371607, Int.ofNat 1512293524083, Int.ofNat 1949072338285, Int.negSucc 9108261238001, Int.ofNat 13910177096872, Int.negSucc 15016647447299, Int.ofNat 18484709582363, Int.negSucc 12149840828004,
    Int.ofNat 8900723643279, Int.negSucc 272761814347, Int.negSucc 11004261179624, Int.ofNat 13942499183013, Int.negSucc 21645797006599, Int.ofNat 16599076555478, Int.negSucc 5135574015922, Int.negSucc 800800006019,
    Int.ofNat 20685240329482, Int.negSucc 19664112868962, Int.ofNat 13178886411508, Int.negSucc 7414524328733, Int.negSucc 15949553307352, Int.ofNat 20220542886973, Int.negSucc 4661885643818, Int.ofNat 8305998040670,
    Int.ofNat 15164544901969, Int.negSucc 17023544914242, Int.negSucc 12794481293407, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2764029721903, Int.ofNat 6666518345600, Int.negSucc 4339162978703, Int.ofNat 4555251214712, Int.negSucc 747935097706, Int.ofNat 272279296902, Int.ofNat 5254935682978, Int.negSucc 6194543044023,
    Int.ofNat 13470710023514, Int.negSucc 14589241591201, Int.ofNat 23186506266364, Int.negSucc 24075625811034, Int.ofNat 32828918136238, Int.negSucc 32917372626799, Int.ofNat 39763409792509, Int.negSucc 38349734878738,
    Int.ofNat 40561421948309, Int.negSucc 36966939515161, Int.ofNat 32096750295120, Int.negSucc 25965534142298, Int.ofNat 13567119023411, Int.negSucc 5296007437214, Int.negSucc 11209277833247, Int.ofNat 19991361970651,
    Int.negSucc 32932570831220, Int.ofNat 39066989718892, Int.negSucc 39634967926946, Int.ofNat 38943918121633, Int.negSucc 24022068799735, Int.ofNat 13752878059226, Int.ofNat 7858825846939, Int.negSucc 24298545840259,
    Int.ofNat 34658725034902, Int.negSucc 44574125431744, Int.ofNat 32529755816096, Int.negSucc 21714219559106, Int.negSucc 511952349609, Int.ofNat 26830644384163, Int.negSucc 32109790311645, Int.ofNat 41539369109395,
    Int.negSucc 23840355944071, Int.negSucc 2153054194767, Int.ofNat 14716145374953, Int.negSucc 34426506597852, Int.ofNat 27003071659048, Int.negSucc 12106349569, Int.negSucc 1865302759784, Int.ofNat 20200546554955,
    Int.negSucc 15056388159570, Int.negSucc 11846741938340, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r1_e0_M : List (List Int) := c2_HH_4_r1_e0_p0 ++ c2_HH_4_r1_e0_p1 ++ c2_HH_4_r1_e0_p2 ++ c2_HH_4_r1_e0_p3 ++ c2_HH_4_r1_e0_p4 ++ c2_HH_4_r1_e0_p5 ++ c2_HH_4_r1_e0_p6
private def c2_HH_4_r1_e0 : List (List Int) × Nat := (c2_HH_4_r1_e0_M, 96376779041594158)
private def c2_HH_4_r1 : List (List (List Int) × Nat) := [c2_HH_4_r1_e0]

private def c2_HH_4_r2_e0_p0 : List (List Int) := [
  [
    Int.negSucc 2732972661178538203, Int.ofNat 5177277302117185145, Int.negSucc 4381805754541241393, Int.ofNat 3267269660914466704, Int.negSucc 2076813409346606783, Int.ofNat 1033989779930757225, Int.negSucc 282978136308050526, Int.negSucc 136320772807869070,
    Int.ofNat 274827575943701296, Int.negSucc 234556082919187106, Int.ofNat 122721848596244676, Int.negSucc 17877486962401701, Int.negSucc 42968925288239146, Int.ofNat 58114558699286679, Int.negSucc 44835956157138460, Int.ofNat 23137707711492060,
    Int.negSucc 6055830052211533, Int.negSucc 2342745924147357, Int.ofNat 3977713188748993, Int.negSucc 2584146304157973, Int.ofNat 929862963243325, Int.negSucc 66766563725173, Int.negSucc 110611883099718, Int.ofNat 33389786984316,
    Int.ofNat 26150099276594, Int.negSucc 19548688840177, Int.negSucc 3990707921273, Int.ofNat 10660578359403, Int.negSucc 2788333754683, Int.negSucc 3592191469328, Int.ofNat 3387805508962, Int.negSucc 334249485818,
    Int.negSucc 923507488855, Int.ofNat 52458926511, Int.ofNat 306861380310, Int.ofNat 50350524238, Int.negSucc 1028474476497, Int.ofNat 820951530908, Int.ofNat 27630690359, Int.negSucc 802161059107,
    Int.ofNat 1054233868488, Int.negSucc 148250927589, Int.negSucc 393512573808, Int.ofNat 951779745982, Int.negSucc 459765364477, Int.negSucc 382645325080, Int.ofNat 677191789571, Int.negSucc 732369823228,
    Int.negSucc 396579603976, Int.ofNat 850318818582, Int.negSucc 352084210469, Int.negSucc 230038587769, Int.ofNat 1049606158999, Int.ofNat 5450375490, Int.negSucc 836371509434, Int.ofNat 226749390182,
    Int.ofNat 335412229511, Int.negSucc 809308953031, Int.negSucc 354147835865, Int.ofNat 1237191422729, Int.ofNat 804875754971, Int.negSucc 863150212758, Int.negSucc 796006321852, Int.ofNat 359690210088,
    Int.ofNat 575741631926, Int.negSucc 40332420273, Int.negSucc 443569193419, Int.negSucc 91864837752, Int.ofNat 588904693795, Int.ofNat 737415920127, Int.ofNat 325824540054, Int.negSucc 161973212341,
    Int.negSucc 465350746945, Int.negSucc 489885637060, Int.negSucc 361300148939, Int.negSucc 218260612498, Int.negSucc 106934515607, Int.negSucc 46951333247, Int.negSucc 17289105508, Int.negSucc 5903876890
],
  [
    Int.ofNat 4599241924146515908, Int.negSucc 8691680320956979325, Int.ofNat 7298025481575669540, Int.negSucc 5354258937667858972, Int.ofNat 3294530272392107240, Int.negSucc 1514381028156870343, Int.ofNat 263378665900883302, Int.ofNat 397888374200531344,
    Int.negSucc 570814313567343981, Int.ofNat 444708978952849597, Int.negSucc 213006760818487957, Int.ofNat 12925030610175940, Int.ofNat 95673327335223023, Int.negSucc 116582641616735734, Int.ofNat 85968913813681836, Int.negSucc 42391093717559511,
    Int.ofNat 9701869912914444, Int.ofNat 5585823365169765, Int.negSucc 7980985238566486, Int.ofNat 4926048243999191, Int.negSucc 1667154294751793, Int.ofNat 56186666959221, Int.ofNat 229420705085651, Int.negSucc 56950566232127,
    Int.negSucc 57483006751856, Int.ofNat 40754845717051, Int.ofNat 6841772323942, Int.negSucc 18262280997030, Int.ofNat 4020492841323, Int.ofNat 7018959390395, Int.negSucc 4031659223520, Int.negSucc 2853627448909,
    Int.ofNat 4562969011469, Int.negSucc 1557540473410, Int.negSucc 2085301120760, Int.ofNat 2299008748984, Int.negSucc 1529678762461, Int.ofNat 14782448083, Int.ofNat 592024746807, Int.negSucc 992187695521,
    Int.ofNat 1555773880222, Int.negSucc 436216498274, Int.negSucc 296754663097, Int.ofNat 1795419107159, Int.negSucc 1328768884834, Int.negSucc 365909514184, Int.ofNat 1292002738786, Int.negSucc 1692369968303,
    Int.negSucc 512657027355, Int.ofNat 1633919213013, Int.negSucc 787503852900, Int.negSucc 466841343001, Int.ofNat 2174691624490, Int.ofNat 49991881122, Int.negSucc 1851575434657, Int.ofNat 644394870224,
    Int.ofNat 623539856649, Int.negSucc 1842639923040, Int.negSucc 347572699638, Int.ofNat 2380046480933, Int.ofNat 1315485631299, Int.negSucc 1390924530669, Int.negSucc 1635526002657, Int.ofNat 496891888503,
    Int.ofNat 1376646087858, Int.negSucc 113337196326, Int.negSucc 1015412228618, Int.negSucc 52378538062, Int.ofNat 1150889260897, Int.ofNat 1433794403239, Int.ofNat 699275578605, Int.negSucc 362226775075,
    Int.negSucc 925764597919, Int.negSucc 972177953746, Int.negSucc 730587151409, Int.negSucc 427367297321, Int.negSucc 217007635385, Int.negSucc 91315446266, Int.negSucc 35124043233, Int.negSucc 11424979573
],
  [
    Int.negSucc 2352211640609403323, Int.ofNat 4385358735167975710, Int.negSucc 3516182484590643991, Int.ofNat 2328880952243468802, Int.negSucc 1117047923445864512, Int.ofNat 137984808049602374, Int.ofNat 461570379082574941, Int.negSucc 670355457535732171,
    Int.ofNat 585919130603311664, Int.negSucc 355798103594749179, Int.ofNat 115751188332597541, Int.ofNat 50494273718504744, Int.negSucc 120187803557911636, Int.ofNat 115023366221243839, Int.negSucc 74076426758995370, Int.ofNat 30935792755558211,
    Int.negSucc 2929488764626980, Int.negSucc 7946244600346651, Int.ofNat 7908940295146881, Int.negSucc 4182852485229594, Int.ofNat 1121001794739374, Int.ofNat 146185905519224, Int.negSucc 240614092008604, Int.ofNat 29939078819605,
    Int.ofNat 64853855867663, Int.negSucc 31540130778462, Int.negSucc 14844984605137, Int.ofNat 21023108300347, Int.negSucc 2752809636783, Int.negSucc 8165644409586, Int.ofNat 5900242429736, Int.ofNat 164142398221,
    Int.negSucc 1790178817512, Int.negSucc 372575419789, Int.ofNat 840702620895, Int.ofNat 208755803626, Int.negSucc 2226661581193, Int.ofNat 1699502972218, Int.ofNat 87689930531, Int.negSucc 1607545402558,
    Int.ofNat 2103570790263, Int.negSucc 316247323522, Int.negSucc 733139198480, Int.ofNat 1858640355635, Int.negSucc 957117253968, Int.negSucc 699343340402, Int.ofNat 1311916798447, Int.negSucc 1495841279331,
    Int.negSucc 720509185473, Int.ofNat 1687603260876, Int.negSucc 744984546925, Int.negSucc 398880896797, Int.ofNat 2110033251110, Int.negSucc 69864886403, Int.negSucc 1658924353148, Int.ofNat 500892654995,
    Int.ofNat 619003871521, Int.negSucc 1628496940832, Int.negSucc 633254774206, Int.ofNat 2491468768853, Int.ofNat 1554063864072, Int.negSucc 1770566968374, Int.negSucc 1570561805114, Int.ofNat 771457376898,
    Int.ofNat 1144914312150, Int.negSucc 122903224889, Int.negSucc 883729566361, Int.negSucc 149884075435, Int.ofNat 1197129745927, Int.ofNat 1469367100296, Int.ofNat 626031021656, Int.negSucc 347435576499,
    Int.negSucc 938535903722, Int.negSucc 977274648133, Int.negSucc 715216902423, Int.negSucc 429608854792, Int.negSucc 209533700377, Int.negSucc 91506869559, Int.negSucc 33582236392, Int.negSucc 11400968350
],
  [
    Int.negSucc 383158890026408993, Int.ofNat 842237937993903220, Int.negSucc 1034120217302929616, Int.ofNat 1250533993062385113, Int.negSucc 1385220731000641634, Int.ofNat 1362784705172105407, Int.negSucc 1168318118590459965, Int.ofNat 848894608200841113,
    Int.negSucc 489119284555384431, Int.ofNat 174672269285653191, Int.ofNat 38573461235380031, Int.negSucc 137671214821452889, Int.ofNat 146055553442341139, Int.negSucc 104735803485810154, Int.ofNat 52354662515753367, Int.negSucc 12822083451259923,
    Int.negSucc 6770683431113804, Int.ofNat 10759240068946501, Int.negSucc 7307267137029203, Int.ofNat 2868828357690599, Int.negSucc 279074404392193, Int.negSucc 418048921260059, Int.ofNat 232959190890325, Int.ofNat 19733574292065,
    Int.negSucc 77721565266086, Int.ofNat 23633737958421, Int.ofNat 19770330211010, Int.negSucc 16620657582086, Int.negSucc 1930731393037, Int.ofNat 8895364178551, Int.negSucc 2323311954552, Int.negSucc 4430503133017,
    Int.ofNat 4455815555832, Int.negSucc 840876160742, Int.negSucc 2260987049557, Int.ofNat 1928037062228, Int.negSucc 1235737203547, Int.ofNat 144832660255, Int.ofNat 298513430567, Int.negSucc 833896652736,
    Int.ofNat 1657518182864, Int.negSucc 624035175449, Int.negSucc 195291492293, Int.ofNat 1824711867522, Int.negSucc 1465590339096, Int.negSucc 280587887115, Int.ofNat 1282524001724, Int.negSucc 1790997653549,
    Int.negSucc 386341766072, Int.ofNat 1645455097783, Int.negSucc 871876776374, Int.negSucc 360095398329, Int.ofNat 2182852384287, Int.negSucc 82579704374, Int.negSucc 1833685348076, Int.ofNat 721251626030,
    Int.ofNat 561286001517, Int.negSucc 1898669238046, Int.negSucc 209511922523, Int.ofNat 2474180149317, Int.ofNat 1158071490308, Int.negSucc 1500328102690, Int.negSucc 1533975663251, Int.ofNat 574123318318,
    Int.ofNat 1341291886351, Int.negSucc 164728529454, Int.negSucc 1020047451392, Int.ofNat 6948666896, Int.ofNat 1203006454432, Int.ofNat 1414428763881, Int.ofNat 647030665196, Int.negSucc 404846084893,
    Int.negSucc 944173482739, Int.negSucc 965497086527, Int.negSucc 715767879567, Int.negSucc 414052339444, Int.negSucc 207996835226, Int.negSucc 86855991359, Int.negSucc 33039021657, Int.negSucc 10681688079
],
  [
    Int.ofNat 2589580549153600529, Int.negSucc 5031528476155190694, Int.ofNat 4604316432962665496, Int.negSucc 3944334476368798146, Int.ofNat 3127229756008138048, Int.negSucc 2249935174845540150, Int.ofNat 1415950387995519589, Int.negSucc 715483964727322103,
    Int.ofNat 206432601376381027, Int.ofNat 96527832838263196, Int.negSucc 220137189632787488, Int.ofNat 218725917053527689, Int.negSucc 154214134844587249, Int.ofNat 77892513712823272, Int.negSucc 20207367841601523, Int.negSucc 9656847230281394,
    Int.ofNat 17008268124708820, Int.negSucc 12608361643175607, Int.ofNat 5690874708614790, Int.negSucc 1003272997334658, Int.negSucc 708001631872917, Int.ofNat 653112850613844, Int.negSucc 169839707108328, Int.negSucc 87495282432822,
    Int.ofNat 83180807926368, Int.negSucc 2008273362409, Int.negSucc 31944863380020, Int.ofNat 16614371128075, Int.ofNat 5801105109456, Int.negSucc 9797817134968, Int.ofNat 2692772412819, Int.ofNat 2367666107951,
    Int.negSucc 1251094422154, Int.negSucc 1823673944067, Int.ofNat 1359241023672, Int.ofNat 609259924153, Int.negSucc 2677327318977, Int.ofNat 1797867734322, Int.ofNat 191149519753, Int.negSucc 1574762089730,
    Int.ofNat 2055095087327, Int.negSucc 378378614380, Int.negSucc 549605325211, Int.ofNat 1705971468695, Int.negSucc 1069822679583, Int.negSucc 489965158234, Int.ofNat 1172740383234, Int.negSucc 1582487829300,
    Int.negSucc 494131622891, Int.ofNat 1635932367888, Int.negSucc 862785346293, Int.negSucc 210059499494, Int.ofNat 2129547083355, Int.negSucc 311540631730, Int.negSucc 1606701794118, Int.ofNat 639632510518,
    Int.ofNat 456095707865, Int.negSucc 1648528158139, Int.negSucc 398705839956, Int.ofNat 2527125817242, Int.ofNat 1375476859309, Int.negSucc 1888914450179, Int.negSucc 1497276176305, Int.ofNat 919885412412,
    Int.ofNat 1120115888768, Int.negSucc 248034987600, Int.negSucc 869098465786, Int.negSucc 45434042550, Int.ofNat 1251618016564, Int.ofNat 1448225466014, Int.ofNat 548363048325, Int.negSucc 416497724669,
    Int.negSucc 960022061655, Int.negSucc 968380975432, Int.negSucc 692827460999, Int.negSucc 409100247610, Int.negSucc 196874929778, Int.negSucc 84592522930, Int.negSucc 30733884708, Int.negSucc 10250682044
],
  [
    Int.negSucc 3570554466943655706, Int.ofNat 6849296948094168555, Int.negSucc 6028338080321775841, Int.ofNat 4827871284285298304, Int.negSucc 3455373927495711553, Int.ofNat 2126186365018702140, Int.negSucc 1015285484728644338, Int.ofNat 224138648960210796,
    Int.ofNat 229319033421240037, Int.negSucc 397371829754505146, Int.ofNat 373092184486976091, Int.negSucc 256395634669664615, Int.ofNat 126890535226330369, Int.negSucc 30479408426485504, Int.negSucc 19651493876384971, Int.ofNat 32292389063767508,
    Int.negSucc 24683123134453243, Int.ofNat 12029584494581282, Int.negSucc 2742278227903060, Int.negSucc 1254856195318258, Int.ofNat 1635337756312157, Int.negSucc 748076970431442, Int.ofNat 33663184438728, Int.ofNat 165156677407999,
    Int.negSucc 77913710129592, Int.negSucc 21123902080741, Int.ofNat 37354994807871, Int.negSucc 6829412289841, Int.negSucc 13378535346204, Int.ofNat 9964542951995, Int.ofNat 2023347448746, Int.negSucc 6832771331590,
    Int.ofNat 3486185963113, Int.ofNat 598648788333, Int.negSucc 2258863811537, Int.ofNat 1009466026809, Int.negSucc 719053958904, Int.ofNat 517032370094, Int.negSucc 300225309870, Int.negSucc 558020033706,
    Int.ofNat 1866034894083, Int.negSucc 969931236128, Int.negSucc 14081448864, Int.ofNat 1857806697125, Int.negSucc 1698118609935, Int.negSucc 118653980490, Int.ofNat 1237277962846, Int.negSucc 1952693477330,
    Int.negSucc 134281693474, Int.ofNat 1639690508371, Int.negSucc 1018897183588, Int.negSucc 135757570738, Int.ofNat 2164254431402, Int.negSucc 344947729841, Int.negSucc 1768064789106, Int.ofNat 857128683400,
    Int.ofNat 426325503183, Int.negSucc 1980666153847, Int.ofNat 66697223426, Int.ofNat 2635236326724, Int.ofNat 836171531053, Int.negSucc 1705716022281, Int.negSucc 1313827386334, Int.ofNat 724703146686,
    Int.ofNat 1251757408239, Int.negSucc 265269850562, Int.negSucc 1014127656241, Int.ofNat 127120876151, Int.ofNat 1299742562277, Int.ofNat 1368494652952, Int.ofNat 539524843513, Int.negSucc 486830892298,
    Int.negSucc 976586189487, Int.negSucc 949832071424, Int.negSucc 685464170541, Int.negSucc 387956883362, Int.negSucc 190695983199, Int.negSucc 78437599644, Int.negSucc 29168683456, Int.negSucc 9317739395
],
  [
    Int.ofNat 3209104547701318195, Int.negSucc 6086496360895849289, Int.ofNat 5165048304234489793, Int.negSucc 3852830138894110211, Int.ofNat 2415655049745757218, Int.negSucc 1111998324179227300, Int.ofNat 128095643134321643, Int.ofNat 457711101519292580,
    Int.negSucc 673634151549185911, Int.ofNat 622230768919189399, Int.negSucc 433410770568899881, Int.ofNat 221137543156350904, Int.negSucc 57299354342163027, Int.negSucc 33074025470142520, Int.ofNat 59940410129979963, Int.negSucc 49340844255274067,
    Int.ofNat 26768747162185760, Int.negSucc 8132065528162211, Int.negSucc 1368079656171041, Int.ofNat 3492467707454629, Int.negSucc 2221922147918947, Int.ofNat 602399868502045, Int.ofNat 177528003338571, Int.negSucc 229022725649010,
    Int.ofNat 47488684051489, Int.ofNat 56598775304978, Int.negSucc 44082032891618, Int.negSucc 256995477354, Int.ofNat 18017736443405, Int.negSucc 8001951126350, Int.negSucc 3796801522905, Int.ofNat 4671399809147,
    Int.ofNat 718988313173, Int.negSucc 4070450175278, Int.ofNat 1644285580815, Int.ofNat 1445806790653, Int.negSucc 3177032188890, Int.ofNat 1726165386926, Int.ofNat 353882894534, Int.negSucc 1373987479877,
    Int.ofNat 1874520456395, Int.negSucc 498209365783, Int.negSucc 177970657956, Int.ofNat 1401600475616, Int.negSucc 1256534725710, Int.negSucc 111008650967, Int.ofNat 907512400498, Int.negSucc 1702280813100,
    Int.negSucc 95992434952, Int.ofNat 1510806057078, Int.negSucc 1039578220615, Int.ofNat 116110652892, Int.ofNat 2118153029485, Int.negSucc 705826605424, Int.negSucc 1485915354826, Int.ofNat 855659712415,
    Int.ofNat 164426723529, Int.negSucc 1649376405883, Int.ofNat 18574269430, Int.ofNat 2534533943963, Int.ofNat 1042479570292, Int.negSucc 2036284770115, Int.negSucc 1346312927389, Int.ofNat 1138284710435,
    Int.ofNat 1062094129637, Int.negSucc 448462181115, Int.negSucc 830137242824, Int.ofNat 136563461002, Int.ofNat 1330311632050, Int.ofNat 1397477385388, Int.ofNat 416924257956, Int.negSucc 526369558503,
    Int.negSucc 989187921948, Int.negSucc 949137553335, Int.negSucc 654900179324, Int.negSucc 375776147455, Int.negSucc 176930533433, Int.negSucc 73951344078, Int.negSucc 26428009008, Int.negSucc 8551257943
],
  [
    Int.negSucc 1932007407450015308, Int.ofNat 3583222708919943245, Int.negSucc 2814089502205253862, Int.ofNat 1751734890104986744, Int.negSucc 649028464748881794, Int.negSucc 262262900689966743, Int.ofNat 835865112741832574, Int.negSucc 1039583630169977511,
    Int.ofNat 942585255964358720, Int.negSucc 672335180154881746, Int.ofNat 361990985423037751, Int.negSucc 108991504722981003, Int.negSucc 43008918227155314, Int.ofNat 98526379594491026, Int.negSucc 89997881957602799, Int.ofNat 55154508901638014,
    Int.negSucc 21480462621115302, Int.ofNat 1130087902962188, Int.ofNat 5885230019644978, Int.negSucc 5143567084600939, Int.ofNat 2239090373702146, Int.negSucc 202628142066837, Int.negSucc 412205597267245, Int.ofNat 247702259177107,
    Int.ofNat 10037921608742, Int.negSucc 86927758702204, Int.ofNat 36383993692056, Int.ofNat 18625815972213, Int.negSucc 25132269129282, Int.ofNat 5027496440467, Int.ofNat 9230394698275, Int.negSucc 7928057196978,
    Int.ofNat 532751058683, Int.ofNat 2345330527873, Int.negSucc 1359876965285, Int.negSucc 615366124759, Int.negSucc 219549768239, Int.ofNat 1302024452088, Int.negSucc 1147202886831, Int.negSucc 263679162820,
    Int.ofNat 2158679574739, Int.negSucc 1383951781610, Int.ofNat 200227232042, Int.ofNat 1829942873495, Int.negSucc 1931727168274, Int.ofNat 99943205011, Int.ofNat 1100874138576, Int.negSucc 2099087141901,
    Int.ofNat 235519619295, Int.ofNat 1557805340403, Int.negSucc 1179397512181, Int.ofNat 221145320220, Int.ofNat 2048911534415, Int.negSucc 723449597133, Int.negSucc 1597393638068, Int.ofNat 1010737040005,
    Int.ofNat 202165341499, Int.negSucc 2022966683257, Int.ofNat 472709913543, Int.ofNat 2801476239605, Int.ofNat 346509813493, Int.negSucc 1973452967154, Int.negSucc 949570263641, Int.ofNat 936798905448,
    Int.ofNat 1074355413779, Int.negSucc 408060501127, Int.negSucc 967259448874, Int.ofNat 308983417347, Int.ofNat 1423870896467, Int.ofNat 1282509653958, Int.ofNat 372560336906, Int.negSucc 601004542849,
    Int.negSucc 1014245060865, Int.negSucc 921068613054, Int.negSucc 638782930684, Int.negSucc 350282846575, Int.negSucc 166550237985, Int.negSucc 67005702262, Int.negSucc 24060712439, Int.negSucc 7551188115
]
]

private def c2_HH_4_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 432800936082244679, Int.negSucc 686823576004142943, Int.ofNat 209014005862489507, Int.ofNat 414480264355305906, Int.negSucc 992646226197375877, Int.ofNat 1364721258903148997, Int.negSucc 1451391405560736393, Int.ofNat 1270735119558433946,
    Int.negSucc 916827131952273317, Int.ofNat 514567757160772931, Int.negSucc 172181244040860194, Int.negSucc 49852236614683639, Int.ofNat 145023868395265082, Int.negSucc 145903881759031736, Int.ofNat 99693293963449089, Int.negSucc 46717561436282641,
    Int.ofNat 9431619501732362, Int.ofNat 7369866771356778, Int.negSucc 9554841999409126, Int.ofNat 5621266511143512, Int.negSucc 1571816148033442, Int.negSucc 381768817551489, Int.ofNat 598193614098920, Int.negSucc 192970413741052,
    Int.negSucc 92501807614535, Int.ofNat 112519231604481, Int.negSucc 21566810872584, Int.negSucc 32439307291098, Int.ofNat 24503208280093, Int.ofNat 2653323688243, Int.negSucc 12346437919836, Int.ofNat 4250485676587,
    Int.ofNat 4874856088750, Int.negSucc 6135754274016, Int.ofNat 859878487757, Int.ofNat 2642525477303, Int.negSucc 3211510890774, Int.ofNat 1217750344618, Int.ofNat 463323806935, Int.negSucc 795245081484,
    Int.ofNat 1467293516243, Int.negSucc 716629657211, Int.ofNat 446058909894, Int.ofNat 907407193635, Int.negSucc 1509358962388, Int.ofNat 449972965438, Int.ofNat 488511798986, Int.negSucc 1809937368349,
    Int.ofNat 478384881638, Int.ofNat 1265400082594, Int.negSucc 1232413035670, Int.ofNat 575190676114, Int.ofNat 2009141202810, Int.negSucc 1217716875894, Int.negSucc 1255087900563, Int.ofNat 1113836487233,
    Int.negSucc 268463300100, Int.negSucc 1581898783387, Int.ofNat 638683909178, Int.ofNat 2437953788775, Int.ofNat 514582500778, Int.negSucc 2134328204021, Int.negSucc 1079040011637, Int.ofNat 1374338804125,
    Int.ofNat 947424097373, Int.negSucc 702503465375, Int.negSucc 745770911428, Int.ofNat 401436548719, Int.ofNat 1413430055431, Int.ofNat 1295383814136, Int.ofNat 231212360364, Int.negSucc 667477655582,
    Int.negSucc 1016450613568, Int.negSucc 913858056164, Int.negSucc 601134214300, Int.negSucc 331214053962, Int.negSucc 151400736918, Int.negSucc 60806243712, Int.negSucc 21245767926, Int.negSucc 6577146820
],
  [
    Int.ofNat 677313127611336502, Int.negSucc 1426188996521101245, Int.ofNat 1603348621339396741, Int.negSucc 1790434134411281392, Int.ofNat 1876318362734468026, Int.negSucc 1782851513637534727, Int.ofNat 1497052222939807265, Int.negSucc 1073836316521786797,
    Int.ofNat 610526291181399308, Int.negSucc 207089127512599468, Int.negSucc 69210330243772404, Int.ofNat 200620692322959821, Int.negSucc 213611932664108482, Int.ofNat 158286316478070331, Int.negSucc 84576075880527368, Int.ofNat 25781189140211551,
    Int.ofNat 6021685531631835, Int.negSucc 14765020729833962, Int.ofNat 11106473903588720, Int.negSucc 4642345110041181, Int.ofNat 369900158664120, Int.ofNat 954031593195026, Int.negSucc 632818115220432, Int.ofNat 51528308914142,
    Int.ofNat 180929525809514, Int.negSucc 110988558874609, Int.negSucc 11950666865966, Int.ofNat 52494520209886, Int.negSucc 23251892336555, Int.negSucc 9954358816678, Int.ofNat 15668068964222, Int.negSucc 4190827443783,
    Int.negSucc 4617986504591, Int.ofNat 2971526549256, Int.ofNat 1225716535010, Int.negSucc 2663528846395, Int.negSucc 221699753385, Int.ofNat 2553887969201, Int.negSucc 1980622234084, Int.negSucc 102138941899,
    Int.ofNat 2415554092534, Int.negSucc 1676307722213, Int.ofNat 383333368673, Int.ofNat 1617380637977, Int.negSucc 2008378069429, Int.ofNat 342882581793, Int.ofNat 790888325184, Int.negSucc 2103840573287,
    Int.ofNat 694879635044, Int.ofNat 1315727967037, Int.negSucc 1271199592714, Int.ofNat 713905344565, Int.ofNat 1738620717393, Int.negSucc 1178651646761, Int.negSucc 1246941461017, Int.ofNat 1110323452124,
    Int.negSucc 123227487998, Int.negSucc 1918732159861, Int.ofNat 975450802875, Int.ofNat 2866291762999, Int.negSucc 288928336587, Int.negSucc 2238017452503, Int.negSucc 425883271184, Int.ofNat 1182994510896,
    Int.ofNat 770888932528, Int.negSucc 576918359253, Int.negSucc 835902694851, Int.ofNat 548283326255, Int.ofNat 1544968396739, Int.ofNat 1138982607630, Int.ofNat 144460257237, Int.negSucc 735245729602,
    Int.negSucc 1044451925169, Int.negSucc 874284817425, Int.negSucc 575406860319, Int.negSucc 303098307367, Int.negSucc 137694071893, Int.negSucc 53834804262, Int.negSucc 18412325869, Int.negSucc 5647091879
],
  [
    Int.negSucc 1110343299589619694, Int.ofNat 2213696726490139934, Int.negSucc 2175086365874990856, Int.ofNat 2062674552048792425, Int.negSucc 1836114761287633627, Int.ofNat 1484534341152690738, Int.negSucc 1040537016467965427, Int.ofNat 573086462720980656,
    Int.negSucc 162980623005783132, Int.negSucc 126772184245045487, Int.ofNat 271635895818689651, Int.negSucc 288880818856122995, Int.ofNat 224318109960607284, Int.negSucc 130814238118526490, Int.ofNat 49218128520706220, Int.ofNat 932151184448817,
    Int.negSucc 19748659978950975, Int.ofNat 18438072651892836, Int.negSucc 9832388417995371, Int.ofNat 2410331037130269, Int.ofNat 994500053579437, Int.negSucc 1292576857761876, Int.ofNat 468649585864117, Int.ofNat 146795208622141,
    Int.negSucc 242007626834839, Int.ofNat 79289753794440, Int.ofNat 50618658092203, Int.negSucc 58549571552368, Int.ofNat 9092818151285, Int.ofNat 22161113069811, Int.negSucc 16490263930870, Int.negSucc 2141953645253,
    Int.ofNat 9991839285654, Int.negSucc 5842793107852, Int.negSucc 1575791356576, Int.ofNat 3462862812263, Int.negSucc 2037118065984, Int.ofNat 185741370126, Int.ofNat 226973756984, Int.ofNat 350639088143,
    Int.ofNat 830634502617, Int.negSucc 1094294435706, Int.ofNat 1317837096069, Int.ofNat 245433627129, Int.negSucc 1795140337578, Int.ofNat 1139872683673, Int.negSucc 77298124302, Int.negSucc 1827119582129,
    Int.ofNat 1179921690053, Int.ofNat 861837094761, Int.negSucc 1357604796538, Int.ofNat 1117510706092, Int.ofNat 1714125812575, Int.negSucc 1756953043393, Int.negSucc 879417401117, Int.ofNat 1344132110268,
    Int.negSucc 820940167285, Int.negSucc 1381978686191, Int.ofNat 1446101765255, Int.ofNat 2144112820408, Int.negSucc 234130450884, Int.negSucc 2075090061834, Int.negSucc 654811057465, Int.ofNat 1543269719316,
    Int.ofNat 748749569437, Int.negSucc 963188397023, Int.negSucc 589558014636, Int.ofNat 743078694795, Int.ofNat 1471224079743, Int.ofNat 1116003537848, Int.negSucc 4720612256, Int.negSucc 823697914485,
    Int.negSucc 1029508383741, Int.negSucc 856564242980, Int.negSucc 532207945259, Int.negSucc 278061763491, Int.negSucc 122553091131, Int.negSucc 46653735958, Int.negSucc 15849528828, Int.negSucc 4620262218
],
  [
    Int.ofNat 939662876559031262, Int.negSucc 1835327803734860398, Int.ofNat 1699846482088745219, Int.negSucc 1467813228230934646, Int.ofNat 1145066559407939466, Int.negSucc 759219380955263645, Int.ofNat 360563652876565055, Int.negSucc 10342963396227566,
    Int.negSucc 238878668334189494, Int.ofNat 361238451189644163, Int.negSucc 365179112307060077, Int.ofNat 287312141491526935, Int.negSucc 176234725783246881, Int.ofNat 74441831178314099, Int.negSucc 6303105892794632, Int.negSucc 24125362293783609,
    Int.ofNat 26964181086160179, Int.negSucc 17023974013536683, Int.ofNat 6088256277505743, Int.ofNat 316126323336592, Int.negSucc 1994464703844956, Int.ofNat 1207406236455654, Int.negSucc 111771066259394, Int.negSucc 345074192207702,
    Int.ofNat 245323055637537, Int.negSucc 10725177352823, Int.negSucc 92150287605329, Int.ofNat 58338338429867, Int.ofNat 6023729886233, Int.negSucc 28429534836091, Int.ofNat 12437712212504, Int.ofNat 6363376124228,
    Int.negSucc 9216544768504, Int.ofNat 239343784676, Int.ofNat 5346144378051, Int.negSucc 3959692584516, Int.negSucc 1238009282030, Int.ofNat 3878697760101, Int.negSucc 2255702194413, Int.negSucc 175980064990,
    Int.ofNat 2340022631039, Int.negSucc 1564460925740, Int.ofNat 489805553277, Int.ofNat 1038041570182, Int.negSucc 1730713849409, Int.ofNat 570547208069, Int.ofNat 221683027506, Int.negSucc 1808757328936,
    Int.ofNat 1179490155138, Int.ofNat 828649624777, Int.negSucc 1186051256949, Int.ofNat 1306244122059, Int.ofNat 1134413854263, Int.negSucc 1628348927903, Int.negSucc 651802007103, Int.ofNat 1055172581024,
    Int.negSucc 538958900402, Int.negSucc 1526952474866, Int.ofNat 1496777739134, Int.ofNat 2675427858598, Int.negSucc 994310475403, Int.negSucc 2391077334840, Int.ofNat 233275731092, Int.ofNat 1411100810397,
    Int.ofNat 318776862950, Int.negSucc 740475219049, Int.negSucc 571349659913, Int.ofNat 829261654371, Int.ofNat 1616994483082, Int.ofNat 920689598005, Int.negSucc 138614522619, Int.negSucc 871757343171,
    Int.negSucc 1051864187163, Int.negSucc 805240749210, Int.negSucc 496589624565, Int.negSucc 249478521800, Int.negSucc 106810187052, Int.negSucc 40351037296, Int.negSucc 12938437912, Int.negSucc 3859349463
],
  [
    Int.negSucc 462593579964960748, Int.ofNat 879486381090328180, Int.negSucc 746096558586848611, Int.ofNat 537848768907294353, Int.negSucc 279896890650320861, Int.ofNat 10135173470523830, Int.ofNat 226532571065783818, Int.negSucc 389735506600209139,
    Int.ofNat 456455480551833853, Int.negSucc 428883836086643779, Int.ofNat 332995335094266893, Int.negSucc 208165671155324923, Int.ofNat 92620528319730226, Int.negSucc 11332860070591996, Int.negSucc 28846899891197568, Int.ofNat 36072459101813511,
    Int.negSucc 25518033497856863, Int.ofNat 11210869838227746, Int.negSucc 1267974708044828, Int.negSucc 2524490687407247, Int.ofNat 2227324311258484, Int.negSucc 695491051423035, Int.negSucc 310370942483470, Int.ofNat 451624429242794,
    Int.negSucc 164541194795811, Int.negSucc 77615369910186, Int.ofNat 114980135034296, Int.negSucc 34602439756406, Int.negSucc 31426315414070, Int.ofNat 35350773543565, Int.negSucc 6633662809543, Int.negSucc 13390097691438,
    Int.ofNat 11253024323380, Int.negSucc 969895374223, Int.negSucc 4714970174595, Int.ofNat 2382975570223, Int.ofNat 772707883665, Int.negSucc 918405948932, Int.negSucc 739316136343, Int.ofNat 1977855714211,
    Int.ofNat 164511663022, Int.negSucc 1640721271010, Int.ofNat 2242021638050, Int.negSucc 446460554728, Int.negSucc 2017349576610, Int.ofNat 1776415667231, Int.negSucc 709279453499, Int.negSucc 1636912106038,
    Int.ofNat 1858842285304, Int.ofNat 303522879381, Int.negSucc 1282109202916, Int.ofNat 1613233826962, Int.ofNat 1143615553687, Int.negSucc 2152094993565, Int.negSucc 361371216326, Int.ofNat 1433472297458,
    Int.negSucc 1396646216288, Int.negSucc 987228247199, Int.ofNat 2341384959358, Int.ofNat 1572008105830, Int.negSucc 1174929783093, Int.negSucc 1742605441486, Int.negSucc 52818837594, Int.ofNat 1531958010678,
    Int.ofNat 444970460884, Int.negSucc 1149266714628, Int.negSucc 336031560068, Int.ofNat 1130864076610, Int.ofNat 1464690036209, Int.ofNat 836458717090, Int.negSucc 278312637615, Int.negSucc 971441032153,
    Int.negSucc 1015118313815, Int.negSucc 773019287941, Int.negSucc 450543166901, Int.negSucc 220158256559, Int.negSucc 93013264631, Int.negSucc 33036294477, Int.negSucc 10859294764, Int.negSucc 2924655821
],
  [
    Int.negSucc 1921706439265011, Int.ofNat 32267648831725773, Int.negSucc 112214926869488134, Int.ofNat 227944707032831167, Int.negSucc 354735878209700002, Int.ofNat 462890574126026608, Int.negSucc 524765045545378825, Int.ofNat 523132521812262936,
    Int.negSucc 457454039074923108, Int.ofNat 344684955178233977, Int.negSucc 213531246870040035, Int.ofNat 94285300806106617, Int.negSucc 8693524061586515, Int.negSucc 35790344395584921, Int.ofNat 45376009270558763, Int.negSucc 34202461350949817,
    Int.ofNat 16971881003556962, Int.negSucc 3532564365694410, Int.negSucc 2762750958251587, Int.ofNat 3388404755107587, Int.negSucc 1592799241574735, Int.negSucc 64112994777939, Int.ofNat 639417505816475, Int.negSucc 412219589397533,
    Int.ofNat 20497155246845, Int.ofNat 156541700566312, Int.negSucc 108442408784881, Int.ofNat 259959192676, Int.ofNat 48032614888733, Int.negSucc 28293529547032, Int.negSucc 6942296123883, Int.ofNat 18127144780669,
    Int.negSucc 7345782720971, Int.negSucc 6511039918896, Int.ofNat 8532292566243, Int.negSucc 2722711680859, Int.negSucc 3062670128980, Int.ofNat 4176541257972, Int.negSucc 1365606422928, Int.negSucc 323529777052,
    Int.ofNat 1482987735250, Int.negSucc 810583873418, Int.ofNat 554916589174, Int.negSucc 74180987900, Int.negSucc 957994445280, Int.ofNat 745757121614, Int.negSucc 628211869872, Int.negSucc 1084844509691,
    Int.ofNat 1575563817128, Int.ofNat 70886626529, Int.negSucc 825503104743, Int.ofNat 1883836157033, Int.ofNat 199247090718, Int.negSucc 1939376536671, Int.ofNat 190292361301, Int.ofNat 741647958697,
    Int.negSucc 986294952103, Int.negSucc 712022708966, Int.ofNat 1899664819584, Int.ofNat 2050533017291, Int.negSucc 1616094944019, Int.negSucc 2283179916559, Int.ofNat 931140064938, Int.ofNat 1538702553936,
    Int.negSucc 258251555425, Int.negSucc 847539847613, Int.negSucc 137920523266, Int.ofNat 1117488543923, Int.ofNat 1580690434889, Int.ofNat 617406522869, Int.negSucc 456839156575, Int.negSucc 987549020377,
    Int.negSucc 1021189693000, Int.negSucc 712179916086, Int.negSucc 406027163978, Int.negSucc 193439587336, Int.negSucc 76825535234, Int.negSucc 27907191767, Int.negSucc 8231644017, Int.negSucc 2377889489
],
  [
    Int.ofNat 263447003336185833, Int.negSucc 535313652575869847, Int.ofNat 556697390772436454, Int.negSucc 580274823510191753, Int.ofNat 591003694342383708, Int.negSucc 573911634375236833, Int.ofNat 519329567292602020, Int.negSucc 427281549675423868,
    Int.ofNat 308918656639169159, Int.negSucc 183790618871330651, Int.ofNat 73577934960719288, Int.ofNat 5188919057226843, Int.negSucc 46245515976231751, Int.ofNat 54347912144063036, Int.negSucc 41691095517311533, Int.ofNat 22080207131561221,
    Int.negSucc 5781916171870379, Int.negSucc 2841375149460838, Int.ofNat 4572177078226005, Int.negSucc 2711105264135485, Int.ofNat 414846223859711, Int.ofNat 734903735635102, Int.negSucc 709524152620713, Int.ofNat 211780361936512,
    Int.ofNat 149493883462008, Int.negSucc 194099018561842, Int.ofNat 65318327462337, Int.ofNat 44964064536287, Int.negSucc 60230325275721, Int.ofNat 18079265650132, Int.ofNat 16537674093603, Int.negSucc 18989197118751,
    Int.ofNat 2872501016329, Int.ofNat 7193976648842, Int.negSucc 5256466135687, Int.negSucc 1767291593212, Int.ofNat 4271656075974, Int.negSucc 1023637888300, Int.negSucc 2448941281400, Int.ofNat 3402903477747,
    Int.negSucc 144031045853, Int.negSucc 2154119940887, Int.ofNat 2735160799209, Int.negSucc 916420272078, Int.negSucc 1973460526767, Int.ofNat 2023555251684, Int.negSucc 1232754737516, Int.negSucc 1103331334966,
    Int.ofNat 2244539888872, Int.negSucc 329844801486, Int.negSucc 846895078113, Int.ofNat 1840141302952, Int.ofNat 252943956892, Int.negSucc 2155788529741, Int.ofNat 222008177054, Int.ofNat 1240446967289,
    Int.negSucc 1788222581347, Int.negSucc 371951351068, Int.ofNat 3090694086683, Int.ofNat 707070763114, Int.negSucc 2172024149383, Int.negSucc 1063543670817, Int.ofNat 693293482764, Int.ofNat 1226962609967,
    Int.ofNat 39172854258, Int.negSucc 1148454205760, Int.ofNat 27385306089, Int.ofNat 1497390783674, Int.ofNat 1350411624851, Int.ofNat 448459999580, Int.negSucc 565177644333, Int.negSucc 1081082734499,
    Int.negSucc 961934382333, Int.negSucc 663030778293, Int.negSucc 360783520088, Int.negSucc 162308501325, Int.negSucc 65421664858, Int.negSucc 21272242011, Int.negSucc 6737393054, Int.negSucc 1637046150
],
  [
    Int.negSucc 299138323446882069, Int.ofNat 593660276107398266, Int.negSucc 578155309029555134, Int.ofNat 547516011939206075, Int.negSucc 496936902666737299, Int.ofNat 423844999216813031, Int.negSucc 330502934650191960, Int.ofNat 225188338865188478,
    Int.negSucc 121043069855627070, Int.ofNat 32587591438681829, Int.ofNat 28875874909790980, Int.negSucc 59005570347610909, Int.ofNat 61545616391229165, Int.negSucc 46305677620274830, Int.ofNat 25008706421536587, Int.negSucc 7024332648857814,
    Int.negSucc 3125796971946147, Int.ofNat 5725316810802595, Int.negSucc 3880365092883293, Int.ofNat 1031832899447816, Int.ofNat 732674945720663, Int.negSucc 1022077052241404, Int.ofNat 492019364093992, Int.ofNat 64938666361150,
    Int.negSucc 262831890840524, Int.ofNat 160629024882936, Int.ofNat 7010373786628, Int.negSucc 79511341655109, Int.ofNat 50196844458640, Int.ofNat 5937325187382, Int.negSucc 30079594680392, Int.ofNat 16957875326557,
    Int.ofNat 4068784027301, Int.negSucc 12596051452072, Int.ofNat 6457344857500, Int.ofNat 1535620649211, Int.negSucc 3952011631299, Int.ofNat 2107605740907, Int.ofNat 670262618718, Int.ofNat 14416906369,
    Int.negSucc 438469566772, Int.ofNat 484547087263, Int.ofNat 714213848452, Int.negSucc 1668971324111, Int.ofNat 224000372391, Int.ofNat 833461487019, Int.negSucc 1601921767930, Int.ofNat 54015732849,
    Int.ofNat 1720513539330, Int.negSucc 830119724587, Int.negSucc 174613510894, Int.ofNat 2221528443212, Int.negSucc 945033232002, Int.negSucc 1946465895789, Int.ofNat 1146094938288, Int.ofNat 129718577286,
    Int.negSucc 1338111851104, Int.ofNat 564196312107, Int.ofNat 2000976389290, Int.ofNat 862421365020, Int.negSucc 1928396772982, Int.negSucc 1756559972641, Int.ofNat 1478901677768, Int.ofNat 1461404163029,
    Int.negSucc 856612715277, Int.negSucc 828857600122, Int.ofNat 457268906636, Int.ofNat 1354972676849, Int.ofNat 1375337287218, Int.ofNat 234619818126, Int.negSucc 772868543144, Int.negSucc 1057112353342,
    Int.negSucc 941384616224, Int.negSucc 597521668447, Int.negSucc 310168998635, Int.negSucc 139544710925, Int.negSucc 50444337158, Int.negSucc 17549286160, Int.negSucc 4649961557, Int.negSucc 1296185226
]
]

private def c2_HH_4_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 198002091203138830, Int.negSucc 387320880723356025, Int.ofNat 361236048513873534, Int.negSucc 318020645678433443, Int.ofNat 259201032598452321, Int.negSucc 188630092142510559, Int.ofNat 113014878976011103, Int.negSucc 41335081268576403,
    Int.negSucc 17021044876488698, Int.ofNat 54892715360092662, Int.negSucc 69704846370055365, Int.ofNat 64389881258457773, Int.negSucc 46295890281860116, Int.ofNat 24449161249589990, Int.negSucc 6393695926850167, Int.negSucc 3986769757530032,
    Int.ofNat 6816625659962716, Int.negSucc 4891602072060277, Int.ofNat 1611889319943996, Int.ofNat 685642355255943, Int.negSucc 1313850074936180, Int.ofNat 813472354990364, Int.negSucc 80687481827356, Int.negSucc 304959876860295,
    Int.ofNat 276765170793959, Int.negSucc 69258582636917, Int.negSucc 78381600660443, Int.ofNat 89877996686200, Int.negSucc 26048973275634, Int.negSucc 26028797167844, Int.ofNat 29489598857823, Int.negSucc 5925514460816,
    Int.negSucc 12682114778173, Int.ofNat 11234757888290, Int.ofNat 42312939933, Int.negSucc 7245170068117, Int.ofNat 5683754790266, Int.ofNat 682827962667, Int.negSucc 3851809891310, Int.ofNat 3378395719820,
    Int.ofNat 159445717471, Int.negSucc 2086508739877, Int.ofNat 2138573090229, Int.negSucc 927571630162, Int.negSucc 1376850644734, Int.ofNat 1500615797725, Int.negSucc 1413841745833, Int.negSucc 149344874120,
    Int.ofNat 2014364283676, Int.negSucc 867832070254, Int.ofNat 42939128886, Int.ofNat 1541099838682, Int.negSucc 884217975175, Int.negSucc 1525003216155, Int.ofNat 698983619153, Int.ofNat 654552557982,
    Int.negSucc 1686575939159, Int.ofNat 401852935413, Int.ofNat 3313501281304, Int.negSucc 329992290805, Int.negSucc 2941750471148, Int.negSucc 85804525719, Int.ofNat 1456241673499, Int.ofNat 576137215805,
    Int.negSucc 417537967373, Int.negSucc 846076948260, Int.ofNat 482760562462, Int.ofNat 1735853460199, Int.ofNat 1091621449982, Int.negSucc 27796104158, Int.negSucc 828459261857, Int.negSucc 1122140454538,
    Int.negSucc 864126592595, Int.negSucc 532286134279, Int.negSucc 269654916228, Int.negSucc 109599395048, Int.negSucc 41994992312, Int.negSucc 12206699007, Int.negSucc 3712573450, Int.negSucc 788754659
],
  [
    Int.negSucc 71535783447348800, Int.ofNat 136307958182940345, Int.negSucc 116651818066495600, Int.ofNat 86082640279877452, Int.negSucc 48072932923509310, Int.ofNat 7545645114113564, Int.ofNat 29615410322088442, Int.negSucc 57639929308600153,
    Int.ofNat 72329391499565917, Int.negSucc 72402342645494888, Int.ofNat 60073411766976489, Int.negSucc 40449383981618765, Int.ofNat 19829845532853596, Int.negSucc 3574575613534626, Int.negSucc 5536692991867790, Int.ofNat 7755472204704155,
    Int.negSucc 5529779860764770, Int.ofNat 1949398352611545, Int.ofNat 696832693476983, Int.negSucc 1583599413233486, Int.ofNat 1132289778108359, Int.negSucc 262808245878732, Int.negSucc 309323119473249, Int.ofNat 386408362787487,
    Int.negSucc 167328718959873, Int.negSucc 54599547439776, Int.ofNat 125454791023269, Int.negSucc 69082116214284, Int.negSucc 11632156103013, Int.ofNat 43848338981991, Int.negSucc 26496735845680, Int.negSucc 3810382489578,
    Int.ofNat 15809951541616, Int.negSucc 9068495636048, Int.negSucc 2262474389912, Int.ofNat 5589885427330, Int.negSucc 1397894850949, Int.negSucc 2231096869156, Int.ofNat 2507868286209, Int.ofNat 1389414273332,
    Int.negSucc 2899985162155, Int.ofNat 1631148889913, Int.ofNat 1062055679002, Int.negSucc 3207243039498, Int.ofNat 1361782436493, Int.ofNat 774361859129, Int.negSucc 2267825454826, Int.ofNat 1329680267819,
    Int.ofNat 1438352087475, Int.negSucc 1517561156523, Int.ofNat 609050618127, Int.ofNat 2000029772883, Int.negSucc 1932403466823, Int.negSucc 1517058351117, Int.ofNat 1893545992179, Int.negSucc 654085332365,
    Int.negSucc 1407851445010, Int.ofNat 2101770062702, Int.ofNat 1635648192860, Int.negSucc 835269887221, Int.negSucc 1700579563231, Int.negSucc 726626252665, Int.ofNat 1624090704863, Int.ofNat 1087603281040,
    Int.negSucc 1278672291665, Int.negSucc 612782277406, Int.ofNat 1130173056648, Int.ofNat 1462832275189, Int.ofNat 962554188319, Int.negSucc 198055291559, Int.negSucc 1033702702149, Int.negSucc 1057823219862,
    Int.negSucc 810556391615, Int.negSucc 468772652947, Int.negSucc 217549602870, Int.negSucc 92168964306, Int.negSucc 29612959975, Int.negSucc 9836616449, Int.negSucc 2269031585, Int.negSucc 608582623
],
  [
    Int.negSucc 10518186786741670, Int.ofNat 24064907722675995, Int.negSucc 32543540739832666, Int.ofNat 44710957261706855, Int.negSucc 57864839631002349, Int.ofNat 68788836777017158, Int.negSucc 74422662079575064, Int.ofNat 72680730249083304,
    Int.negSucc 63181817560940339, Int.ofNat 47564354156479411, Int.negSucc 29141308784716187, Int.ofNat 11901890265985326, Int.ofNat 806193117556931, Int.negSucc 7363846766368345, Int.ofNat 8251838888089762, Int.negSucc 5547957266955493,
    Int.ofNat 1840495170305049, Int.ofNat 884785849429053, Int.negSucc 1850602542831129, Int.ofNat 1403818699524725, Int.negSucc 428880356903782, Int.negSucc 300634225650240, Int.ofNat 489264796204977, Int.negSucc 282182225523133,
    Int.negSucc 2180624867527, Int.ofNat 143686054001016, Int.negSucc 115042846669945, Int.ofNat 17131155041635, Int.ofNat 46285251776101, Int.negSucc 44439254181975, Int.ofNat 7363148493683, Int.ofNat 19002248788590,
    Int.negSucc 19337093273735, Int.ofNat 3633345981479, Int.ofNat 8369542181308, Int.negSucc 8437033147483, Int.ofNat 2522479374499, Int.ofNat 3055862092872, Int.negSucc 2910396692430, Int.ofNat 1050256610835,
    Int.ofNat 680402717928, Int.negSucc 769606988081, Int.ofNat 131040829116, Int.negSucc 490143505231, Int.negSucc 58003172616, Int.ofNat 95541902054, Int.negSucc 1068670205051, Int.ofNat 1088486042061,
    Int.ofNat 1004282952609, Int.negSucc 1088529490769, Int.ofNat 1248287307132, Int.ofNat 592921448421, Int.negSucc 1998754126019, Int.negSucc 206955776356, Int.ofNat 844622397662, Int.negSucc 292708027712,
    Int.negSucc 798713081455, Int.ofNat 1141194128478, Int.ofNat 2578064003736, Int.negSucc 1240451477486, Int.negSucc 3075927649261, Int.ofNat 946785475540, Int.ofNat 1997911642043, Int.negSucc 325560768087,
    Int.negSucc 807043274001, Int.negSucc 187326206096, Int.ofNat 962735474171, Int.ofNat 1719274066080, Int.ofNat 675717494956, Int.negSucc 533292511950, Int.negSucc 1023210645211, Int.negSucc 1072392635503,
    Int.negSucc 724805858755, Int.negSucc 392662583438, Int.negSucc 184988264913, Int.negSucc 66338362589, Int.negSucc 24104360258, Int.negSucc 6069667498, Int.negSucc 1768198625, Int.negSucc 314321038
],
  [
    Int.ofNat 35368654358086629, Int.negSucc 70998025172496887, Int.ofNat 71462698583500619, Int.negSucc 71263134875077285, Int.ofNat 69214886340613753, Int.negSucc 64190310724077664, Int.ofNat 55549082245314156, Int.negSucc 43512920155731378,
    Int.ofNat 29313944290293845, Int.negSucc 14999093550011856, Int.ofNat 2875926651900345, Int.ofNat 5230013956055770, Int.negSucc 8609910343677913, Int.ofNat 7900174959699218, Int.negSucc 4769180265331670, Int.ofNat 1202998344778868,
    Int.ofNat 1279159227506936, Int.negSucc 2091992844273039, Int.ofNat 1566750106157513, Int.negSucc 513352868727446, Int.negSucc 315277284956453, Int.ofNat 583629360845715, Int.negSucc 391182045638557, Int.ofNat 56432772660602,
    Int.ofNat 154757524506722, Int.negSucc 165938026258336, Int.ofNat 60721260855064, Int.ofNat 35955196410070, Int.negSucc 61214613015757, Int.ofNat 28556960194445, Int.ofNat 10391348281647, Int.negSucc 23267100428798,
    Int.ofNat 10710587422220, Int.ofNat 5722833202317, Int.negSucc 10436853820589, Int.ofNat 4002865057954, Int.ofNat 4353083143233, Int.negSucc 5705007623067, Int.ofNat 2088078090516, Int.ofNat 3248310654702,
    Int.negSucc 4188683525465, Int.ofNat 1605827078876, Int.ofNat 1352814971151, Int.negSucc 3616675999616, Int.ofNat 1743700898842, Int.ofNat 462182424191, Int.negSucc 2009713665191, Int.ofNat 2191529153177,
    Int.ofNat 637617628682, Int.negSucc 1473042119144, Int.ofNat 1168282894184, Int.ofNat 941207131984, Int.negSucc 2192311109341, Int.negSucc 660778521219, Int.ofNat 1973430834489, Int.negSucc 1234928984821,
    Int.negSucc 1021824529700, Int.ofNat 3342336919191, Int.ofNat 780673302978, Int.negSucc 2650327404005, Int.negSucc 844805714110, Int.ofNat 693204579259, Int.ofNat 1160696444550, Int.ofNat 406152830818,
    Int.negSucc 1273224989058, Int.negSucc 161266530520, Int.ofNat 1702247205740, Int.ofNat 1357990124556, Int.ofNat 358267466130, Int.negSucc 623279824502, Int.negSucc 1181796878800, Int.negSucc 977429744373,
    Int.negSucc 639603791291, Int.negSucc 337921643474, Int.negSucc 137002481018, Int.negSucc 54579590435, Int.negSucc 15103292391, Int.negSucc 4780272305, Int.negSucc 918533025, Int.negSucc 236543720
],
  [
    Int.negSucc 25524016769059189, Int.ofNat 50256846596721882, Int.negSucc 47817733333870559, Int.ofNat 43583957080787614, Int.negSucc 37457550200058516, Int.ofNat 29564979908862770, Int.negSucc 20404667270792409, Int.ofNat 10895377912840828,
    Int.negSucc 2254103034152733, Int.negSucc 4291306447010222, Int.ofNat 7888202728655265, Int.negSucc 8378344723773040, Int.ofNat 6403089870993151, Int.negSucc 3193168134526575, Int.ofNat 121939675240177, Int.ofNat 1802779703265261,
    Int.negSucc 2252393343122961, Int.ofNat 1573421543354607, Int.negSucc 476277846481754, Int.negSucc 375442090324178, Int.ofNat 666883949335471, Int.negSucc 476101718602934, Int.ofNat 106112460482040, Int.ofNat 159281157850404,
    Int.negSucc 207919169436968, Int.ofNat 103049211072606, Int.ofNat 22245728538977, Int.negSucc 76652076243225, Int.ofNat 53201220077634, Int.negSucc 2580859182465, Int.negSucc 28124124365818, Int.ofNat 24022859397660,
    Int.negSucc 4283750251169, Int.negSucc 9701498678719, Int.ofNat 9496986080230, Int.negSucc 1238622162088, Int.negSucc 3194560690082, Int.ofNat 2809259490238, Int.ofNat 1324421723282, Int.negSucc 2462271625497,
    Int.ofNat 374417263786, Int.ofNat 1731100623504, Int.negSucc 2533508519258, Int.ofNat 26358536847, Int.ofNat 1640392465034, Int.negSucc 1642270459276, Int.negSucc 207934495560, Int.ofNat 2102952679207,
    Int.negSucc 492913619942, Int.negSucc 831795888619, Int.ofNat 2226448050852, Int.negSucc 748483056446, Int.negSucc 2616493135142, Int.ofNat 1420768917881, Int.ofNat 525093156368, Int.negSucc 1308988201235,
    Int.ofNat 885289552084, Int.ofNat 1540191607110, Int.ofNat 668534380423, Int.negSucc 1605520036003, Int.negSucc 2197473700602, Int.ofNat 1598517121080, Int.ofNat 2019839432831, Int.negSucc 1173676385244,
    Int.negSucc 953090571497, Int.ofNat 739553164169, Int.ofNat 1342136139148, Int.ofNat 1350102777327, Int.ofNat 134136117032, Int.negSucc 973039939609, Int.negSucc 1107226475673, Int.negSucc 928606630430,
    Int.negSucc 557625502092, Int.negSucc 260103657283, Int.negSucc 113990078450, Int.negSucc 34954267772, Int.negSucc 12027788641, Int.negSucc 2510298199, Int.negSucc 699268191, Int.negSucc 97179649
],
  [
    Int.ofNat 8491180049069670, Int.negSucc 16296642145446080, Int.ofNat 14285563937005121, Int.negSucc 11101726214794944, Int.ofNat 7035675436562780, Int.negSucc 2541240296084173, Int.negSucc 1780347844506432, Int.ofNat 5262341577520752,
    Int.negSucc 7322706818233847, Int.ofNat 7645911889909442, Int.negSucc 6323971731751297, Int.ofNat 3880027497512951, Int.negSucc 1127506560467648, Int.negSucc 1099043110648712, Int.ofNat 2243985056450934, Int.negSucc 2213797459743953,
    Int.ofNat 1364150068368818, Int.negSucc 282095523776493, Int.negSucc 502608853938187, Int.ofNat 746429219653581, Int.negSucc 529450194272555, Int.ofNat 133264141503173, Int.ofNat 167129463638384, Int.negSucc 244498087481808,
    Int.ofNat 144515016456384, Int.ofNat 331221140673, Int.negSucc 81938430723132, Int.ofNat 72524338533338, Int.negSucc 17333177517478, Int.negSucc 27747122045038, Int.ofNat 33406787773291, Int.negSucc 11952415523740,
    Int.negSucc 10167527920465, Int.ofNat 16292269395510, Int.negSucc 7247798300373, Int.negSucc 3204220693948, Int.ofNat 7577451164494, Int.negSucc 3995471514169, Int.negSucc 818909389159, Int.ofNat 3352331128544,
    Int.negSucc 2420295249719, Int.ofNat 48547064733, Int.ofNat 926777671129, Int.negSucc 1931134614519, Int.ofNat 917538050052, Int.negSucc 163923621702, Int.negSucc 483972700120, Int.ofNat 2063602977259,
    Int.negSucc 523352524310, Int.negSucc 369396744442, Int.ofNat 1094243270384, Int.negSucc 897632617447, Int.negSucc 1253061529003, Int.ofNat 371056541348, Int.ofNat 1040004374926, Int.negSucc 1061384670306,
    Int.negSucc 166120694535, Int.ofNat 3432692113952, Int.negSucc 308554010310, Int.negSucc 3801272269372, Int.ofNat 401212937189, Int.ofNat 2085122354342, Int.ofNat 116462281104, Int.negSucc 432114344022,
    Int.negSucc 658985941036, Int.ofNat 477365798135, Int.ofNat 1931455050880, Int.ofNat 987465356929, Int.negSucc 342046099161, Int.negSucc 963094319387, Int.negSucc 1175518177838, Int.negSucc 821200312539,
    Int.negSucc 451927088895, Int.negSucc 218930330158, Int.negSucc 75185881879, Int.negSucc 28158438836, Int.negSucc 6420507595, Int.negSucc 1934127343, Int.negSucc 289224946, Int.negSucc 71417663
],
  [
    Int.ofNat 1071873775816449, Int.negSucc 2398348094573193, Int.ofNat 3111026148411885, Int.negSucc 4128807401928957, Int.ofNat 5214191690258685, Int.negSucc 6073637824624050, Int.ofNat 6417490034843428, Int.negSucc 6032909095532629,
    Int.ofNat 4868991078797609, Int.negSucc 3083425065157289, Int.ofNat 1037782723185273, Int.ofNat 799377141375241, Int.negSucc 1997747094206594, Int.ofNat 2331508539890764, Int.negSucc 1862767558117456, Int.ofNat 921662368674336,
    Int.ofNat 46343163076513, Int.negSucc 667211180352008, Int.ofNat 793033075589761, Int.negSucc 523141829590933, Int.ofNat 110948625821307, Int.ofNat 196648938159867, Int.negSucc 281221520842909, Int.ofNat 179163374233463,
    Int.negSucc 17766753015111, Int.negSucc 87573747382660, Int.ofNat 94671732564783, Int.negSucc 38796406893943, Int.negSucc 19202322869567, Int.ofNat 38933488297410, Int.negSucc 22707757307764, Int.negSucc 3603691219794,
    Int.ofNat 15988748365652, Int.negSucc 10390085116195, Int.negSucc 1578190856224, Int.ofNat 8397495006705, Int.negSucc 4766088896085, Int.negSucc 1572148681535, Int.ofNat 5849634648767, Int.negSucc 3932460654795,
    Int.negSucc 1219200428780, Int.ofNat 3736795622546, Int.negSucc 3915640185665, Int.ofNat 180371734027, Int.ofNat 2629616470998, Int.negSucc 2481752163495, Int.ofNat 878603339549, Int.ofNat 2097241419052,
    Int.negSucc 1608739647493, Int.negSucc 154727401517, Int.ofNat 2099722766756, Int.negSucc 1726439152512, Int.negSucc 2226378311523, Int.ofNat 2467001580316, Int.negSucc 85537641838, Int.negSucc 1840551061378,
    Int.ofNat 2761801888565, Int.ofNat 1322610426233, Int.negSucc 2016647576155, Int.negSucc 1112868063763, Int.negSucc 270535890130, Int.ofNat 1417491724709, Int.ofNat 1321317402983, Int.negSucc 1502798590870,
    Int.negSucc 686705798169, Int.ofNat 1648597902043, Int.ofNat 1458725762849, Int.ofNat 631537608817, Int.negSucc 445727148568, Int.negSucc 1240794647510, Int.negSucc 1056849447706, Int.negSucc 713548422055,
    Int.negSucc 384864758625, Int.negSucc 150089770551, Int.negSucc 61282082862, Int.negSucc 15373796163, Int.negSucc 5008332981, Int.negSucc 809298916, Int.negSucc 215385689, Int.negSucc 20726915
],
  [
    Int.negSucc 2343859629467883, Int.ofNat 4670037049081275, Int.negSucc 4594318273357244, Int.ofNat 4402717419131482, Int.negSucc 4016411790697350, Int.ofNat 3368456698215612, Int.negSucc 2434438776608739, Int.ofNat 1267392091093905,
    Int.negSucc 7108562883360, Int.negSucc 1133423986324903, Int.ofNat 1925124563950534, Int.negSucc 2196592765302602, Int.ofNat 1911464571617409, Int.negSucc 1197999656725909, Int.ofNat 320010224102663, Int.ofNat 421509663234903,
    Int.negSucc 803964744596702, Int.ofNat 772577761204511, Int.negSucc 445025890670468, Int.ofNat 40193740427608, Int.ofNat 241079434004622, Int.negSucc 305597001690971, Int.ofNat 192762874508472, Int.negSucc 20590272717067,
    Int.negSucc 97236050995522, Int.ofNat 113234828585829, Int.negSucc 55682081706868, Int.negSucc 14479412700276, Int.ofNat 47297450352350, Int.negSucc 37048562154677, Int.ofNat 5908387432912, Int.ofNat 16271984016729,
    Int.negSucc 17664819075793, Int.ofNat 6506764629917, Int.ofNat 5068100431303, Int.negSucc 6463671166153, Int.ofNat 2339901002886, Int.ofNat 2446326669997, Int.negSucc 2905467644398, Int.negSucc 167503534332,
    Int.ofNat 1931252770412, Int.negSucc 1837066373122, Int.negSucc 581361686772, Int.ofNat 1411505925085, Int.negSucc 659972996516, Int.negSucc 842297851410, Int.ofNat 1687476081679, Int.ofNat 835346467504,
    Int.negSucc 1500344773991, Int.ofNat 1354484797467, Int.ofNat 286686799819, Int.negSucc 2791174968209, Int.ofNat 699572109512, Int.ofNat 1119175831392, Int.negSucc 714596956349, Int.ofNat 222292877292,
    Int.ofNat 861550002916, Int.ofNat 1672150417563, Int.negSucc 1083635725049, Int.negSucc 3372637669941, Int.ofNat 1406377920202, Int.ofNat 2772993859238, Int.negSucc 1080361031396, Int.negSucc 1082254012513,
    Int.ofNat 491374944701, Int.ofNat 1124532533212, Int.ofNat 1615010948871, Int.ofNat 373606048372, Int.negSucc 969165707411, Int.negSucc 1140633154293, Int.negSucc 1012116015484, Int.negSucc 614744864186,
    Int.negSucc 277396879137, Int.negSucc 123776741782, Int.negSucc 34462725612, Int.negSucc 12144194005, Int.negSucc 2131151854, Int.negSucc 610926097, Int.negSucc 62961940, Int.negSucc 14899112
]
]

private def c2_HH_4_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 438347199777332, Int.negSucc 810553102857337, Int.ofNat 613250072141220, Int.negSucc 287840381648632, Int.negSucc 149645127125640, Int.ofNat 663988695957418, Int.negSucc 1190126909721122, Int.ofNat 1638818541243773,
    Int.negSucc 1906659829074036, Int.ofNat 1909046319538659, Int.negSucc 1609034008344720, Int.ofNat 1051091405897685, Int.negSucc 358302061736100, Int.negSucc 289560612684498, Int.ofNat 722739708767567, Int.negSucc 839249694551948,
    Int.ofNat 655663589899368, Int.negSucc 292765603156082, Int.negSucc 72981006159238, Int.ofNat 295870194217388, Int.negSucc 318749586859825, Int.ofNat 188121009551338, Int.negSucc 12629265671216, Int.negSucc 106806357388325,
    Int.ofNat 124414434325585, Int.negSucc 66137216423598, Int.negSucc 10077602628537, Int.ofNat 51175996387816, Int.negSucc 44880514592511, Int.ofNat 11443492777094, Int.ofNat 17671054307695, Int.negSucc 23864553246303,
    Int.ofNat 11708553986358, Int.ofNat 4749490695182, Int.negSucc 11445597720983, Int.ofNat 7873441332652, Int.ofNat 595834338149, Int.negSucc 5391207760107, Int.ofNat 4980969842366, Int.negSucc 1242478470713,
    Int.negSucc 2546126606582, Int.ofNat 2770507063644, Int.negSucc 2329385744475, Int.negSucc 9624192645, Int.ofNat 1707220870206, Int.negSucc 1368544553425, Int.ofNat 1672857359651, Int.ofNat 586308497658,
    Int.negSucc 1357414591830, Int.ofNat 586012862096, Int.ofNat 257243614376, Int.negSucc 1419933570598, Int.negSucc 680729746580, Int.ofNat 1926761469192, Int.negSucc 404710317488, Int.negSucc 1349289387870,
    Int.ofNat 3541684266227, Int.ofNat 503645171211, Int.negSucc 4210875557797, Int.ofNat 92881623120, Int.ofNat 2068177664492, Int.ofNat 299246192223, Int.ofNat 36656109852, Int.negSucc 923243427106,
    Int.ofNat 24530244977, Int.ofNat 2109451580528, Int.ofNat 1178495595253, Int.negSucc 277196379499, Int.negSucc 931265161597, Int.negSucc 1264188793411, Int.negSucc 881773185814, Int.negSucc 472892071211,
    Int.negSucc 231396820893, Int.negSucc 72289168850, Int.negSucc 27569879551, Int.negSucc 5285287424, Int.negSucc 1631203565, Int.negSucc 180702095, Int.negSucc 45947929, Int.negSucc 2287528
],
  [
    Int.ofNat 716053229459121, Int.negSucc 1449044445243277, Int.ofNat 1496850888574501, Int.negSucc 1557728722200123, Int.ofNat 1607922796687512, Int.negSucc 1610897473353372, Int.ofNat 1531065630536029, Int.negSucc 1334629585948859,
    Int.ofNat 1010759939258077, Int.negSucc 575920447845452, Int.ofNat 88082697627156, Int.ofNat 366945591437383, Int.negSucc 690251467175363, Int.ofNat 808765543331453, Int.negSucc 702141471892956, Int.ofNat 422131574255119,
    Int.negSucc 76685143905305, Int.negSucc 208894881584828, Int.ofNat 343401884258805, Int.negSucc 307760250468222, Int.ofNat 155721349522754, Int.ofNat 16742532669935, Int.negSucc 125967386848025, Int.ofNat 136949725810466,
    Int.negSucc 74380540303638, Int.negSucc 6126246353339, Int.ofNat 53802523178414, Int.negSucc 52767486122648, Int.ofNat 19767289280120, Int.ofNat 12966600202795, Int.negSucc 24792062009681, Int.ofNat 14995005681141,
    Int.ofNat 2256508804352, Int.negSucc 11018555530776, Int.ofNat 8839894896742, Int.ofNat 946537195132, Int.negSucc 6788585423671, Int.ofNat 6109447298977, Int.negSucc 820645792218, Int.negSucc 4954141156820,
    Int.ofNat 4848035345854, Int.negSucc 2086850899718, Int.negSucc 2120823052883, Int.ofNat 3908146422750, Int.negSucc 1636593125325, Int.negSucc 826954529115, Int.ofNat 2757993828821, Int.negSucc 757738858161,
    Int.negSucc 1513885405275, Int.ofNat 2239890447711, Int.negSucc 697897561046, Int.negSucc 3379364024842, Int.ofNat 2417290728916, Int.ofNat 1202600211919, Int.negSucc 2277511251380, Int.ofNat 2155305707363,
    Int.ofNat 1478457444237, Int.negSucc 1659903303131, Int.negSucc 980001305949, Int.negSucc 989291920337, Int.ofNat 1407047830071, Int.ofNat 2161791919572, Int.negSucc 1656630281198, Int.negSucc 1117760845288,
    Int.ofNat 1723368264005, Int.ofNat 1487819252399, Int.ofNat 740898969995, Int.negSucc 353419744794, Int.negSucc 1336393470949, Int.negSucc 1113001434234, Int.negSucc 739307128271, Int.negSucc 398736002034,
    Int.negSucc 141748549482, Int.negSucc 58560563880, Int.negSucc 12350427750, Int.negSucc 4102549113, Int.negSucc 490563807, Int.negSucc 133918126, Int.negSucc 7105367, Int.negSucc 1611687
],
  [
    Int.negSucc 474766779171987, Int.ofNat 932664032020651, Int.negSucc 879618396329423, Int.ofNat 786365768949805, Int.negSucc 646559400771830, Int.ofNat 457469403599481, Int.negSucc 221622731181973, Int.negSucc 46046227191148,
    Int.ofNat 318181230218392, Int.negSucc 553369930677421, Int.ofNat 706163258739794, Int.negSucc 736979088375689, Int.ofNat 631107503877969, Int.negSucc 407493458978250, Int.ofNat 123796256267756, Int.ofNat 141402647341857,
    Int.negSucc 311463120150386, Int.ofNat 345379805687311, Int.negSucc 252068572831757, Int.ofNat 89488855678965, Int.ofNat 64550553335689, Int.negSucc 147701370443010, Int.ofNat 139830885778078, Int.negSucc 68987090260185,
    Int.negSucc 14465452785892, Int.ofNat 62801570539113, Int.negSucc 62426374411492, Int.ofNat 27042475124001, Int.ofNat 11051027244537, Int.negSucc 28911567815898, Int.ofNat 23059953213585, Int.negSucc 4325467369614,
    Int.negSucc 8782448295529, Int.ofNat 11323979011430, Int.negSucc 3954354670675, Int.negSucc 3233554199226, Int.ofNat 4978452252666, Int.negSucc 2134746037337, Int.negSucc 2162602699147, Int.ofNat 2884223030340,
    Int.negSucc 1291703832651, Int.negSucc 1277398130215, Int.ofNat 1398811609480, Int.negSucc 54359335561, Int.negSucc 824517933858, Int.ofNat 1137643236836, Int.ofNat 1618888039025, Int.negSucc 1666672452645,
    Int.ofNat 279700254762, Int.ofNat 891481144357, Int.negSucc 2602919709524, Int.ofNat 333383098524, Int.ofNat 1372802712304, Int.negSucc 339991300365, Int.ofNat 221559036229, Int.ofNat 143557082268,
    Int.ofNat 1914456478229, Int.negSucc 413929238923, Int.negSucc 4176780074370, Int.ofNat 1209222342147, Int.ofNat 3512083836740, Int.negSucc 1161365419745, Int.negSucc 1215875174717, Int.ofNat 502756537146,
    Int.ofNat 940928608727, Int.ofNat 1761503344604, Int.ofNat 495560346740, Int.negSucc 1080530300841, Int.negSucc 1188301360492, Int.negSucc 1050334131548, Int.negSucc 629285989488, Int.negSucc 259391363761,
    Int.negSucc 116233648516, Int.negSucc 27198897221, Int.negSucc 9722749619, Int.negSucc 1260985514, Int.negSucc 369293346, Int.negSucc 20946443, Int.negSucc 5092931, Int.ofNat 0
],
  [
    Int.negSucc 117385995489474, Int.ofNat 249314106021798, Int.negSucc 289518517893442, Int.ofNat 354171352123859, Int.negSucc 434225902700476, Int.ofNat 521365437262681, Int.negSucc 598187336942903, Int.ofNat 648430949220203,
    Int.negSucc 650171204990302, Int.ofNat 589969243585712, Int.negSucc 459980800963872, Int.ofNat 272604691480783, Int.negSucc 54678462857056, Int.negSucc 148898825659256, Int.ofNat 292586238664774, Int.negSucc 341257520411102,
    Int.ofNat 288113337092481, Int.negSucc 159643734337537, Int.ofNat 6832534074280, Int.ofNat 111483381378403, Int.negSucc 158382256171639, Int.ofNat 127423927095035, Int.negSucc 50688529192366, Int.negSucc 28170272802974,
    Int.ofNat 69685618043244, Int.negSucc 63807087728929, Int.ofNat 25963397627853, Int.ofNat 14589895554269, Int.negSucc 33776434255736, Int.ofNat 27625680458168, Int.negSucc 6430746131238, Int.negSucc 11336955718426,
    Int.ofNat 16441560561308, Int.negSucc 8854868268587, Int.negSucc 1765794367268, Int.ofNat 8227882991019, Int.negSucc 6905157147541, Int.ofNat 1513041453393, Int.ofNat 2901506798983, Int.negSucc 4989493511486,
    Int.ofNat 2504892442809, Int.negSucc 346474599323, Int.negSucc 1637068426009, Int.ofNat 2827105300346, Int.negSucc 956180534669, Int.ofNat 476680973231, Int.ofNat 1202064290466, Int.negSucc 1455463690696,
    Int.negSucc 213224200617, Int.ofNat 745707251690, Int.negSucc 836349328720, Int.negSucc 1561915510662, Int.ofNat 2128874287574, Int.ofNat 756922287492, Int.negSucc 2238581749139, Int.ofNat 3132486139565,
    Int.ofNat 1201807608591, Int.negSucc 4662791996936, Int.ofNat 19002622278, Int.ofNat 2384003036305, Int.ofNat 156810700935, Int.ofNat 324318810560, Int.negSucc 948905021153, Int.negSucc 331797837511,
    Int.ofNat 2315096246284, Int.ofNat 1288010470940, Int.negSucc 408357362698, Int.negSucc 972761714168, Int.negSucc 1335455271695, Int.negSucc 900428744773, Int.negSucc 441825394554, Int.negSucc 215140665862,
    Int.negSucc 56447734188, Int.negSucc 21714545212, Int.negSucc 3071666189, Int.negSucc 964450303, Int.negSucc 58681940, Int.negSucc 15278794, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 276104970933594, Int.negSucc 550718222486480, Int.ofNat 546024167181784, Int.negSucc 533978267259894, Int.ofNat 510345611148394, Int.negSucc 468294190824874, Int.ofNat 402620830471098, Int.negSucc 309170943834216,
    Int.ofNat 189109831351450, Int.negSucc 49828285911353, Int.negSucc 93416882808645, Int.ofNat 218459229348660, Int.negSucc 301545312522432, Int.ofNat 322527098655223, Int.negSucc 275477225364904, Int.ofNat 171010031709560,
    Int.negSucc 39723165604662, Int.negSucc 79812447533149, Int.ofNat 150849971232640, Int.negSucc 156625090520269, Int.ofNat 104483140380898, Int.negSucc 25171685511949, Int.negSucc 44028907903656, Int.ofNat 74961936983595,
    Int.negSucc 62828040213785, Int.ofNat 23552603423865, Int.ofNat 15456526006443, Int.negSucc 34232693639574, Int.ofNat 27671568773669, Int.negSucc 6815392322576, Int.negSucc 11178072724443, Int.ofNat 16985995632000,
    Int.negSucc 8569543548683, Int.negSucc 2630726353146, Int.ofNat 10015414152235, Int.negSucc 8245813845515, Int.ofNat 635430670806, Int.ofNat 5057881881418, Int.negSucc 7374143509421, Int.ofNat 3193095120635,
    Int.ofNat 1700539083559, Int.negSucc 4205872437282, Int.ofNat 3758776198252, Int.ofNat 177417190889, Int.negSucc 2323380907452, Int.ofNat 2534363388398, Int.ofNat 474644907227, Int.negSucc 2524432138343,
    Int.ofNat 1595427098270, Int.ofNat 558868367030, Int.negSucc 4035785711685, Int.ofNat 2092784031441, Int.ofNat 2586086430108, Int.negSucc 2744688110464, Int.ofNat 1638268375171, Int.ofNat 1687346433092,
    Int.negSucc 1955410576337, Int.negSucc 663662535149, Int.negSucc 1074248649881, Int.ofNat 1159321012286, Int.ofNat 2813390093074, Int.negSucc 1769122073110, Int.negSucc 1548894260950, Int.ofNat 2023335276582,
    Int.ofNat 1549564733060, Int.ofNat 616836624506, Int.negSucc 390826689037, Int.negSucc 1476938840911, Int.negSucc 1148353863048, Int.negSucc 697732606008, Int.negSucc 370172931717, Int.negSucc 110354544798,
    Int.negSucc 45690810453, Int.negSucc 7095568267, Int.negSucc 2387315908, Int.negSucc 156418112, Int.negSucc 43572857, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 68242053029851, Int.ofNat 129899194875324, Int.negSucc 109287531292354, Int.ofNat 75492011683165, Int.negSucc 28159807064462, Int.negSucc 30274154301900, Int.ofNat 97282013674797, Int.negSucc 166072840379893,
    Int.ofNat 229016785534918, Int.negSucc 274497312953201, Int.ofNat 292485299365793, Int.negSucc 273548505418346, Int.ofNat 216214083897454, Int.negSucc 126238093513044, Int.ofNat 20765362799418, Int.ofNat 77173248032353,
    Int.negSucc 143119958711111, Int.ofNat 160449700636369, Int.negSucc 128211656546338, Int.ofNat 60743504362141, Int.ofNat 13015303476836, Int.negSucc 66858733968929, Int.ofNat 81281530626757, Int.negSucc 59747430867097,
    Int.ofNat 17322044583346, Int.ofNat 20780866969778, Int.negSucc 37975350846874, Int.ofNat 31457679550297, Int.negSucc 9895827724357, Int.negSucc 8803312697508, Int.ofNat 17047670143165, Int.negSucc 11024956781227,
    Int.ofNat 467697568417, Int.ofNat 7086883919736, Int.negSucc 7461622146912, Int.ofNat 1650343973064, Int.ofNat 3305122659396, Int.negSucc 5066191563116, Int.ofNat 2240818000057, Int.ofNat 1185065729908,
    Int.negSucc 2833639659987, Int.ofNat 1411216628153, Int.ofNat 994121190181, Int.negSucc 1094891479374, Int.ofNat 707237148532, Int.ofNat 2130118912319, Int.negSucc 1935015002467, Int.negSucc 689083094955,
    Int.ofNat 1526177271665, Int.negSucc 2585076395867, Int.ofNat 286223922374, Int.ofNat 1955744461041, Int.negSucc 622811533369, Int.ofNat 500476068389, Int.negSucc 131334385914, Int.ofNat 1320213765236,
    Int.ofNat 234951598370, Int.negSucc 4504273328376, Int.ofNat 986871089858, Int.ofNat 4405506630416, Int.negSucc 1452439544495, Int.negSucc 1613086094124, Int.ofNat 882859714937, Int.ofNat 920946340190,
    Int.ofNat 1727187545538, Int.ofNat 477582651432, Int.negSucc 1332569801313, Int.negSucc 1264007408131, Int.negSucc 1015437504191, Int.negSucc 589238620830, Int.negSucc 203060540514, Int.negSucc 90518320231,
    Int.negSucc 15551829802, Int.negSucc 5604461702, Int.negSucc 397129330, Int.negSucc 118269184, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 107364422555832, Int.ofNat 217578015174442, Int.negSucc 224325171742775, Int.ofNat 234871311159217, Int.negSucc 245599213439231, Int.ofNat 254282509517867, Int.negSucc 255787339078606, Int.ofNat 246368014276330,
    Int.negSucc 221388460834013, Int.ofNat 178619840916854, Int.negSucc 118660269331712, Int.ofNat 45739329309387, Int.ofNat 29990876426082, Int.negSucc 97027731928511, Int.ofNat 140013610416810, Int.negSucc 150834072186521,
    Int.ofNat 124390545109387, Int.negSucc 70922131945268, Int.ofNat 4498203582201, Int.ofNat 51215016374846, Int.negSucc 80855680002953, Int.ofNat 75690095114617, Int.negSucc 43410472248476, Int.ofNat 1045131844421,
    Int.ofNat 32360405287510, Int.negSucc 42844894273260, Int.ofNat 31706865123582, Int.negSucc 7685964732246, Int.negSucc 12907703181825, Int.ofNat 21315828956434, Int.negSucc 15456883923446, Int.ofNat 2900806711028,
    Int.ofNat 7832560926392, Int.negSucc 10575076527382, Int.ofNat 6455254852640, Int.ofNat 324376320744, Int.negSucc 5194190287749, Int.ofNat 4929340772352, Int.negSucc 3103231651293, Int.negSucc 602420525653,
    Int.ofNat 2214381258443, Int.negSucc 1807338601302, Int.ofNat 2155338409080, Int.ofNat 80233433318, Int.negSucc 341619975119, Int.ofNat 798239504119, Int.negSucc 1196178831149, Int.negSucc 437687470635,
    Int.ofNat 405386347189, Int.ofNat 27583721782, Int.negSucc 1605551989852, Int.ofNat 1546094337308, Int.ofNat 1986429950840, Int.negSucc 2692897986825, Int.ofNat 2202448115307, Int.ofNat 1935241495381,
    Int.negSucc 5242337690240, Int.negSucc 9041611447, Int.ofNat 3415020029859, Int.negSucc 323421106753, Int.ofNat 95544587806, Int.negSucc 614056509009, Int.negSucc 502960263636, Int.ofNat 2500562968027,
    Int.ofNat 1336280085856, Int.negSucc 790939999096, Int.negSucc 1114790604259, Int.negSucc 1348965755673, Int.negSucc 861288807590, Int.negSucc 351209772614, Int.negSucc 168640404747, Int.negSucc 32353248239,
    Int.negSucc 12483824252, Int.negSucc 961331682, Int.negSucc 305868581, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 88087436956406, Int.negSucc 174379074864344, Int.ofNat 167407330706005, Int.negSucc 155997238139000, Int.ofNat 137858642907238, Int.negSucc 113543037468908, Int.ofNat 81071422779258, Int.negSucc 42334821681045,
    Int.negSucc 2494748054164, Int.ofNat 48353707311462, Int.negSucc 91544238996695, Int.ofNat 123952438746206, Int.negSucc 140412718803261, Int.ofNat 134712164991276, Int.negSucc 107045400462807, Int.ofNat 60810416806769,
    Int.negSucc 6670493150706, Int.negSucc 42512975347339, Int.ofNat 73388894562166, Int.negSucc 78234260979864, Int.ofNat 57647362243833, Int.negSucc 21422619329470, Int.negSucc 15467694779547, Int.ofNat 38431617506863,
    Int.negSucc 40608003843600, Int.ofNat 24434891981785, Int.negSucc 807321963015, Int.negSucc 17193677876926, Int.ofNat 22531580710084, Int.negSucc 13645108552367, Int.ofNat 224090543780, Int.ofNat 11374217889811,
    Int.negSucc 13141308180526, Int.ofNat 7009493478349, Int.ofNat 1559123028715, Int.negSucc 8624530329636, Int.ofNat 7876157589806, Int.negSucc 3991185933277, Int.negSucc 1936656911582, Int.ofNat 5564201522880,
    Int.negSucc 4122987714728, Int.ofNat 1582121218379, Int.ofNat 2320028171317, Int.negSucc 2984648723580, Int.ofNat 1283623469886, Int.ofNat 1633478690711, Int.negSucc 2813134577592, Int.ofNat 342510624660,
    Int.ofNat 1910709575650, Int.negSucc 4034562816506, Int.ofNat 1340326462037, Int.ofNat 4186717437540, Int.negSucc 3333852689532, Int.ofNat 834684496207, Int.ofNat 2386429938027, Int.negSucc 2937360431815,
    Int.negSucc 466664411527, Int.negSucc 81142759363, Int.ofNat 630845073768, Int.ofNat 2986478639871, Int.negSucc 1693432268512, Int.negSucc 2000369217742, Int.ofNat 2538637200671, Int.ofNat 1723998491461,
    Int.ofNat 152178829210, Int.negSucc 601662218894, Int.negSucc 1609565281875, Int.negSucc 1142155717008, Int.negSucc 569797243189, Int.negSucc 294911374933, Int.negSucc 63897057878, Int.negSucc 26391477419,
    Int.negSucc 2220795835, Int.negSucc 754475835, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 17434882234493, Int.negSucc 36998570006006, Int.ofNat 43842145643644, Int.negSucc 54474511937875, Int.ofNat 68747130050011, Int.negSucc 84977944842572, Int.ofNat 101947009018104, Int.negSucc 116877146933420,
    Int.ofNat 127290060296999, Int.negSucc 129838530080507, Int.ofNat 121931725960305, Int.negSucc 102025990021900, Int.ofNat 70289884455390, Int.negSucc 30407723307781, Int.negSucc 12549898419996, Int.ofNat 49457301710525,
    Int.negSucc 73865313071966, Int.ofNat 78218338304533, Int.negSucc 63830338579493, Int.ofNat 33403747077053, Int.ofNat 899752043347, Int.negSucc 29449390947146, Int.ofNat 42003827881783, Int.negSucc 36574544421106,
    Int.ofNat 18594371455488, Int.ofNat 3687846931724, Int.negSucc 17480597559867, Int.ofNat 20706963238768, Int.negSucc 11242031782067, Int.negSucc 1006717493146, Int.ofNat 10252789043704, Int.negSucc 11508008557831,
    Int.ofNat 4864323079064, Int.ofNat 2546917627851, Int.negSucc 7983273536513, Int.ofNat 6722427677263, Int.negSucc 1937142168712, Int.negSucc 2993563873357, Int.ofNat 4899278022316, Int.negSucc 2821346352427,
    Int.negSucc 555500535261, Int.ofNat 3008690118763, Int.negSucc 1346688789643, Int.negSucc 485282429163, Int.ofNat 2913863096948, Int.negSucc 2169086148588, Int.negSucc 1995295351274, Int.ofNat 2735152917739,
    Int.negSucc 2616093572153, Int.negSucc 85572131249, Int.ofNat 3482700990079, Int.negSucc 1575197395467, Int.ofNat 270628193108, Int.ofNat 544847752364, Int.negSucc 65119777388, Int.ofNat 607401009767,
    Int.negSucc 3915458190692, Int.ofNat 588594089931, Int.ofNat 5306337070288, Int.negSucc 1796624688623, Int.negSucc 2463588656661, Int.ofNat 1708793537921, Int.ofNat 1220354694639, Int.ofNat 1331975931813,
    Int.ofNat 256996165028, Int.negSucc 1672569922124, Int.negSucc 1345045712794, Int.negSucc 864487158119, Int.negSucc 482712267781, Int.negSucc 119803545867, Int.negSucc 52954231279, Int.negSucc 4900073872,
    Int.negSucc 1776668902, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 56885760565504, Int.ofNat 113259792875485, Int.negSucc 113385477676074, Int.ofNat 111816535440467, Int.negSucc 109734517020071, Int.ofNat 104113297313056, Int.negSucc 96067457877800, Int.ofNat 82243991985975,
    Int.negSucc 64556990945004, Int.ofNat 40333215932508, Int.negSucc 13558657791078, Int.negSucc 16485438636975, Int.ofNat 43137822243929, Int.negSucc 65191942450544, Int.ofNat 75410492664639, Int.negSucc 73625054700408,
    Int.ofNat 57173642716833, Int.negSucc 30892516794918, Int.ofNat 21876752609, Int.ofNat 27147904160231, Int.negSucc 42598285066806, Int.ofNat 43858904445004, Int.negSucc 29950311253020, Int.ofNat 9672105338073,
    Int.ofNat 11022911192217, Int.negSucc 21955990066767, Int.ofNat 21948361580860, Int.negSucc 12029578038296, Int.negSucc 923175847403, Int.ofNat 10060347630363, Int.negSucc 12017676152345, Int.ofNat 7112667398596,
    Int.ofNat 229143160041, Int.negSucc 5596068920424, Int.ofNat 6255625458781, Int.negSucc 3907342487007, Int.negSucc 426095787001, Int.ofNat 2072730368170, Int.negSucc 2245882325311, Int.ofNat 1485752567745,
    Int.ofNat 470113939332, Int.ofNat 843684307747, Int.negSucc 185187304728, Int.ofNat 127519957845, Int.negSucc 85989154733, Int.negSucc 1730417216930, Int.ofNat 662304707909, Int.negSucc 250989693326,
    Int.ofNat 257270123084, Int.negSucc 163269674794, Int.ofNat 201688960149, Int.ofNat 2480091977235, Int.negSucc 2206502823368, Int.ofNat 625783960798, Int.ofNat 2596644305790, Int.negSucc 5475956275759,
    Int.negSucc 274509950022, Int.ofNat 5237792208927, Int.negSucc 1030878478992, Int.negSucc 1068044375847, Int.ofNat 300257071747, Int.negSucc 248920663551, Int.ofNat 2416871440373, Int.ofNat 1251560406706,
    Int.negSucc 1407909663877, Int.negSucc 1346489300492, Int.negSucc 1220947654116, Int.negSucc 736335137756, Int.negSucc 213198937901, Int.negSucc 100824547130, Int.negSucc 10334495614, Int.negSucc 3997505029,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17042338037567, Int.negSucc 33368143863764, Int.ofNat 29222477686447, Int.negSucc 23559225883501, Int.ofNat 14461160882926, Int.negSucc 3859027854921, Int.negSucc 9652717981015, Int.ofNat 23828391593957,
    Int.negSucc 38993854734356, Int.ofNat 52385846053557, Int.negSucc 63018406599876, Int.ofNat 68119454137454, Int.negSucc 66248561718770, Int.ofNat 56360809146895, Int.negSucc 38642223042290, Int.ofNat 15837389721939,
    Int.ofNat 8821702510551, Int.negSucc 29406581043002, Int.ofNat 41987900586909, Int.negSucc 42633822934203, Int.ofNat 32131735900591, Int.negSucc 13575797547324, Int.negSucc 6387688705126, Int.ofNat 21202203135638,
    Int.negSucc 25837423239780, Int.ofNat 20204379929791, Int.negSucc 6963565161960, Int.negSucc 6095534135016, Int.ofNat 14996059419887, Int.negSucc 14742296598949, Int.ofNat 8302517376986, Int.ofNat 797071343619,
    Int.negSucc 8393450858081, Int.ofNat 9292628604631, Int.negSucc 7183966841051, Int.ofNat 869569835925, Int.ofNat 3646409513839, Int.negSucc 5001904941851, Int.ofNat 4823806013267, Int.negSucc 710955404651,
    Int.negSucc 1176081945148, Int.ofNat 2605490976127, Int.negSucc 2000109906033, Int.negSucc 447454701654, Int.ofNat 1661480738737, Int.negSucc 1621677364614, Int.negSucc 1072214052891, Int.ofNat 2626186837187,
    Int.negSucc 2722237367267, Int.negSucc 137010744604, Int.ofNat 5495256751532, Int.negSucc 3426469530176, Int.negSucc 805280768749, Int.ofNat 3638631595434, Int.negSucc 4081260387067, Int.negSucc 799089246471,
    Int.ofNat 2386752240024, Int.negSucc 166145736159, Int.ofNat 1996677415850, Int.negSucc 1057509957824, Int.negSucc 2181975142905, Int.ofNat 3009265187394, Int.ofNat 1976556109768, Int.negSucc 733787125694,
    Int.negSucc 1018456146834, Int.negSucc 1593998069459, Int.negSucc 1039787473625, Int.negSucc 359922765032, Int.negSucc 182067160406, Int.negSucc 20848487158, Int.negSucc 8600692639, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23786637132635, Int.negSucc 48194186312980, Int.ofNat 49798135975438, Int.negSucc 52370532990940, Int.ofNat 55302279877794, Int.negSucc 58333593211647, Int.ofNat 60405920828677, Int.negSucc 61119381472476,
    Int.ofNat 59022683133232, Int.negSucc 53992566242396, Int.ofNat 44639408440394, Int.negSucc 31973434436426, Int.ofNat 15496210359445, Int.ofNat 1804702567051, Int.negSucc 19081416418004, Int.ofNat 31838737022821,
    Int.negSucc 39019483103013, Int.ofNat 37435956777170, Int.negSucc 28333028837529, Int.ofNat 13248056158728, Int.ofNat 3758875958624, Int.negSucc 16940627010006, Int.ofNat 24043589537612, Int.negSucc 20695841804117,
    Int.ofNat 11828753172505, Int.ofNat 1935454741577, Int.negSucc 11755278792323, Int.ofNat 16132092026607, Int.negSucc 12724090793663, Int.ofNat 3475306692729, Int.ofNat 4917665866817, Int.negSucc 11400821219984,
    Int.ofNat 10070196532400, Int.negSucc 5215132195516, Int.negSucc 1625087443603, Int.ofNat 6666889427362, Int.negSucc 6402405410011, Int.ofNat 3620955443529, Int.ofNat 1287482951853, Int.negSucc 3780643458900,
    Int.ofNat 3478931324402, Int.ofNat 31990317675, Int.negSucc 2621536614986, Int.ofNat 3143878587705, Int.negSucc 1118874587350, Int.negSucc 3871912980957, Int.ofNat 4000460970796, Int.negSucc 1646532606765,
    Int.negSucc 1592937639505, Int.ofNat 5721509692521, Int.negSucc 2421736493904, Int.negSucc 1503556481829, Int.ofNat 2483650039842, Int.negSucc 1731369288083, Int.ofNat 120638303681, Int.negSucc 1623947732934,
    Int.negSucc 58988695546, Int.ofNat 5328384460051, Int.negSucc 1738193280951, Int.negSucc 3564048969914, Int.ofNat 2827795039261, Int.ofNat 1947005287624, Int.ofNat 322098465407, Int.negSucc 289318191612,
    Int.negSucc 1901910065486, Int.negSucc 1344504416624, Int.negSucc 575939698399, Int.negSucc 311523860969, Int.negSucc 40256712547, Int.negSucc 17707308375, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24456978480916, Int.ofNat 47728310063984, Int.negSucc 47288229493991, Int.ofNat 44303084537457, Int.negSucc 41716544265533, Int.ofNat 36182477014130, Int.negSucc 30560019283632, Int.ofNat 21755469352932,
    Int.negSucc 12703360631382, Int.ofNat 1088505950206, Int.ofNat 9973308347004, Int.negSucc 21460754593794, Int.ofNat 30391187452109, Int.negSucc 36311634921803, Int.ofNat 37560571710650, Int.negSucc 33057125829061,
    Int.ofNat 24292883074991, Int.negSucc 10723472845839, Int.negSucc 2282938527036, Int.ofNat 14953137594301, Int.negSucc 20619312940212, Int.ofNat 21467004234108, Int.negSucc 14359485407134, Int.ofNat 4545135113157,
    Int.ofNat 5931672690434, Int.negSucc 12734578245184, Int.ofNat 13016297446700, Int.negSucc 8709412379448, Int.ofNat 333137461526, Int.ofNat 6126066833911, Int.negSucc 9390873400607, Int.ofNat 7521016484901,
    Int.negSucc 2514560652494, Int.negSucc 2637315713431, Int.ofNat 5102388386518, Int.negSucc 4406977137852, Int.ofNat 1194599940054, Int.ofNat 1982033915445, Int.negSucc 1995249415473, Int.ofNat 1501487770304,
    Int.ofNat 1982539332842, Int.negSucc 2602565485684, Int.ofNat 704829174563, Int.ofNat 604287232959, Int.negSucc 3926493927499, Int.ofNat 2610577332068, Int.ofNat 378612556623, Int.negSucc 1421102575868,
    Int.ofNat 2754303782304, Int.negSucc 1096472822900, Int.ofNat 745591761577, Int.negSucc 57013678060, Int.negSucc 1169528321960, Int.ofNat 2350959374386, Int.negSucc 4245580529356, Int.negSucc 887864248898,
    Int.ofNat 7013571963901, Int.negSucc 1543121044693, Int.negSucc 3322604726908, Int.ofNat 1887308959779, Int.ofNat 833845773973, Int.ofNat 1584264722768, Int.ofNat 780548897886, Int.negSucc 2032586488962,
    Int.negSucc 1561544264674, Int.negSucc 872429115926, Int.negSucc 504313837681, Int.negSucc 74445119030, Int.negSucc 34908693654, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2932757469670, Int.ofNat 6506574215020, Int.negSucc 8055722610187, Int.ofNat 10864905299129, Int.negSucc 14321646440539, Int.ofNat 18887945251371, Int.negSucc 23439458590788, Int.ofNat 28620153409701,
    Int.negSucc 32563551979509, Int.ofNat 36194264154715, Int.negSucc 36919522378988, Int.ofNat 36206119034513, Int.negSucc 31229031646278, Int.ofNat 24448524107499, Int.negSucc 13743210604683, Int.ofNat 2813336119840,
    Int.ofNat 9050000834237, Int.negSucc 17715736964025, Int.ofNat 23029252790762, Int.negSucc 22618961749684, Int.ofNat 17239816696222, Int.negSucc 8112291629083, Int.negSucc 2247634691060, Int.ofNat 10546809400814,
    Int.negSucc 14518897412086, Int.ofNat 13285374083659, Int.negSucc 7442187373168, Int.ofNat 145358141519, Int.ofNat 6173903648357, Int.negSucc 9116114514013, Int.ofNat 7471882912889, Int.negSucc 4266391706104,
    Int.negSucc 981970689010, Int.ofNat 3205341191013, Int.negSucc 3955229068988, Int.ofNat 3171522590367, Int.negSucc 260827682846, Int.ofNat 513551130797, Int.ofNat 1016154958150, Int.negSucc 308793599128,
    Int.negSucc 235200505288, Int.negSucc 971933361867, Int.ofNat 17756489436, Int.negSucc 704803947761, Int.ofNat 734914177352, Int.negSucc 696471035652, Int.ofNat 951607755388, Int.ofNat 224693457354,
    Int.negSucc 1600213392503, Int.ofNat 4589104305173, Int.negSucc 1815916735326, Int.negSucc 2992155489699, Int.ofNat 4412308507051, Int.negSucc 4107024061433, Int.negSucc 1866599724148, Int.ofNat 5928124074525,
    Int.negSucc 897687113759, Int.negSucc 1005719064113, Int.ofNat 556660819509, Int.negSucc 1271032778705, Int.ofNat 2748027588829, Int.ofNat 1943060376409, Int.negSucc 1866708728003, Int.negSucc 1566292432553,
    Int.negSucc 1248673648397, Int.negSucc 770680781239, Int.negSucc 131917171048, Int.negSucc 65938643569, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16686966217165, Int.negSucc 33299880581808, Int.ofNat 33432472975464, Int.negSucc 33297727938397, Int.ofNat 33070945769984, Int.negSucc 32238758917473, Int.ofNat 30765133781609, Int.negSucc 28231564949627,
    Int.ofNat 24441935633249, Int.negSucc 19303153439867, Int.ofNat 12654875805617, Int.negSucc 5016270199130, Int.negSucc 3431022101073, Int.ofNat 11459131893868, Int.negSucc 18365443051601, Int.ofNat 22753137235980,
    Int.negSucc 23678283535645, Int.ofNat 20961033735176, Int.negSucc 14069729958111, Int.ofNat 5463751499892, Int.ofNat 4861686170995, Int.negSucc 12191292530576, Int.ofNat 17239939726214, Int.negSucc 16093926960647,
    Int.ofNat 11415802041949, Int.negSucc 3409423669337, Int.negSucc 5082940145553, Int.ofNat 9999575555152, Int.negSucc 12589649424876, Int.ofNat 8682413277811, Int.negSucc 4174666963840, Int.negSucc 2212622406019,
    Int.ofNat 6299613542318, Int.negSucc 6402958859769, Int.ofNat 5573022462513, Int.negSucc 808334385224, Int.negSucc 1541075803729, Int.ofNat 3383508847486, Int.negSucc 2988874443273, Int.ofNat 380178899772,
    Int.ofNat 1475641788941, Int.negSucc 2454922043708, Int.ofNat 979601853201, Int.ofNat 1317055432812, Int.negSucc 4177173507453, Int.ofNat 2966537229200, Int.ofNat 1120845205866, Int.negSucc 3586371421286,
    Int.ofNat 6453447318032, Int.negSucc 1566141879486, Int.negSucc 4894364039717, Int.ofNat 4757925649153, Int.negSucc 2292147344752, Int.negSucc 1806599815366, Int.ofNat 2704190875353, Int.negSucc 605590302562,
    Int.ofNat 2737627040666, Int.negSucc 586227392707, Int.negSucc 3721197982506, Int.ofNat 3471372510353, Int.ofNat 2772429751055, Int.negSucc 1317124311962, Int.negSucc 1223308411140, Int.negSucc 1683992052223,
    Int.negSucc 1107925200415, Int.negSucc 224101811558, Int.negSucc 119402408625, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5746413686950, Int.ofNat 10970369814534, Int.negSucc 10284489019181, Int.ofNat 8574778139506, Int.negSucc 6576828951872, Int.ofNat 3675600191858, Int.negSucc 324601915043, Int.negSucc 3545967970594,
    Int.ofNat 7900656218501, Int.negSucc 11915217306197, Int.ofNat 16160432368545, Int.negSucc 18646760995004, Int.ofNat 20865449928108, Int.negSucc 19703231906110, Int.ofNat 18011335642328, Int.negSucc 12106604750304,
    Int.ofNat 6462500722965, Int.ofNat 2246030570175, Int.negSucc 8567850192596, Int.ofNat 14760189062184, Int.negSucc 16556512057317, Int.ofNat 15127130788524, Int.negSucc 10232291901519, Int.ofNat 2102965924911,
    Int.ofNat 4717138109045, Int.negSucc 11587355848646, Int.ofNat 12576680828242, Int.negSucc 11251866278957, Int.ofNat 5354463948491, Int.ofNat 1255524197381, Int.negSucc 6088202543367, Int.ofNat 8827189445195,
    Int.negSucc 6497417927574, Int.ofNat 2868731192152, Int.ofNat 1955692292781, Int.negSucc 4554302518898, Int.ofNat 4358040103470, Int.negSucc 1171512230063, Int.negSucc 1851648388737, Int.ofNat 4121934152751,
    Int.negSucc 3089352167746, Int.negSucc 1369311088813, Int.ofNat 3474502393944, Int.negSucc 5494236387162, Int.ofNat 2454452277647, Int.ofNat 3712540147855, Int.negSucc 4625440450827, Int.ofNat 4860301048524,
    Int.negSucc 384612289654, Int.negSucc 4131634052400, Int.ofNat 3298304685997, Int.negSucc 1420770114379, Int.negSucc 160298656671, Int.negSucc 537832904494, Int.negSucc 1258876612303, Int.ofNat 6303756754029,
    Int.negSucc 1065727896001, Int.negSucc 5463273247785, Int.ofNat 3518962738796, Int.ofNat 2774406811475, Int.negSucc 374623429688, Int.negSucc 433653797573, Int.negSucc 2131311789827, Int.negSucc 1490296264784,
    Int.negSucc 365140543386, Int.negSucc 207383130770, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 5788901139547, Int.ofNat 12735858029375, Int.negSucc 12210770213005, Int.ofNat 13969031251082, Int.negSucc 13870187751616, Int.ofNat 15928393722693, Int.negSucc 15782481175437, Int.ofNat 17513412695311,
    Int.negSucc 16574616010138, Int.ofNat 17058531618754, Int.negSucc 14489785706414, Int.ofNat 12838653451746, Int.negSucc 8247916925731, Int.ofNat 4323338168961, Int.ofNat 1433102407838, Int.negSucc 6228821539484,
    Int.ofNat 10646565531218, Int.negSucc 13453531108066, Int.ofNat 13481089523850, Int.negSucc 11867192881024, Int.ofNat 6730066920845, Int.negSucc 1575277435087, Int.negSucc 5019224356831, Int.ofNat 8979660258940,
    Int.negSucc 11082160527678, Int.ofNat 9620436176181, Int.negSucc 5503633189513, Int.ofNat 410247437667, Int.ofNat 4356955088987, Int.negSucc 6735856765171, Int.ofNat 6043761479444, Int.negSucc 3332662803785,
    Int.negSucc 478088560071, Int.ofNat 3365182619741, Int.negSucc 2982611925252, Int.ofNat 2142412911943, Int.ofNat 1906995608945, Int.negSucc 3092403179530, Int.ofNat 2526682778540, Int.negSucc 1084421943605,
    Int.negSucc 3783920162885, Int.ofNat 3898570435560, Int.negSucc 3082711796607, Int.ofNat 720378732770, Int.ofNat 3860149480139, Int.negSucc 3379563215333, Int.ofNat 2425128541620, Int.negSucc 414757638050,
    Int.negSucc 698172763783, Int.ofNat 1592303800320, Int.negSucc 3160084339431, Int.ofNat 2361792901420, Int.negSucc 1711270061642, Int.negSucc 2716896709691, Int.ofNat 7987225880448, Int.negSucc 818257768089,
    Int.negSucc 5486560255806, Int.ofNat 2896082923148, Int.ofNat 1586127663439, Int.ofNat 858488503264, Int.ofNat 803467323113, Int.negSucc 2515981390550, Int.negSucc 1859347366704, Int.negSucc 570844908016,
    Int.negSucc 345638551284, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7732208023579, Int.negSucc 15100196607658, Int.ofNat 15122563388735, Int.negSucc 14406993225074, Int.ofNat 13905579401084, Int.negSucc 12655433043741, Int.ofNat 11317377659360, Int.negSucc 9279191208107,
    Int.ofNat 6832008000415, Int.negSucc 3904731681008, Int.ofNat 423727378381, Int.ofNat 3017159651519, Int.negSucc 6757140348585, Int.ofNat 9622211804703, Int.negSucc 12070546683233, Int.ofNat 12801771433344,
    Int.negSucc 12288157727248, Int.ofNat 9899545349098, Int.negSucc 6086564674275, Int.ofNat 1545813570333, Int.ofNat 3370723137047, Int.negSucc 6984149852892, Int.ofNat 9201153119612, Int.negSucc 9079405755687,
    Int.ofNat 6633416729156, Int.negSucc 3521925926396, Int.negSucc 1036054382830, Int.ofNat 3146346208453, Int.negSucc 5081763215925, Int.ofNat 4064750630642, Int.negSucc 2064823258858, Int.ofNat 819938351992,
    Int.ofNat 1786229448219, Int.negSucc 277206335810, Int.ofNat 740478473499, Int.ofNat 831039489884, Int.negSucc 1481182108501, Int.negSucc 386437736844, Int.ofNat 92746842603, Int.negSucc 2253656393635,
    Int.ofNat 2061093993238, Int.negSucc 938022681214, Int.ofNat 702220302047, Int.ofNat 820938171656, Int.negSucc 1451964154071, Int.ofNat 2772600988804, Int.negSucc 2339029375842, Int.ofNat 2392859958969,
    Int.ofNat 1362757482537, Int.negSucc 6493906865406, Int.ofNat 4255262641510, Int.negSucc 436902888843, Int.negSucc 4100304018242, Int.ofNat 7087414391936, Int.negSucc 285900439073, Int.negSucc 3394222696205,
    Int.ofNat 1893117048181, Int.negSucc 801751128353, Int.ofNat 2168369352101, Int.ofNat 2335674744736, Int.negSucc 2743320481582, Int.negSucc 2118887865999, Int.negSucc 856592478943, Int.negSucc 553021682054,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 126820147740, Int.negSucc 237136624707, Int.ofNat 986326236622, Int.negSucc 1659401213385, Int.ofNat 3142569897634, Int.negSucc 4397356377992, Int.ofNat 6511855421618, Int.negSucc 8078904671324,
    Int.ofNat 10492399477000, Int.negSucc 11822998926462, Int.ofNat 13861338029034, Int.negSucc 14112863748044, Int.ofNat 14817581218051, Int.negSucc 13125437237695, Int.ofNat 11658361574369, Int.negSucc 7791504525589,
    Int.ofNat 4168650936867, Int.ofNat 717268462274, Int.negSucc 5055170652996, Int.ofNat 8395404008637, Int.negSucc 11040856342715, Int.ofNat 10376750798628, Int.negSucc 9741677462068, Int.ofNat 5192491110751,
    Int.negSucc 2231588581015, Int.negSucc 2627202566671, Int.ofNat 5065643131622, Int.negSucc 6038217943390, Int.ofNat 6217286604162, Int.negSucc 2907258114824, Int.ofNat 1901797154627, Int.ofNat 1687235455745,
    Int.negSucc 2038739228684, Int.ofNat 2220273111937, Int.negSucc 1800977339055, Int.negSucc 460501971419, Int.ofNat 654776957304, Int.negSucc 1437671846786, Int.ofNat 579342405511, Int.ofNat 1100324131271,
    Int.negSucc 2694533356141, Int.ofNat 2742268156126, Int.negSucc 1502646861574, Int.negSucc 1401869253115, Int.ofNat 5995477328771, Int.negSucc 4511236409985, Int.ofNat 2305636907090, Int.ofNat 2768987645997,
    Int.negSucc 8590726088628, Int.ofNat 4474386107746, Int.ofNat 1571042544227, Int.negSucc 4395212419719, Int.ofNat 4497051279918, Int.negSucc 182780004866, Int.ofNat 233104540931, Int.ofNat 989559412159,
    Int.negSucc 3914278542702, Int.ofNat 3276585814510, Int.ofNat 3838543537967, Int.negSucc 2716588350124, Int.negSucc 2139434883486, Int.negSucc 1234143990846, Int.negSucc 849765023644, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7326952812409, Int.ofNat 15704187178497, Int.negSucc 14789154065788, Int.ofNat 15901145211900, Int.negSucc 15024594454357, Int.ofNat 15940558629411, Int.negSucc 14853109469014, Int.ofNat 15134355876181,
    Int.negSucc 13487216472591, Int.ofNat 12591591403777, Int.negSucc 10086249759764, Int.ofNat 7594472128501, Int.negSucc 4267519653005, Int.ofNat 272318129493, Int.ofNat 3171443562111, Int.negSucc 7686345525430,
    Int.ofNat 9801519061370, Int.negSucc 13010113412139, Int.ofNat 12228059799408, Int.negSucc 12353255540641, Int.ofNat 8341615152636, Int.negSucc 5170373745159, Int.negSucc 18821170174, Int.ofNat 4282735838895,
    Int.negSucc 6964973340735, Int.ofNat 9005797583015, Int.negSucc 6987745158003, Int.ofNat 5435267737489, Int.negSucc 821828676960, Int.negSucc 2001380710990, Int.ofNat 4336165478907, Int.negSucc 4696764946225,
    Int.ofNat 2691718607586, Int.negSucc 90062819968, Int.negSucc 2527729511419, Int.ofNat 3911983272203, Int.negSucc 2748891059912, Int.negSucc 427291439395, Int.ofNat 2946536709969, Int.negSucc 6029242769169,
    Int.ofNat 4052430725636, Int.ofNat 142576466968, Int.negSucc 3445451168285, Int.ofNat 8437417830568, Int.negSucc 4851752799510, Int.negSucc 410075749946, Int.ofNat 4255679502466, Int.negSucc 7609441377860,
    Int.ofNat 3377424575719, Int.ofNat 1902709961284, Int.negSucc 3258115794518, Int.ofNat 2233743790034, Int.negSucc 1037331416149, Int.ofNat 3972664354853, Int.ofNat 637574815378, Int.negSucc 6859799387473,
    Int.ofNat 3928710299634, Int.ofNat 4859525657926, Int.negSucc 2363519869937, Int.negSucc 1776039342043, Int.negSucc 1707708224657, Int.negSucc 1254415034903, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3300965959357, Int.negSucc 6952328226769, Int.ofNat 6074696358130, Int.negSucc 5952001982195, Int.ofNat 4442250908474, Int.negSucc 3856138883457, Int.ofNat 1612942355205, Int.negSucc 592223453725,
    Int.negSucc 2362063705797, Int.ofNat 3655013099616, Int.negSucc 7004455412524, Int.ofNat 8148923361077, Int.negSucc 11146230230198, Int.ofNat 11438793058601, Int.negSucc 12975768643851, Int.ofNat 11672958155172,
    Int.negSucc 10757656758802, Int.ofNat 7661698240527, Int.negSucc 4275056029633, Int.ofNat 377805870328, Int.ofNat 3852352511236, Int.negSucc 6417637885160, Int.ofNat 8722941122967, Int.negSucc 8070391848246,
    Int.ofNat 6667104654167, Int.negSucc 3227544465745, Int.negSucc 404010079691, Int.ofNat 3469812658684, Int.negSucc 5144190033440, Int.ofNat 4883586172577, Int.negSucc 2173280581704, Int.negSucc 341792021969,
    Int.ofNat 4072941532547, Int.negSucc 4630733426979, Int.ofNat 3413649752861, Int.negSucc 942736667537, Int.negSucc 4493959985739, Int.ofNat 5292533349044, Int.negSucc 6022553341058, Int.ofNat 2681818980178,
    Int.ofNat 3786123696690, Int.negSucc 5192951895844, Int.ofNat 7289390947316, Int.negSucc 3307981004345, Int.negSucc 2349592457024, Int.ofNat 4214630639833, Int.negSucc 4686526348020, Int.ofNat 2443754948755,
    Int.negSucc 429226601517, Int.negSucc 1377970766768, Int.ofNat 2102659957033, Int.negSucc 2797606729743, Int.ofNat 6226813944384, Int.ofNat 1023933388608, Int.negSucc 8626713094340, Int.ofNat 3996358919396,
    Int.ofNat 4932599357522, Int.negSucc 1665259781484, Int.negSucc 899998287384, Int.negSucc 2269982786857, Int.negSucc 1779519003002, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3219395870697, Int.negSucc 6986655966464, Int.ofNat 6765935017115, Int.negSucc 7589101204092, Int.ofNat 7668025279465, Int.negSucc 8623961967656, Int.ofNat 8881750047777, Int.negSucc 9710577755044,
    Int.ofNat 9908438842636, Int.negSucc 10227201162752, Int.ofNat 10014238902210, Int.negSucc 9393969736201, Int.ofNat 8405764164429, Int.negSucc 6591356288303, Int.ofNat 4682256340254, Int.negSucc 1932261153120,
    Int.negSucc 528732455512, Int.ofNat 3200265269030, Int.negSucc 5229117382621, Int.ofNat 6322379922654, Int.negSucc 6757290380651, Int.ofNat 5340117889571, Int.negSucc 3817227291963, Int.ofNat 839052177912,
    Int.ofNat 1482030318479, Int.negSucc 3160123691864, Int.ofNat 4305708710514, Int.negSucc 2381637150323, Int.ofNat 1656811292393, Int.ofNat 2288005342110, Int.negSucc 3200362005909, Int.ofNat 4171398871678,
    Int.negSucc 3404989463728, Int.negSucc 781024495723, Int.ofNat 2082519574491, Int.negSucc 6038102696643, Int.ofNat 5131446240325, Int.negSucc 2551516490746, Int.ofNat 265166602604, Int.ofNat 4897929442351,
    Int.negSucc 4806933364775, Int.ofNat 4242088878292, Int.negSucc 1923035944113, Int.negSucc 1117375574172, Int.ofNat 2741562295523, Int.negSucc 2972606542250, Int.ofNat 2942130529949, Int.negSucc 3992894177016,
    Int.negSucc 43810347944, Int.ofNat 4392662745692, Int.negSucc 4789337157852, Int.ofNat 6103978753434, Int.ofNat 1944520708773, Int.negSucc 8518250076705, Int.ofNat 3549164148941, Int.ofNat 3740614753883,
    Int.negSucc 678188844034, Int.ofNat 560308777730, Int.negSucc 2899223997009, Int.negSucc 2426616822276, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3938304032641, Int.ofNat 8115976496116, Int.negSucc 7829618931865, Int.ofNat 7971910344776, Int.negSucc 7620739294903, Int.ofNat 7542596023965, Int.negSucc 7061244285153, Int.ofNat 6581627883271,
    Int.negSucc 5899407141124, Int.ofNat 4834245594042, Int.negSucc 3948265388083, Int.ofNat 2220442035065, Int.negSucc 1287462747900, Int.negSucc 924571885071, Int.ofNat 1541095390219, Int.negSucc 3702904453682,
    Int.ofNat 3548347201155, Int.negSucc 4870202516688, Int.ofNat 3760449049517, Int.negSucc 3604008048332, Int.ofNat 2081851294135, Int.negSucc 514881311126, Int.negSucc 120354716564, Int.ofNat 2128286678912,
    Int.negSucc 768217861807, Int.ofNat 1971627708240, Int.ofNat 756256715691, Int.negSucc 775394277382, Int.ofNat 2219877702540, Int.negSucc 2705140063188, Int.ofNat 761408236265, Int.negSucc 849482038159,
    Int.negSucc 2712723999758, Int.ofNat 2850406104278, Int.negSucc 3644885703235, Int.ofNat 3299446668982, Int.negSucc 471531280859, Int.negSucc 409684237816, Int.ofNat 2722337688971, Int.negSucc 3413134920478,
    Int.ofNat 3425892446711, Int.negSucc 2382713743086, Int.ofNat 1826937235550, Int.ofNat 1597864322178, Int.negSucc 4530824002780, Int.ofNat 4749116575931, Int.negSucc 6048648808451, Int.negSucc 200226109183,
    Int.ofNat 7604537752918, Int.negSucc 6101048270322, Int.ofNat 3987405119332, Int.ofNat 2883061901382, Int.negSucc 6529967047795, Int.ofNat 2856582453801, Int.ofNat 1271365720818, Int.ofNat 461257464462,
    Int.ofNat 2579789946890, Int.negSucc 3558487037566, Int.negSucc 3181564278095, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2134019913128, Int.negSucc 5452167287119, Int.ofNat 4030900522803, Int.negSucc 5009908704176, Int.ofNat 3303103814103, Int.negSucc 4082665822287, Int.ofNat 2059837145183, Int.negSucc 2630050128734,
    Int.ofNat 338482586355, Int.negSucc 699893100050, Int.negSucc 1660609572600, Int.ofNat 1469496646742, Int.negSucc 3494725196112, Int.ofNat 3395692365210, Int.negSucc 4518996606436, Int.ofNat 4447423329085,
    Int.negSucc 4149226814634, Int.ofNat 4152863089786, Int.negSucc 2326612196651, Int.ofNat 2612946135197, Int.ofNat 111682196102, Int.ofNat 668746715508, Int.ofNat 1670705102967, Int.negSucc 545810391284,
    Int.ofNat 1278739922297, Int.negSucc 523609690171, Int.negSucc 502889834732, Int.ofNat 94632748133, Int.negSucc 1608462953079, Int.ofNat 143500886835, Int.negSucc 465542741302, Int.negSucc 878582829462,
    Int.ofNat 2005304647605, Int.negSucc 2273109553698, Int.ofNat 2958509904134, Int.negSucc 2185988000352, Int.ofNat 527924214332, Int.ofNat 1420850758880, Int.negSucc 3568844454499, Int.ofNat 6118387831444,
    Int.negSucc 3957381851823, Int.ofNat 2693816373938, Int.ofNat 2379197128579, Int.negSucc 8199324520640, Int.ofNat 6433673235167, Int.negSucc 4896265001721, Int.negSucc 1728611403752, Int.ofNat 9508924535328,
    Int.negSucc 6168702556012, Int.ofNat 1384956302010, Int.ofNat 3276939328064, Int.negSucc 3459567244817, Int.ofNat 2304713190135, Int.negSucc 2100579302422, Int.ofNat 1554970112431, Int.ofNat 5011941789443,
    Int.negSucc 4197905407439, Int.negSucc 4011537568033, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 1005738766358, Int.negSucc 2686687745316, Int.ofNat 2278133147912, Int.negSucc 3118834939911, Int.ofNat 3041310644000, Int.negSucc 3898605055282, Int.ofNat 4174333110657, Int.negSucc 4833520791958,
    Int.ofNat 5422465910352, Int.negSucc 5599178551224, Int.ofNat 6377537855935, Int.negSucc 5761336267908, Int.ofNat 6524007285999, Int.negSucc 4902382960138, Int.ofNat 5417928385372, Int.negSucc 2877570169313,
    Int.ofNat 3002135040177, Int.negSucc 115148288065, Int.negSucc 83015177801, Int.ofNat 2289701100178, Int.negSucc 2502664731158, Int.ofNat 3000957912841, Int.negSucc 2851749910329, Int.ofNat 1427576630364,
    Int.negSucc 814261633409, Int.negSucc 1341561187451, Int.ofNat 1951764787310, Int.negSucc 2777759185931, Int.ofNat 2467548744311, Int.negSucc 932047877464, Int.negSucc 825257936873, Int.ofNat 2983232696737,
    Int.negSucc 5011840497146, Int.ofNat 4457841939738, Int.negSucc 3803562504281, Int.ofNat 193984426874, Int.ofNat 4304695457279, Int.negSucc 5812343175591, Int.ofNat 8933361871424, Int.negSucc 4299999231964,
    Int.negSucc 373920990679, Int.ofNat 4829041848026, Int.negSucc 10659694646735, Int.ofNat 6552269021931, Int.negSucc 1396725662264, Int.negSucc 3551486718448, Int.ofNat 8811846971950, Int.negSucc 5164406099119,
    Int.ofNat 73440951601, Int.ofNat 2837675355488, Int.negSucc 643914817005, Int.ofNat 2251537269413, Int.negSucc 5658624027353, Int.ofNat 2383672186268, Int.ofNat 7591696570092, Int.negSucc 4760232021653,
    Int.negSucc 4865056199530, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3278120158608, Int.ofNat 7508214139935, Int.negSucc 6492510416883, Int.ofNat 7386519483186, Int.negSucc 6247836896368, Int.ofNat 7024102076143, Int.negSucc 5674165116238, Int.ofNat 6210269614923,
    Int.negSucc 4574641325687, Int.ofNat 4715785047610, Int.negSucc 2801792793126, Int.ofNat 2433791621681, Int.negSucc 415052302491, Int.negSucc 419908175546, Int.ofNat 2146702619029, Int.negSucc 3135541854725,
    Int.ofNat 4010041669683, Int.negSucc 4562902212587, Int.ofNat 4128043148047, Int.negSucc 3617672805302, Int.ofNat 1967118747137, Int.negSucc 246622035298, Int.negSucc 1641777419351, Int.ofNat 3711705190229,
    Int.negSucc 4286321340343, Int.ofNat 4932792237195, Int.negSucc 3311265204946, Int.ofNat 1149481006650, Int.ofNat 1454144165688, Int.negSucc 5380391217381, Int.ofNat 5948886671379, Int.negSucc 7662380324475,
    Int.ofNat 4557784382246, Int.negSucc 757725284591, Int.negSucc 2909914079419, Int.ofNat 9076551338486, Int.negSucc 7814843345920, Int.ofNat 7860085251436, Int.negSucc 2143248674434, Int.negSucc 5146788383224,
    Int.ofNat 7087249732426, Int.negSucc 9701360584202, Int.ofNat 4945677829214, Int.ofNat 1739093596864, Int.negSucc 4499136319174, Int.ofNat 6176670863464, Int.negSucc 3902027422167, Int.ofNat 1017230312476,
    Int.ofNat 1745716173286, Int.ofNat 596214186522, Int.ofNat 2876882276966, Int.negSucc 8523006409941, Int.ofNat 2760063559618, Int.ofNat 9971906959459, Int.negSucc 5188978069479, Int.negSucc 5675898899451,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 78063974281, Int.ofNat 72239758436, Int.negSucc 396281404099, Int.ofNat 519076319992, Int.negSucc 1100265089178, Int.ofNat 1381756034172, Int.negSucc 2197108408709, Int.ofNat 2560221051986,
    Int.negSucc 3503178059002, Int.ofNat 3821899753386, Int.negSucc 4653387321597, Int.ofNat 4749013097585, Int.negSucc 5081847640635, Int.ofNat 4767220484195, Int.negSucc 4148876753680, Int.ofNat 3347039368403,
    Int.negSucc 1503020286290, Int.ofNat 418147230378, Int.ofNat 2367295678148, Int.negSucc 3151772014756, Int.ofNat 5740979152575, Int.negSucc 5457569133753, Int.ofNat 6095616293809, Int.negSucc 4415384474381,
    Int.ofNat 1871836083852, Int.ofNat 352278826927, Int.negSucc 5111662436931, Int.ofNat 5890070870767, Int.negSucc 9157386221015, Int.ofNat 7004782546365, Int.negSucc 4909062961794, Int.ofNat 1175917456607,
    Int.ofNat 5390035593687, Int.negSucc 6651356190541, Int.ofNat 10632877010133, Int.negSucc 7187364601441, Int.ofNat 3116332415632, Int.ofNat 1292396792369, Int.negSucc 7736010655550, Int.ofNat 7582680208963,
    Int.negSucc 6385144557161, Int.ofNat 2821536928237, Int.ofNat 2321786229459, Int.negSucc 4243850610674, Int.ofNat 3786137154171, Int.negSucc 3298681280112, Int.ofNat 3729192589475, Int.ofNat 597119970887,
    Int.negSucc 444164817929, Int.ofNat 4092592655863, Int.negSucc 9914048163282, Int.ofNat 2579049596228, Int.ofNat 11789025787053, Int.negSucc 5437625648724, Int.negSucc 6370906927956, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2338474576610, Int.negSucc 4439504380229, Int.ofNat 4655564692824, Int.negSucc 4304338094828, Int.ofNat 4543896308086, Int.negSucc 3936811783271, Int.ofNat 4203569364794, Int.negSucc 3159530831663,
    Int.ofNat 3427296961207, Int.negSucc 1767953571382, Int.ofNat 2003841995367, Int.ofNat 351812008871, Int.negSucc 146615171675, Int.ofNat 3029392339175, Int.negSucc 2770753206633, Int.ofNat 5598445558776,
    Int.negSucc 5102727767389, Int.ofNat 6847930807077, Int.negSucc 5916427149695, Int.ofNat 5420299570268, Int.negSucc 4065785942029, Int.ofNat 824261116607, Int.ofNat 463180215299, Int.negSucc 5330155396997,
    Int.ofNat 5601039551609, Int.negSucc 9135276979622, Int.ofNat 7630179525819, Int.negSucc 6688432872189, Int.ofNat 3915380156087, Int.ofNat 1593541341319, Int.negSucc 3527561527640, Int.ofNat 8934648349565,
    Int.negSucc 7961826523905, Int.ofNat 7591939090498, Int.negSucc 4266681565840, Int.negSucc 1221539036386, Int.ofNat 3764560220892, Int.negSucc 6845545321903, Int.ofNat 6538611215240, Int.negSucc 3902337194740,
    Int.ofNat 1562528974807, Int.ofNat 629510646891, Int.negSucc 3540397423010, Int.ofNat 3728953183834, Int.negSucc 3745468575258, Int.ofNat 6496244408614, Int.ofNat 116120815821, Int.negSucc 3504924165953,
    Int.ofNat 5556245544650, Int.negSucc 9407031228879, Int.ofNat 1848749929810, Int.ofNat 12742608185486, Int.negSucc 5477866942505, Int.negSucc 6880579482192, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1367088544528, Int.negSucc 859552983335, Int.ofNat 2917462664715, Int.negSucc 1224051627075, Int.ofNat 3453670255305, Int.negSucc 1945794848049, Int.ofNat 4285723003018, Int.negSucc 2979061051549,
    Int.ofNat 5267917891999, Int.negSucc 4181018526608, Int.ofNat 6106614293808, Int.negSucc 5243400773156, Int.ofNat 6326910155189, Int.negSucc 5662049596451, Int.ofNat 5340142839511, Int.negSucc 4827995395576,
    Int.ofNat 2700844035060, Int.negSucc 2326032002368, Int.negSucc 1430615542204, Int.ofNat 1575720506804, Int.negSucc 5825019079320, Int.ofNat 5513617242987, Int.negSucc 8234914540759, Int.ofNat 7244017643289,
    Int.negSucc 6525975663611, Int.ofNat 4953302089365, Int.negSucc 722810870211, Int.negSucc 768683126175, Int.ofNat 5712932474542, Int.negSucc 6136913041714, Int.ofNat 7771491071578, Int.negSucc 6580012849277,
    Int.ofNat 3742231181659, Int.negSucc 1393542770927, Int.negSucc 2262275348508, Int.ofNat 4519693995703, Int.negSucc 5044738333127, Int.ofNat 5524671722955, Int.negSucc 4279167649813, Int.ofNat 1400694720954,
    Int.negSucc 801422124312, Int.negSucc 3575494403885, Int.ofNat 6402314398692, Int.negSucc 4813024258249, Int.ofNat 7355479430393, Int.ofNat 782019945094, Int.negSucc 7444749226306, Int.ofNat 6787188767111,
    Int.negSucc 7080348474885, Int.ofNat 691469583634, Int.ofNat 12666436976372, Int.negSucc 5304868014768, Int.negSucc 7150406128552, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2456532725523, Int.ofNat 5137200851593, Int.negSucc 4938236300063, Int.ofNat 5050650873688, Int.negSucc 4979057819852, Int.ofNat 4807228791790, Int.negSucc 4929105581115, Int.ofNat 4271566834250,
    Int.negSucc 4609409385304, Int.ofNat 3265871486815, Int.negSucc 3787957625474, Int.ofNat 1630846088805, Int.negSucc 2247820560781, Int.negSucc 657150617013, Int.ofNat 72908173484, Int.negSucc 3325290655491,
    Int.ofNat 2885803052205, Int.negSucc 5681556237251, Int.ofNat 5404335245418, Int.negSucc 6695157534653, Int.ofNat 6445542506599, Int.negSucc 5445789621555, Int.ofNat 4975092665131, Int.negSucc 1882308501437,
    Int.ofNat 1012851153691, Int.ofNat 2624689068370, Int.negSucc 3717249389056, Int.ofNat 5724188857546, Int.negSucc 6326991212616, Int.ofNat 5664772152038, Int.negSucc 4755746873964, Int.ofNat 2649803688388,
    Int.ofNat 178085738098, Int.negSucc 1710771244135, Int.ofNat 4885166154191, Int.negSucc 5668839029195, Int.ofNat 5594061671555, Int.negSucc 6232474416461, Int.ofNat 1202547821402, Int.ofNat 626222673523,
    Int.negSucc 4949834246415, Int.ofNat 10115608218729, Int.negSucc 5492757864486, Int.ofNat 5234503321357, Int.ofNat 2569323330705, Int.negSucc 10725182355507, Int.ofNat 7338226084613, Int.negSucc 3496706233095,
    Int.negSucc 686288920699, Int.ofNat 11569700989770, Int.negSucc 4938213649784, Int.negSucc 7150406128552, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 503688225202, Int.negSucc 2447919703600, Int.ofNat 879698838827, Int.negSucc 2198298911760, Int.ofNat 488200210194, Int.negSucc 1663413218079, Int.negSucc 185322398689, Int.negSucc 787939587203,
    Int.negSucc 1146298260167, Int.ofNat 466479917751, Int.negSucc 2348872692008, Int.ofNat 2059609730903, Int.negSucc 3647127130884, Int.ofNat 3793279402104, Int.negSucc 4756575528697, Int.ofNat 5248546446947,
    Int.negSucc 5265074807123, Int.ofNat 5809119747433, Int.negSucc 4737216386868, Int.ofNat 4854894017560, Int.negSucc 2921417485313, Int.ofNat 2149907982451, Int.ofNat 11282141305, Int.negSucc 1717097029802,
    Int.ofNat 3335186714285, Int.negSucc 5185224952424, Int.ofNat 5838146607085, Int.negSucc 6244384407384, Int.ofNat 6062867136463, Int.negSucc 3662154792570, Int.ofNat 2819463510475, Int.ofNat 1670467510789,
    Int.negSucc 3490214591607, Int.ofNat 6331970879780, Int.negSucc 8830610871333, Int.ofNat 6006272437714, Int.negSucc 6295974417750, Int.negSucc 442389535438, Int.ofNat 5268654053424, Int.negSucc 7098726938631,
    Int.ofNat 12176970448766, Int.negSucc 4815916675786, Int.ofNat 576253720390, Int.ofNat 4936397724160, Int.negSucc 12061034570573, Int.ofNat 6952537536311, Int.ofNat 476652473011, Int.negSucc 2045271122435,
    Int.ofNat 9635192483743, Int.negSucc 4418280540251, Int.negSucc 6880579482192, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5258020346999, Int.negSucc 10898913423068, Int.ofNat 10719000457929, Int.negSucc 11196226535949, Int.ofNat 11282270517952, Int.negSucc 11695751273036, Int.ofNat 12055424605815, Int.negSucc 12189693868588,
    Int.ofNat 12748043573305, Int.negSucc 12333808204117, Int.ofNat 12893278278161, Int.negSucc 11643901532787, Int.ofNat 11853067942358, Int.negSucc 9556660973338, Int.ofNat 8933842283014, Int.negSucc 5608121481056,
    Int.ofNat 3687932771961, Int.ofNat 240344672252, Int.negSucc 3583246789018, Int.ofNat 7185355248021, Int.negSucc 11283890842179, Int.ofNat 13289543190236, Int.negSucc 16377960503980, Int.ofNat 15699738053128,
    Int.negSucc 15291526804040, Int.ofNat 11780026461721, Int.negSucc 6235425956057, Int.ofNat 1199498651158, Int.ofNat 7862819183731, Int.negSucc 11912175777265, Int.ofNat 18470625515359, Int.negSucc 18956144147383,
    Int.ofNat 15953371853803, Int.negSucc 11800917318077, Int.negSucc 706805463376, Int.ofNat 7535089364821, Int.negSucc 17490630428453, Int.ofNat 21424862464932, Int.negSucc 15369446076507, Int.ofNat 10807039958311,
    Int.ofNat 5104003055640, Int.negSucc 14664335725323, Int.ofNat 17150322563522, Int.negSucc 17424086036472, Int.ofNat 4615825549854, Int.ofNat 7558439681216, Int.negSucc 8702311255578, Int.ofNat 12040063479684,
    Int.negSucc 3798962012471, Int.negSucc 6370906927956, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r2_e0_M : List (List Int) := c2_HH_4_r2_e0_p0 ++ c2_HH_4_r2_e0_p1 ++ c2_HH_4_r2_e0_p2 ++ c2_HH_4_r2_e0_p3 ++ c2_HH_4_r2_e0_p4 ++ c2_HH_4_r2_e0_p5 ++ c2_HH_4_r2_e0_p6
private def c2_HH_4_r2_e0 : List (List Int) × Nat := (c2_HH_4_r2_e0_M, 106275154571425008)
private def c2_HH_4_r2 : List (List (List Int) × Nat) := [c2_HH_4_r2_e0]

private def c2_HH_4_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 1880406259795567543, Int.negSucc 3519283329643154576, Int.ofNat 2865143824176031416, Int.negSucc 1981623104639081660, Int.ofNat 1093892844245564964, Int.negSucc 388645605884622499, Int.negSucc 40846858657276381, Int.ofNat 204763776474228462,
    Int.negSucc 185713944597219064, Int.ofNat 88375646438130321, Int.ofNat 4415177570656687, Int.negSucc 52594756627823073, Int.ofNat 55253742378501866, Int.negSucc 32578733814878188, Int.ofNat 6708359256228169, Int.ofNat 9479437604118203,
    Int.negSucc 13927843767430338, Int.ofNat 10974989236163895, Int.negSucc 5981909479258613, Int.ofNat 2203913751544910, Int.negSucc 397075495500579, Int.negSucc 74640599563102, Int.ofNat 45685969768812, Int.ofNat 18930345958403,
    Int.negSucc 18252169114056, Int.negSucc 2751431751589, Int.ofNat 8378223172680, Int.negSucc 1608214311223, Int.negSucc 2766408277867, Int.ofNat 1609698923317, Int.ofNat 1067942979773, Int.negSucc 1149641044971,
    Int.negSucc 128429553649, Int.ofNat 865423360815, Int.negSucc 597632174637, Int.negSucc 197077438767, Int.ofNat 214111701447, Int.negSucc 331921160788, Int.ofNat 61508358611, Int.negSucc 116934247116,
    Int.negSucc 5010541862, Int.ofNat 309020735618, Int.negSucc 124248478547, Int.ofNat 170449978231, Int.ofNat 343665614426, Int.negSucc 248316851094, Int.negSucc 24254177879, Int.ofNat 128281205963,
    Int.negSucc 462442940861, Int.negSucc 179267537816, Int.ofNat 232590663049, Int.negSucc 148456177954, Int.ofNat 55894916531, Int.ofNat 507406256020, Int.ofNat 122263860855, Int.negSucc 260130539728,
    Int.negSucc 62814779723, Int.negSucc 36738907624, Int.negSucc 398826435146, Int.negSucc 229807737185, Int.ofNat 465010959560, Int.ofNat 523098442634, Int.negSucc 43471560642, Int.negSucc 364964510842,
    Int.negSucc 255726162534, Int.ofNat 42722381555, Int.ofNat 173626529552, Int.ofNat 20812459733, Int.negSucc 93401398059, Int.negSucc 71301526830, Int.negSucc 14739924756, Int.ofNat 55310071535,
    Int.ofNat 71123553658, Int.ofNat 53405217581, Int.ofNat 34727617580, Int.ofNat 14920720944, Int.ofNat 6877267094, Int.ofNat 1944347938, Int.ofNat 688490407, Int.ofNat 117628914
],
  [
    Int.negSucc 3035377697507701956, Int.ofNat 5658145079496261262, Int.negSucc 4544352127700583401, Int.ofNat 3051042320899119373, Int.negSucc 1570724603084978437, Int.ofNat 423741158990981964, Int.ofNat 237732906940714891, Int.negSucc 444334587053965984,
    Int.ofNat 350952009703473958, Int.negSucc 145203205886950037, Int.negSucc 30247502816809354, Int.ofNat 112396133686682035, Int.negSucc 108150159672562597, Int.ofNat 59584084765687167, Int.negSucc 8881677490070897, Int.negSucc 21060437410150716,
    Int.ofNat 28019506218351656, Int.negSucc 21257274851689105, Int.ofNat 11231550815538249, Int.negSucc 3963312418944163, Int.ofNat 619759136458097, Int.ofNat 182944595350428, Int.negSucc 86521831953802, Int.negSucc 40852736925968,
    Int.ofNat 34381779163525, Int.ofNat 7686502559234, Int.negSucc 16204890110749, Int.ofNat 2093403399132, Int.ofNat 7224291300567, Int.negSucc 3860204641768, Int.negSucc 1258744059611, Int.ofNat 2381186899605,
    Int.negSucc 312504222612, Int.negSucc 699441324131, Int.negSucc 198157526847, Int.ofNat 532771530599, Int.negSucc 472076810157, Int.negSucc 825490036604, Int.ofNat 691807653661, Int.negSucc 336083145179,
    Int.negSucc 376846824912, Int.ofNat 871801592716, Int.negSucc 140577577378, Int.ofNat 159646926496, Int.ofNat 705082833409, Int.negSucc 410683062446, Int.negSucc 62165424935, Int.ofNat 118298273121,
    Int.negSucc 804742750377, Int.negSucc 303965909746, Int.ofNat 325408604996, Int.negSucc 205676083783, Int.ofNat 100123552526, Int.ofNat 980119828756, Int.ofNat 288409883266, Int.negSucc 553325099348,
    Int.negSucc 84701414766, Int.negSucc 143081129519, Int.negSucc 789552659169, Int.negSucc 334530707862, Int.ofNat 789926260004, Int.ofNat 1053945514673, Int.ofNat 38843371668, Int.negSucc 863225102447,
    Int.negSucc 495790696569, Int.ofNat 174464542884, Int.ofNat 260033677324, Int.ofNat 65758057459, Int.negSucc 159779053973, Int.negSucc 184155158741, Int.negSucc 867016070, Int.ofNat 103619031623,
    Int.ofNat 137481077654, Int.ofNat 114689333234, Int.ofNat 62570425041, Int.ofNat 33652919122, Int.ofNat 11695334531, Int.ofNat 4681153487, Int.ofNat 1058722176, Int.ofNat 331093923
],
  [
    Int.ofNat 1211901973948143693, Int.negSucc 2194422733826460789, Int.ofNat 1585524664750848027, Int.negSucc 799993872914115709, Int.ofNat 77646358159831643, Int.ofNat 399987673402168871, Int.negSucc 568855426782485733, Int.ofNat 483266464006371711,
    Int.negSucc 267548011393659606, Int.ofNat 49789374056669740, Int.ofNat 88544303669230469, Int.negSucc 128597008103573133, Int.ofNat 98369472801347107, Int.negSucc 42416872967484776, Int.negSucc 4112237715377129, Int.ofNat 26630526772513883,
    Int.negSucc 28067236169058686, Int.ofNat 19040109096917774, Int.negSucc 9067703634365679, Int.ofNat 2702919538580538, Int.negSucc 151669854460898, Int.negSucc 258713811857756, Int.ofNat 62520277919634, Int.ofNat 53933887568999,
    Int.negSucc 30652586795180, Int.negSucc 11680228428059, Int.ofNat 16238268145324, Int.negSucc 655405447492, Int.negSucc 6187925218267, Int.ofNat 2369922907474, Int.ofNat 2735934726858, Int.negSucc 2161049033787,
    Int.negSucc 575339896645, Int.ofNat 1766213346889, Int.negSucc 1060281193138, Int.negSucc 456192772356, Int.ofNat 360255744829, Int.negSucc 592680818514, Int.ofNat 137459873945, Int.negSucc 285260062341,
    Int.ofNat 29075404033, Int.ofNat 635383285101, Int.negSucc 275810476562, Int.ofNat 358469552640, Int.ofNat 680441994325, Int.negSucc 514381634012, Int.negSucc 41882995824, Int.ofNat 243609707141,
    Int.negSucc 929665691684, Int.negSucc 340775167409, Int.ofNat 467880464743, Int.negSucc 298817818887, Int.ofNat 132171889931, Int.ofNat 1019413168132, Int.ofNat 216160753845, Int.negSucc 527098630637,
    Int.negSucc 118956261671, Int.negSucc 86419555211, Int.negSucc 797597034043, Int.negSucc 435356439644, Int.ofNat 951207587211, Int.ofNat 1038242774838, Int.negSucc 120140142693, Int.negSucc 740163290457,
    Int.negSucc 491764739039, Int.ofNat 95490045627, Int.ofNat 344622860208, Int.ofNat 37064179059, Int.negSucc 191443949931, Int.negSucc 140276950339, Int.negSucc 24875204026, Int.ofNat 112098582939,
    Int.ofNat 142607528304, Int.ofNat 105755237449, Int.ofNat 68305183336, Int.ofNat 29227448822, Int.ofNat 13333602803, Int.ofNat 3773167677, Int.ofNat 1312279775, Int.ofNat 225966414
],
  [
    Int.ofNat 848313577271669119, Int.negSucc 1700836695399905178, Int.ofNat 1692054147269149026, Int.negSucc 1620088322055944621, Int.ofNat 1439400886983533282, Int.negSucc 1141438797145822331, Int.ofNat 766534011710749282, Int.negSucc 388941748659526715,
    Int.ofNat 84518223171557196, Int.ofNat 100456151286937557, Int.negSucc 163477365992799309, Int.ofNat 138483220116095377, Int.negSucc 74467113932883882, Int.ofNat 13193864599556129, Int.ofNat 23443150110619426, Int.negSucc 33523088665164502,
    Int.ofNat 26807851538375396, Int.negSucc 14994546793686206, Int.ofNat 5612570564997163, Int.negSucc 850609647081494, Int.negSucc 466967002647906, Int.ofNat 322975798422056, Int.negSucc 15036393141253, Int.negSucc 69078914932265,
    Int.ofNat 20328263230959, Int.ofNat 19490770076975, Int.negSucc 14414616951416, Int.negSucc 2959419038440, Int.ofNat 8203542286845, Int.negSucc 2087571777250, Int.negSucc 2311890021048, Int.ofNat 1922507912141,
    Int.ofNat 374157414920, Int.negSucc 778893521797, Int.negSucc 529235340564, Int.ofNat 716569734391, Int.negSucc 415483155937, Int.negSucc 914716069738, Int.ofNat 701634556635, Int.negSucc 293028843988,
    Int.negSucc 346895061612, Int.ofNat 832151055882, Int.negSucc 133043610228, Int.ofNat 208792618986, Int.ofNat 652459487029, Int.negSucc 441090129964, Int.negSucc 19356566969, Int.ofNat 74583997320,
    Int.negSucc 836486995075, Int.negSucc 236161767576, Int.ofNat 325226907263, Int.negSucc 223518184028, Int.ofNat 155793283371, Int.ofNat 980273259301, Int.ofNat 230859528977, Int.negSucc 564766658105,
    Int.negSucc 67766904930, Int.negSucc 165857324943, Int.negSucc 807656954957, Int.negSucc 269867473713, Int.ofNat 842420552638, Int.ofNat 1009210392485, Int.negSucc 14011513308, Int.negSucc 870687243023,
    Int.negSucc 476307032469, Int.ofNat 203021764948, Int.ofNat 260008155014, Int.ofNat 46315806368, Int.negSucc 162961773515, Int.negSucc 179239142675, Int.ofNat 5344432727, Int.ofNat 109217326924,
    Int.ofNat 136856350604, Int.ofNat 112691009921, Int.ofNat 60617998948, Int.ofNat 32068048968, Int.ofNat 11111491660, Int.ofNat 4328318452, Int.ofNat 986992398, Int.ofNat 292867936
],
  [
    Int.negSucc 2245235375430041834, Int.ofNat 4307987728827509437, Int.negSucc 3792170433074790743, Int.ofNat 3031639654129788498, Int.negSucc 2153834220419486641, Int.ofNat 1297573772332282491, Int.negSucc 582112034127622573, Int.ofNat 81194234359369269,
    Int.ofNat 189400088867776544, Int.negSucc 266524432183277405, Int.ofNat 219146356160859266, Int.negSucc 121423532953733897, Int.ofNat 30104986484162672, Int.ofNat 26216373787668492, Int.negSucc 44852809124559157, Int.ofNat 38393431844683824,
    Int.negSucc 22697847125937609, Int.ofNat 8907875664866644, Int.negSucc 1213247882264502, Int.negSucc 1220420943317683, Int.ofNat 1021691706223902, Int.negSucc 302463463957615, Int.negSucc 66036576983393, Int.ofNat 84259446478516,
    Int.negSucc 4571378194285, Int.negSucc 27167722577361, Int.ofNat 11418151390565, Int.ofNat 6917655641543, Int.negSucc 6934579154554, Int.negSucc 545395104852, Int.ofNat 4172725582172, Int.negSucc 1462598590828,
    Int.negSucc 1476949764025, Int.ofNat 1721468201572, Int.negSucc 618631411612, Int.negSucc 586403956819, Int.ofNat 118616777757, Int.negSucc 388706812963, Int.ofNat 201163751476, Int.negSucc 438634951812,
    Int.ofNat 134657714405, Int.ofNat 688461137179, Int.negSucc 349305097998, Int.ofNat 404632345265, Int.ofNat 654147563831, Int.negSucc 559743215518, Int.negSucc 23372552697, Int.ofNat 198891974256,
    Int.negSucc 935991612282, Int.negSucc 285224171503, Int.ofNat 469912796129, Int.negSucc 300847151393, Int.ofNat 194452096786, Int.ofNat 1026509810159, Int.ofNat 130624599460, Int.negSucc 543468394628,
    Int.negSucc 99527978505, Int.negSucc 127471447024, Int.negSucc 792682005143, Int.negSucc 358509255969, Int.ofNat 1008545139232, Int.ofNat 1009255339752, Int.negSucc 217252944930, Int.negSucc 767952049451,
    Int.negSucc 431084506765, Int.ofNat 125112028935, Int.ofNat 334265811293, Int.ofNat 23253496951, Int.negSucc 204137126352, Int.negSucc 133022045087, Int.negSucc 10998061229, Int.ofNat 116268321494,
    Int.ofNat 143337135722, Int.ofNat 102558276493, Int.ofNat 64865452235, Int.ofNat 27439017514, Int.ofNat 12122535106, Int.ofNat 3443933621, Int.ofNat 1131586435, Int.ofNat 200049436
],
  [
    Int.ofNat 2498323178747416396, Int.negSucc 4720891583675789209, Int.ofNat 3959627431694446008, Int.negSucc 2889597001531419155, Int.ofNat 1742623875771030203, Int.negSucc 736449459893185483, Int.ofNat 16973353573890309, Int.ofNat 369348914972991644,
    Int.negSucc 467404568692417057, Int.ofNat 378185530653184768, Int.negSucc 213923555103824788, Int.ofNat 61565531851378676, Int.ofNat 34432440940461672, Int.negSucc 69206185998412719, Int.ofNat 61858820359489697, Int.negSucc 37452379547426464,
    Int.ofNat 14540293922996237, Int.negSucc 1036876051540426, Int.negSucc 3483752339754691, Int.ofNat 3020921508877353, Int.negSucc 1293480648942334, Int.ofNat 150783536377954, Int.ofNat 165770694737775, Int.negSucc 82967286594392,
    Int.negSucc 21586131839139, Int.ofNat 35396739728657, Int.negSucc 4766557394208, Int.negSucc 12255714729293, Int.ofNat 7679783394219, Int.ofNat 2017596547760, Int.negSucc 3634209478065, Int.ofNat 486112893084,
    Int.ofNat 1604440128992, Int.negSucc 658851217356, Int.negSucc 1222309659725, Int.ofNat 958602213600, Int.negSucc 237013241338, Int.negSucc 1047150337620, Int.ofNat 664081567453, Int.negSucc 201951119180,
    Int.negSucc 255331365867, Int.ofNat 730485126750, Int.negSucc 123021865777, Int.ofNat 315845396213, Int.ofNat 539625660664, Int.negSucc 500867052695, Int.ofNat 67013950847, Int.negSucc 12556911370,
    Int.negSucc 893537579865, Int.negSucc 100836235998, Int.ofNat 322138021228, Int.negSucc 255139258276, Int.ofNat 267443224487, Int.ofNat 969987843776, Int.ofNat 113803630422, Int.negSucc 580178998798,
    Int.negSucc 35805841589, Int.negSucc 211569472310, Int.negSucc 836075593207, Int.negSucc 138133458454, Int.ofNat 941699312467, Int.ofNat 909642834904, Int.negSucc 120863746829, Int.negSucc 874545291132,
    Int.negSucc 433663227121, Int.ofNat 254928734952, Int.ofNat 257899983064, Int.ofNat 7321196755, Int.negSucc 168393414863, Int.negSucc 167620022737, Int.ofNat 17515358102, Int.ofNat 119620825277,
    Int.ofNat 135271147922, Int.ofNat 108424476072, Int.ofNat 56803105498, Int.ofNat 29020112273, Int.ofNat 10013942510, Int.ofNat 3680880536, Int.ofNat 856271355, Int.ofNat 225998837
],
  [
    Int.negSucc 1733202781190949166, Int.ofNat 3200830015656951533, Int.negSucc 2480382083113558971, Int.ofNat 1505477434413735525, Int.negSucc 527885308097762560, Int.negSucc 235162879781803788, Int.ofNat 665057229888956917, Int.negSucc 761629452789098639,
    Int.ofNat 617555842538403139, Int.negSucc 365351046726102196, Int.ofNat 123150815759664142, Int.ofNat 39404325059676347, Int.negSucc 107270450628727983, Int.ofNat 103976800515483698, Int.negSucc 67050335596503462, Int.ofNat 27826304552072712,
    Int.negSucc 2303017483316906, Int.negSucc 7619823303484210, Int.ofNat 7547624774595891, Int.negSucc 4047402156627091, Int.ofNat 1124857582672521, Int.ofNat 131267998679761, Int.negSucc 257858946977225, Int.ofNat 57289324093069,
    Int.ofNat 53005627324591, Int.negSucc 37118250812077, Int.negSucc 5293700170142, Int.ofNat 16940612558144, Int.negSucc 4151866139673, Int.negSucc 5842358016881, Int.ofNat 5097027959656, Int.ofNat 440985834801,
    Int.negSucc 2623406987016, Int.ofNat 1165500331221, Int.ofNat 156240087269, Int.negSucc 596335776645, Int.negSucc 377670466723, Int.negSucc 103456064706, Int.ofNat 368227553660, Int.negSucc 676276669213,
    Int.ofNat 267491662225, Int.ofNat 774077519075, Int.negSucc 438834574806, Int.ofNat 460050338831, Int.ofNat 589858631656, Int.negSucc 608149195198, Int.ofNat 3425764643, Int.ofNat 105157002883,
    Int.negSucc 920233202180, Int.negSucc 185615686105, Int.ofNat 453547940696, Int.negSucc 291864329665, Int.ofNat 300741261381, Int.ofNat 1015789186885, Int.negSucc 11781273648, Int.negSucc 556930864225,
    Int.negSucc 69709613244, Int.negSucc 202480011755, Int.negSucc 768616769371, Int.negSucc 217864781953, Int.ofNat 1082432238525, Int.ofNat 944023346378, Int.negSucc 369057984374, Int.negSucc 804066883362,
    Int.negSucc 325977743493, Int.ofNat 172365523783, Int.ofNat 309234273772, Int.negSucc 35015830, Int.negSucc 221035984168, Int.negSucc 120077834110, Int.ofNat 12135530364, Int.ofNat 122337222153,
    Int.ofNat 143418057428, Int.ofNat 97150518493, Int.ofNat 59196778662, Int.ofNat 24634104483, Int.ofNat 10272444229, Int.ofNat 2949567992, Int.ofNat 871782570, Int.ofNat 162772531
],
  [
    Int.ofNat 521305984261182196, Int.negSucc 859645218828402913, Int.ofNat 376694211670698313, Int.ofNat 236386285323604369, Int.negSucc 776298044754654004, Int.ofNat 1085886327644596150, Int.negSucc 1107207995707081755, Int.ofNat 887883830618730137,
    Int.negSucc 544398409217825202, Int.ofNat 205133130407475792, Int.ofNat 38752746026692879, Int.negSucc 155582769847631480, Int.ofNat 165884582785976152, Int.negSucc 116870741733790715, Int.ofNat 55053614978581724, Int.negSucc 9288110851726549,
    Int.negSucc 12258340782459108, Int.ofNat 15306017667068420, Int.negSucc 9953617314966698, Int.ofNat 3942729902175489, Int.negSucc 508139565533434, Int.negSucc 465900799251220, Int.ofNat 291554245913597, Int.ofNat 6029997260838,
    Int.negSucc 86971342318175, Int.ofNat 31714588176037, Int.ofNat 19168456695721, Int.negSucc 20138738261932, Int.ofNat 1240372203732, Int.ofNat 7986500397933, Int.negSucc 3296596110780, Int.negSucc 2484840764754,
    Int.ofNat 2766264384270, Int.ofNat 144102421635, Int.negSucc 2169623483056, Int.ofNat 974357227585, Int.ofNat 132250330329, Int.negSucc 1093869589179, Int.ofNat 480466519011, Int.negSucc 76688965197,
    Int.negSucc 41109706143, Int.ofNat 537184704394, Int.negSucc 125319750489, Int.ofNat 489530717786, Int.ofNat 359727171615, Int.negSucc 585693893200, Int.ofNat 191223980286, Int.negSucc 138137235542,
    Int.negSucc 959056950830, Int.ofNat 95048552165, Int.ofNat 311283824781, Int.negSucc 289385333773, Int.ofNat 431424887278, Int.ofNat 927836464758, Int.negSucc 62488787729, Int.negSucc 584969915842,
    Int.ofNat 5011401599, Int.negSucc 278550891777, Int.negSucc 856933058910, Int.ofNat 61365163767, Int.ofNat 1073217581037, Int.ofNat 738634110286, Int.negSucc 281532644681, Int.negSucc 853504048253,
    Int.negSucc 361380569230, Int.ofNat 318640424129, Int.ofNat 249640097403, Int.negSucc 50242012809, Int.negSucc 174142565958, Int.negSucc 146131832358, Int.ofNat 35037034878, Int.ofNat 133129401361,
    Int.ofNat 132119499515, Int.ofNat 101456602276, Int.ofNat 51319990513, Int.ofNat 24763332063, Int.ofNat 8533129671, Int.ofNat 2844917382, Int.ofNat 688804770, Int.ofNat 146601497
]
]

private def c2_HH_4_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 489676270689993626, Int.negSucc 1057641007662066596, Int.ofNat 1248295700410177834, Int.negSucc 1440990577882566832, Int.ofNat 1514236304325481065, Int.negSucc 1394012050856750345, Int.ofNat 1086513105629361922, Int.negSucc 670882974840368056,
    Int.ofNat 259472986641929715, Int.ofNat 51388476637656742, Int.negSucc 215720519682050071, Int.ofNat 244275205134350646, Int.negSucc 186009375625095556, Int.ofNat 98906958766397631, Int.negSucc 25965946841348461, Int.negSucc 14655234511786795,
    Int.ofNat 25715766526674386, Int.negSucc 19980893549769335, Int.ofNat 9959478839538017, Int.negSucc 2682369179617371, Int.negSucc 379268242480349, Int.ofNat 723379374467390, Int.negSucc 228844634554728, Int.negSucc 95789778646730,
    Int.ofNat 107284123336788, Int.negSucc 11131229073956, Int.negSucc 34787648669789, Int.ofNat 19723061802503, Int.ofNat 6254939922378, Int.negSucc 11468202419449, Int.ofNat 3014280924268, Int.ofNat 3731317209642,
    Int.negSucc 3014790055631, Int.negSucc 412873537079, Int.ofNat 1039814437315, Int.negSucc 162221140998, Int.negSucc 1138084482125, Int.ofNat 119350203376, Int.ofNat 690614759190, Int.negSucc 921443675976,
    Int.ofNat 357339009955, Int.ofNat 864809367286, Int.negSucc 482997828047, Int.ofNat 496221794216, Int.ofNat 452875426203, Int.negSucc 618437685041, Int.ofNat 34584958067, Int.negSucc 63316764073,
    Int.negSucc 846138355033, Int.negSucc 33916149386, Int.ofNat 392267851038, Int.negSucc 253753644297, Int.ofNat 449760405726, Int.ofNat 953904300333, Int.negSucc 205230546243, Int.negSucc 547587950515,
    Int.negSucc 35105312597, Int.negSucc 317780898686, Int.negSucc 702200603783, Int.ofNat 1220496826, Int.ofNat 1138040506852, Int.ofNat 818385301811, Int.negSucc 554801286797, Int.negSucc 831828478496,
    Int.negSucc 175458560528, Int.ofNat 232718841058, Int.ofNat 259720489833, Int.negSucc 32645128602, Int.negSucc 235394666127, Int.negSucc 100416830585, Int.ofNat 43844784318, Int.ofNat 129012763708,
    Int.ofNat 141301429294, Int.ofNat 89495070838, Int.ofNat 51488971595, Int.ofNat 21065330575, Int.ofNat 8019441280, Int.ofNat 2360103776, Int.ofNat 583858073, Int.ofNat 121118492
],
  [
    Int.negSucc 914177584401317848, Int.ofNat 1823807694652333964, Int.negSucc 1788962125389267702, Int.ofNat 1674691596515111784, Int.negSucc 1438467907888322865, Int.ofNat 1077741799923614947, Int.negSucc 641972754448779339, Int.ofNat 216208273819806620,
    Int.ofNat 114176804432985360, Int.negSucc 298032462450584213, Int.ofNat 334792596962367243, Int.negSucc 266799893825188481, Int.ofNat 154953337063299346, Int.negSucc 52154357507061780, Int.negSucc 12928199077378622, Int.ofNat 37277673928530333,
    Int.negSucc 34050009806767466, Int.ofNat 20138955655749260, Int.negSucc 7503971783130487, Int.ofNat 663178122978100, Int.ofNat 1205983898529565, Int.negSucc 765060968371575, Int.ofNat 56133678993157, Int.ofNat 191891938767291,
    Int.negSucc 103081734511783, Int.negSucc 19944719721116, Int.ofNat 47376584397688, Int.negSucc 13224343418232, Int.negSucc 13165360502547, Int.ofNat 11667939942913, Int.ofNat 1251738580797, Int.negSucc 6352090715362,
    Int.ofNat 2485020652818, Int.ofNat 1930843357589, Int.negSucc 2840333115441, Int.ofNat 374818380663, Int.ofNat 618352712364, Int.negSucc 815389632831, Int.ofNat 72182966896, Int.ofNat 11325757102,
    Int.ofNat 363030931298, Int.ofNat 249665251106, Int.negSucc 166947260992, Int.ofNat 716920676842, Int.ofNat 122090309358, Int.negSucc 681530589161, Int.ofNat 327052357182, Int.negSucc 285156987833,
    Int.negSucc 998490959260, Int.ofNat 326363311533, Int.ofNat 286861099042, Int.negSucc 303216031549, Int.ofNat 631872133181, Int.ofNat 822581717013, Int.negSucc 287377821453, Int.negSucc 559110497938,
    Int.ofNat 40170986859, Int.negSucc 359311836140, Int.negSucc 838685278069, Int.ofNat 319281136435, Int.ofNat 1207910928110, Int.ofNat 481254490965, Int.negSucc 489414390226, Int.negSucc 779155199324,
    Int.negSucc 252309241098, Int.ofNat 374944575362, Int.ofNat 229433118484, Int.negSucc 122090592333, Int.negSucc 177214534515, Int.negSucc 111180768360, Int.ofNat 56762548796, Int.ofNat 147011670970,
    Int.ofNat 126657016117, Int.ofNat 91398225639, Int.ofNat 44486888341, Int.ofNat 19692813467, Int.ofNat 6840638814, Int.ofNat 1954041361, Int.ofNat 510822051, Int.ofNat 72206924
],
  [
    Int.ofNat 754586309374705044, Int.negSucc 1464561373797789464, Int.ofNat 1326648051012282130, Int.negSucc 1090453754935217250, Int.ofNat 766244098275586686, Int.negSucc 391689694431248891, Int.ofNat 29039242883824964, Int.ofNat 253966118516501398,
    Int.negSucc 409915627303597690, Int.ofNat 430087778498601226, Int.negSucc 345507092044642971, Int.ofNat 210909184512635159, Int.negSucc 81004993351952425, Int.negSucc 8771837761912074, Int.ofNat 49114793029514038, Int.negSucc 51184093539892245,
    Int.ofNat 34465760801377212, Int.negSucc 15686398219249280, Int.ofNat 3417160822332480, Int.ofNat 1372357717604858, Int.negSucc 1615499258288521, Int.ofNat 525133022640852, Int.ofNat 180909795983430, Int.negSucc 248575756231826,
    Int.ofNat 59821318118951, Int.ofNat 60931310225144, Int.negSucc 52104091788523, Int.ofNat 1026395519648, Int.ofNat 21752957773579, Int.negSucc 10960456521439, Int.negSucc 3994176073279, Int.ofNat 6634996962215,
    Int.negSucc 1051671152227, Int.negSucc 2953290419457, Int.ofNat 1304474569797, Int.ofNat 989933872837, Int.negSucc 1900050217613, Int.ofNat 39226929042, Int.ofNat 1124729804565, Int.negSucc 994700721369,
    Int.ofNat 325377528584, Int.ofNat 879593703771, Int.negSucc 391550287881, Int.ofNat 488401334771, Int.ofNat 195350265395, Int.negSucc 542121273496, Int.ofNat 69399678129, Int.negSucc 329499061913,
    Int.negSucc 675016694594, Int.ofNat 174001010133, Int.ofNat 259997458872, Int.negSucc 164382589184, Int.ofNat 628382065554, Int.ofNat 799207421473, Int.negSucc 430848325583, Int.negSucc 492240737171,
    Int.negSucc 5860683914, Int.negSucc 473129247088, Int.negSucc 564949427824, Int.ofNat 308518928161, Int.ofNat 1125678612783, Int.ofNat 603254335249, Int.negSucc 736525885849, Int.negSucc 826392397660,
    Int.ofNat 12233064210, Int.ofNat 297394335184, Int.ofNat 176474446561, Int.negSucc 73218677761, Int.negSucc 237694810426, Int.negSucc 73129532464, Int.ofNat 81946864020, Int.ofNat 134583186889,
    Int.ofNat 135197825146, Int.ofNat 79685112110, Int.ofNat 42159069664, Int.ofNat 17059193072, Int.ofNat 5655033338, Int.ofNat 1752963562, Int.ofNat 319645390, Int.ofNat 81802663
],
  [
    Int.negSucc 291811378146540424, Int.ofNat 538102162986593254, Int.negSucc 406186964796113540, Int.ofNat 203991526869065137, Int.ofNat 37225871364490829, Int.negSucc 272038992860492651, Int.ofNat 450492063895888712, Int.negSucc 534256119680995919,
    Int.ofNat 511491964583509197, Int.negSucc 401907294524466812, Int.ofNat 248468770840714054, Int.negSucc 99723963528286374, Int.negSucc 8328291416094282, Int.ofNat 62314082180533107, Int.negSucc 70228836239172906, Int.ofNat 51798943600328061,
    Int.negSucc 26964697684918790, Int.ofNat 8246442938147074, Int.ofNat 807240403143173, Int.negSucc 2637844323378371, Int.ofNat 1404945695567664, Int.negSucc 63876624130742, Int.negSucc 392492265658116, Int.ofNat 231386761372006,
    Int.ofNat 15626256669362, Int.negSucc 93107777328475, Int.ofNat 41416448618830, Int.ofNat 17623877900964, Int.negSucc 26260417838133, Int.ofNat 5371170608742, Int.ofNat 9906520346812, Int.negSucc 7893389477364,
    Int.negSucc 703338519798, Int.ofNat 3965647294397, Int.negSucc 2195367736164, Int.negSucc 993916234289, Int.ofNat 825333989805, Int.ofNat 45901811238, Int.negSucc 487181579401, Int.negSucc 81214410852,
    Int.ofNat 958091278384, Int.negSucc 60875951706, Int.negSucc 271848911947, Int.ofNat 928652918818, Int.negSucc 132279048447, Int.negSucc 752197224647, Int.ofNat 412016618381, Int.negSucc 418824192791,
    Int.negSucc 952307136627, Int.ofNat 538200685780, Int.ofNat 243954404465, Int.negSucc 259012205356, Int.ofNat 830286475386, Int.ofNat 618683615881, Int.negSucc 529527958126, Int.negSucc 481816719920,
    Int.ofNat 43223066844, Int.negSucc 435206054447, Int.negSucc 734093803883, Int.ofNat 604689113507, Int.ofNat 1295904094082, Int.ofNat 137978047172, Int.negSucc 723970300598, Int.negSucc 623747000101,
    Int.negSucc 102587549293, Int.ofNat 397355144044, Int.ofNat 190663639271, Int.negSucc 198069924530, Int.negSucc 173616460951, Int.negSucc 60382920317, Int.ofNat 80808746630, Int.ofNat 157566829633,
    Int.ofNat 118194142693, Int.ofNat 78183700361, Int.ofNat 36755595585, Int.ofNat 14329425692, Int.ofNat 5122432262, Int.ofNat 1141339997, Int.ofNat 346349537, Int.ofNat 16334102
],
  [
    Int.negSucc 141159275941552422, Int.ofNat 307652546197407314, Int.negSucc 377306641404465775, Int.ofNat 472685801143160541, Int.negSucc 565322104031971564, Int.ofNat 622961220723042528, Int.negSucc 619376109680224189, Int.ofNat 544631222955109928,
    Int.negSucc 410570682239465559, Int.ofNat 247673554174378354, Int.negSucc 93824003314942716, Int.negSucc 19898187497674686, Int.ofNat 79553914130350259, Int.negSucc 90296312868256602, Int.ofNat 70137432693859601, Int.negSucc 39883471705168776,
    Int.ofNat 14683526800754464, Int.negSucc 627658604862330, Int.negSucc 3620864903197742, Int.ofNat 2666986626251059, Int.negSucc 651331548511844, Int.negSucc 433269133326732, Int.ofNat 474071268642834, Int.negSucc 122521623743086,
    Int.negSucc 105068792491071, Int.ofNat 106180512401556, Int.negSucc 15773354840288, Int.negSucc 35281416593054, Int.ofNat 25743938113577, Int.ofNat 2311452591959, Int.negSucc 12676145828640, Int.ofNat 4923529204543,
    Int.ofNat 3887120983703, Int.negSucc 4888065238026, Int.negSucc 47130330467, Int.ofNat 2570316991359, Int.negSucc 1998102215826, Int.negSucc 511987937482, Int.ofNat 1399074784579, Int.negSucc 641927122398,
    Int.ofNat 158134964900, Int.ofNat 672778013115, Int.negSucc 87753038705, Int.ofNat 438458472829, Int.negSucc 219482767616, Int.negSucc 351499244309, Int.ofNat 113002292724, Int.negSucc 686717653011,
    Int.negSucc 387538034074, Int.ofNat 426862939444, Int.ofNat 50664011699, Int.negSucc 5616879863, Int.ofNat 799288107018, Int.ofNat 515353697653, Int.negSucc 648495178863, Int.negSucc 375027222922,
    Int.ofNat 4146725323, Int.negSucc 649157855867, Int.negSucc 333099943515, Int.ofNat 693884292463, Int.ofNat 988553544606, Int.ofNat 274426955699, Int.negSucc 856929994243, Int.negSucc 756476413292,
    Int.ofNat 212000533739, Int.ofNat 351863561946, Int.ofNat 56446684267, Int.negSucc 118118218930, Int.negSucc 216983378722, Int.negSucc 37987126000, Int.ofNat 121969401522, Int.ofNat 137096808548,
    Int.ofNat 123567917676, Int.ofNat 68041947462, Int.ofNat 31918949348, Int.ofNat 12980790355, Int.ofNat 3478330760, Int.ofNat 1197723573, Int.ofNat 118213817, Int.ofNat 49611262
],
  [
    Int.ofNat 345701819910798114, Int.negSucc 694599005816622571, Int.ofNat 699930704180389752, Int.negSucc 695838913393156509, Int.ofNat 667110887982771068, Int.negSucc 600697937637445128, Int.ofNat 492163876595245118, Int.negSucc 349997000747309157,
    Int.ofNat 195026839196349642, Int.negSucc 54218082579038882, Int.negSucc 48874251066474714, Int.ofNat 102532708865725774, Int.negSucc 110120129959177807, Int.ofNat 86806272140326496, Int.negSucc 51950365237940521, Int.ofNat 21281029027749549,
    Int.negSucc 2507428454160171, Int.negSucc 4473338515696289, Int.ofNat 4177905872518930, Int.negSucc 1586105519647647, Int.negSucc 287404408310762, Int.ofNat 735280627586987, Int.negSucc 367819580153207, Int.negSucc 44564569876123,
    Int.ofNat 169190633232532, Int.negSucc 81607275146693, Int.negSucc 23056154661540, Int.ofNat 48855991637022, Int.negSucc 17173532946597, Int.negSucc 12652176759808, Int.ofNat 15298869938924, Int.negSucc 2658570755357,
    Int.negSucc 5922141906848, Int.ofNat 3898435469092, Int.ofNat 549276390429, Int.negSucc 2435888417096, Int.ofNat 99169776361, Int.ofNat 1435985470012, Int.negSucc 839431075857, Int.negSucc 477051832334,
    Int.ofNat 1557697625897, Int.negSucc 232010162275, Int.negSucc 412571525848, Int.ofNat 971228621670, Int.negSucc 332854009923, Int.negSucc 725813421551, Int.ofNat 346150764774, Int.negSucc 490334576129,
    Int.negSucc 738810870320, Int.ofNat 645731450469, Int.ofNat 181400520390, Int.negSucc 111985092160, Int.ofNat 958410736231, Int.ofNat 290851923633, Int.negSucc 730028425689, Int.negSucc 340632870458,
    Int.negSucc 22098477636, Int.negSucc 472464733426, Int.negSucc 485624329436, Int.ofNat 854602975058, Int.ofNat 1264361561571, Int.negSucc 257621293799, Int.negSucc 942582228811, Int.negSucc 374457835630,
    Int.ofNat 82323748671, Int.ofNat 356890714858, Int.ofNat 127903313123, Int.negSucc 260594141885, Int.negSucc 158760624269, Int.ofNat 5208560451, Int.ofNat 104437475536, Int.ofNat 160611442772,
    Int.ofNat 106330376734, Int.ofNat 62349850497, Int.ofNat 28693853887, Int.ofNat 9260366077, Int.ofNat 3548335827, Int.ofNat 509017031, Int.ofNat 212197533, Int.negSucc 15239056
],
  [
    Int.negSucc 312273104493532919, Int.ofNat 614863631288762192, Int.negSucc 584420761215063890, Int.ofNat 529967069515640436, Int.negSucc 448956301660586503, Int.ofNat 342849721188766571, Int.negSucc 219684065543806430, Int.ofNat 94220843773395775,
    Int.ofNat 15190755368661064, Int.negSucc 92282523938803990, Int.ofNat 128641210775658225, Int.negSucc 126726242855288703, Int.ofNat 98466628237434538, Int.negSucc 60111932805286548, Int.ofNat 25943808065333561, Int.negSucc 3885013789339039,
    Int.negSucc 5320442524058581, Int.ofNat 5753674133100631, Int.negSucc 2732510401077483, Int.ofNat 44222715674502, Int.ofNat 960848190663040, Int.negSucc 696539785858403, Int.ofNat 108507212271405, Int.ofNat 203325460327974,
    Int.negSucc 175419601395778, Int.ofNat 26311801565437, Int.ofNat 59099422133594, Int.negSucc 46548829347567, Int.ofNat 671596203452, Int.ofNat 21437997099575, Int.negSucc 12447051194061, Int.negSucc 4017684062786,
    Int.ofNat 8601879004317, Int.negSucc 3386820330721, Int.negSucc 2987019453630, Int.ofNat 3219083935997, Int.negSucc 708024663431, Int.negSucc 1247246324003, Int.ofNat 1008907089800, Int.ofNat 264409371087,
    Int.ofNat 5837114174, Int.ofNat 105167439193, Int.ofNat 392679766437, Int.ofNat 388139007302, Int.negSucc 756365158268, Int.negSucc 85362991637, Int.ofNat 170374697205, Int.negSucc 1055535067250,
    Int.negSucc 14486156852, Int.ofNat 680621602785, Int.negSucc 194088296409, Int.ofNat 222120871063, Int.ofNat 889825280284, Int.ofNat 96699268928, Int.negSucc 793086882477, Int.negSucc 205482341133,
    Int.negSucc 17336784553, Int.negSucc 790830322195, Int.negSucc 6527839506, Int.ofNat 1105631292666, Int.ofNat 683676569311, Int.negSucc 169277506487, Int.negSucc 847602721587, Int.negSucc 591370030262,
    Int.ofNat 377567664439, Int.ofNat 375820630488, Int.negSucc 90104922676, Int.negSucc 160385431671, Int.negSucc 164152746949, Int.ofNat 3859856709, Int.ofNat 156934438795, Int.ofNat 134673100965,
    Int.ofNat 105775214694, Int.ofNat 55176482649, Int.ofNat 21751967937, Int.ofNat 9184729206, Int.ofNat 1734892705, Int.ofNat 743459233, Int.negSucc 3644700, Int.ofNat 26605266
],
  [
    Int.ofNat 154671496359730108, Int.negSucc 297603602022425978, Int.ofNat 262881165233371066, Int.negSucc 207077148783724203, Int.ofNat 134477956652743158, Int.negSucc 52642557082891232, Int.negSucc 27698487299327689, Int.ofNat 94338787705871667,
    Int.negSucc 136760035619746127, Int.ofNat 149620634195372923, Int.negSucc 134904093798085140, Int.ofNat 101399920151904117, Int.negSucc 61491393229158668, Int.ofNat 26636882390689732, Int.negSucc 3678107188822390, Int.negSucc 6427330050448050,
    Int.ofNat 7217035140355686, Int.negSucc 3852142208667150, Int.ofNat 456497186575992, Int.ofNat 1132271838621095, Int.negSucc 1062324335294547, Int.ofNat 343784768786092, Int.ofNat 185918854547236, Int.negSucc 275402073268005,
    Int.ofNat 110386552775370, Int.ofNat 46694391617894, Int.negSucc 79750095569673, Int.ofNat 30277999636987, Int.ofNat 17959679532997, Int.negSucc 25127372175577, Int.ofNat 6339377124944, Int.ofNat 8253023506372,
    Int.negSucc 7882305218888, Int.negSucc 517247538270, Int.ofNat 4167891318490, Int.negSucc 2262265576472, Int.negSucc 1761254088665, Int.ofNat 2562886182798, Int.negSucc 456674228494, Int.negSucc 1031606408213,
    Int.ofNat 1723792253181, Int.negSucc 99535930719, Int.negSucc 448160546967, Int.ofNat 642965210931, Int.negSucc 420222403424, Int.negSucc 501968449145, Int.ofNat 33847164878, Int.negSucc 457526788102,
    Int.negSucc 285297281507, Int.ofNat 562350431928, Int.ofNat 106750638751, Int.ofNat 161901200843, Int.ofNat 924656642918, Int.negSucc 149077654896, Int.negSucc 809706012445, Int.negSucc 144152100510,
    Int.negSucc 185654290465, Int.negSucc 425532197729, Int.negSucc 47166489915, Int.ofNat 974261005776, Int.ofNat 1028066483306, Int.negSucc 624613796335, Int.negSucc 1076642184671, Int.negSucc 52636797705,
    Int.ofNat 280569782302, Int.ofNat 233423891958, Int.ofNat 40319931987, Int.negSucc 286247595008, Int.negSucc 128454318487, Int.ofNat 78936722434, Int.ofNat 124144341860, Int.ofNat 152546790536,
    Int.ofNat 91184352188, Int.ofNat 45188096468, Int.ofNat 20929076992, Int.ofNat 5029729290, Int.ofNat 2243941800, Int.ofNat 104687597, Int.ofNat 115544736, Int.negSucc 25027312
]
]

private def c2_HH_4_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 1755534723871532, Int.negSucc 3890191246835512, Int.ofNat 25012752116277581, Int.negSucc 56599149454405364, Int.ofNat 93283614410433232, Int.negSucc 128062466108785849, Int.ofNat 153432650054164049, Int.negSucc 163202387717587561,
    Int.ofNat 154473350631434727, Int.negSucc 128948908553489250, Int.ofNat 92741076446288433, Int.negSucc 54472214495474718, Int.ofNat 22319343713298556, Int.negSucc 1310549639644573, Int.negSucc 7905410830276492, Int.ofNat 8349146595841986,
    Int.negSucc 4638284339811307, Int.ofNat 748625493029090, Int.ofNat 1295995858758358, Int.negSucc 1426127414031178, Int.ofNat 623482835782433, Int.ofNat 118358850008075, Int.negSucc 363810371176431, Int.ofNat 221138380849279,
    Int.ofNat 2233057155609, Int.negSucc 101727427904703, Int.ofNat 69260652520051, Int.ofNat 1799335413611, Int.negSucc 34556516461433, Int.ofNat 21621218215464, Int.ofNat 3284524146602, Int.negSucc 13442530741368,
    Int.ofNat 6433195185186, Int.ofNat 2306058574966, Int.negSucc 4901032415335, Int.ofNat 1181478402747, Int.ofNat 1684069611826, Int.negSucc 1206758102877, Int.negSucc 370174952826, Int.ofNat 1379157639880,
    Int.ofNat 160817050022, Int.negSucc 752240702677, Int.ofNat 798712803075, Int.ofNat 379412331425, Int.negSucc 1225234595391, Int.ofNat 119963840712, Int.ofNat 223957201313, Int.negSucc 1248119498785,
    Int.ofNat 342168425812, Int.ofNat 844368721528, Int.negSucc 366792358966, Int.ofNat 481124236170, Int.ofNat 796538171298, Int.negSucc 399742107291, Int.negSucc 784697296844, Int.negSucc 37061677905,
    Int.negSucc 70059637960, Int.negSucc 796423891323, Int.ofNat 366233152856, Int.ofNat 1429640802392, Int.ofNat 217374793862, Int.negSucc 680677946071, Int.negSucc 654439069453, Int.negSucc 315689377870,
    Int.ofNat 447297406189, Int.ofNat 346614511273, Int.negSucc 234118853653, Int.negSucc 189403765462, Int.negSucc 77133496436, Int.ofNat 49199984294, Int.ofNat 178346619114, Int.ofNat 125942968016,
    Int.ofNat 82710195584, Int.ofNat 41976776253, Int.ofNat 12754222271, Int.ofNat 5959577445, Int.ofNat 558534406, Int.ofNat 412005041, Int.negSucc 53075751, Int.ofNat 12334055
],
  [
    Int.negSucc 76774688535317871, Int.ofNat 155589602296274581, Int.negSucc 160893320191401725, Int.ofNat 167142316476940052, Int.negSucc 170959984246478233, Int.ofNat 168682308337547592, Int.negSucc 157421842948456257, Int.ofNat 136166338243675486,
    Int.negSucc 106510756302183681, Int.ofNat 72568632627365610, Int.negSucc 39902579230946972, Int.ofNat 13746651019739466, Int.ofNat 2744705785986570, Int.negSucc 9428717903880545, Int.ofNat 8836530408740701, Int.negSucc 4789947572535660,
    Int.ofNat 712612645927998, Int.ofNat 1519684785684896, Int.negSucc 1749175893148134, Int.ofNat 881768142180552, Int.ofNat 35913395134924, Int.negSucc 438189098533517, Int.ofNat 343628994156123, Int.negSucc 68637339144154,
    Int.negSucc 108073115793314, Int.ofNat 113835862862631, Int.negSucc 31060345622335, Int.negSucc 32772202948186, Int.ofNat 37519820849870, Int.negSucc 8737715476849, Int.negSucc 13684137973014, Int.ofNat 12981865502447,
    Int.negSucc 1184176907486, Int.negSucc 6936766373823, Int.ofNat 4801077354826, Int.ofNat 602159921394, Int.negSucc 3404678807418, Int.ofNat 2072180676356, Int.ofNat 754978112887, Int.negSucc 1132165066957,
    Int.ofNat 989192688868, Int.ofNat 280723152610, Int.negSucc 148643165443, Int.negSucc 139377223990, Int.negSucc 415891502284, Int.negSucc 18556737046, Int.negSucc 511805633074, Int.negSucc 317249408331,
    Int.ofNat 396601903031, Int.ofNat 264651018131, Int.ofNat 43825791582, Int.ofNat 515197895987, Int.ofNat 646243139996, Int.negSucc 617958545346, Int.negSucc 702641430283, Int.ofNat 67164769147,
    Int.negSucc 433797133293, Int.negSucc 255801669800, Int.ofNat 570420873621, Int.ofNat 862500132020, Int.ofNat 523373826197, Int.negSucc 839225767047, Int.negSucc 1040572229704, Int.ofNat 270579178848,
    Int.ofNat 449340286970, Int.ofNat 32667329301, Int.negSucc 63964796459, Int.negSucc 252663416947, Int.negSucc 80637625029, Int.ofNat 147792873244, Int.ofNat 136091756922, Int.ofNat 131878908619,
    Int.ofNat 73548718841, Int.ofNat 28623071369, Int.ofNat 14055072385, Int.ofNat 2002633232, Int.ofNat 1272151223, Int.negSucc 85870308, Int.ofNat 54585844, Int.negSucc 21080399
],
  [
    Int.ofNat 81316066154102822, Int.negSucc 161417048279014065, Int.ofNat 157444478610265717, Int.negSucc 149864287574750415, Int.ofNat 137664081228461739, Int.negSucc 120202915925153106, Int.ofNat 97758291399672018, Int.negSucc 71885642785110449,
    Int.ofNat 45354507109859392, Int.negSucc 21567676484919006, Int.ofNat 3575036072445007, Int.ofNat 6937885483049531, Int.negSucc 10227727617489020, Int.ofNat 8315167966921753, Int.negSucc 4106240606660562, Int.ofNat 230189293019537,
    Int.ofNat 1838986023727417, Int.negSucc 1993671543959744, Int.ofNat 1051458205761249, Int.negSucc 15417831040308, Int.negSucc 504351713260259, Int.ofNat 458879511518095, Int.negSucc 149083027529565, Int.negSucc 100408377366277,
    Int.ofNat 155756496758144, Int.negSucc 73203147407670, Int.negSucc 21200010304979, Int.ofNat 52893443990541, Int.negSucc 28047050045740, Int.negSucc 6977253989861, Int.ofNat 18807913353722, Int.negSucc 9389780325886,
    Int.negSucc 4087012314586, Int.ofNat 6838339916998, Int.negSucc 2039160489006, Int.negSucc 3080863681203, Int.ofNat 3067406164050, Int.ofNat 474762433178, Int.negSucc 2078919063637, Int.ofNat 1792043027096,
    Int.ofNat 731941934681, Int.negSucc 1398660983125, Int.ofNat 723314200900, Int.ofNat 343855207274, Int.negSucc 1268587282799, Int.ofNat 81250408531, Int.ofNat 206616125883, Int.negSucc 1002769133506,
    Int.ofNat 532384470045, Int.ofNat 795448099044, Int.negSucc 322643981375, Int.ofNat 682601467014, Int.ofNat 428609153144, Int.negSucc 836492429807, Int.negSucc 562642877123, Int.ofNat 34508038420,
    Int.negSucc 129128029103, Int.negSucc 534219051063, Int.ofNat 671411355500, Int.ofNat 1489202994138, Int.negSucc 316030005864, Int.negSucc 1141938712342, Int.negSucc 280003902659, Int.ofNat 49102144539,
    Int.ofNat 366841667854, Int.ofNat 247975144708, Int.negSucc 329473937077, Int.negSucc 192321235401, Int.ofNat 33686125837, Int.ofNat 92421088678, Int.ofNat 178751966803, Int.ofNat 110549990238,
    Int.ofNat 57038913002, Int.ofNat 29497620039, Int.ofNat 5852201627, Int.ofNat 3479634851, Int.negSucc 59236198, Int.ofNat 198792438, Int.negSucc 54025146, Int.ofNat 4772727
],
  [
    Int.negSucc 49509553303504091, Int.ofNat 97047949135338811, Int.negSucc 91152106549561419, Int.ofNat 81442729552118525, Int.negSucc 68288968286489364, Int.ofNat 52502808958184235, Int.negSucc 35452039600821426, Int.ofNat 18978948287472847,
    Int.negSucc 5082154050273423, Int.negSucc 4599167949103074, Int.ofNat 9308858309834850, Int.negSucc 9472171671312950, Int.ofNat 6571982484745146, Int.negSucc 2610016497384810, Int.negSucc 633659065062653, Int.ofNat 2194117848444678,
    Int.negSucc 2095860103303066, Int.ofNat 1064826224639889, Int.ofNat 16481440371182, Int.negSucc 581518274961882, Int.ofNat 558364627036846, Int.negSucc 222826207032947, Int.negSucc 85354792153164, Int.ofNat 190505819170336,
    Int.negSucc 118410280340761, Int.ofNat 112809907051, Int.ofNat 61327478110116, Int.negSucc 48044500099901, Int.ofNat 4117802216809, Int.ofNat 22308376156878, Int.negSucc 19151684003991, Int.ofNat 1348334098273,
    Int.ofNat 9012161048364, Int.negSucc 7388040052734, Int.negSucc 56148913925, Int.ofNat 3885435371406, Int.negSucc 2258092352624, Int.negSucc 453276848919, Int.ofNat 1773164312945, Int.negSucc 79568603307,
    Int.negSucc 532361312818, Int.ofNat 479111710843, Int.ofNat 554998331778, Int.negSucc 1083403857507, Int.negSucc 442001619082, Int.ofNat 608917554519, Int.negSucc 1046104862845, Int.negSucc 121661068999,
    Int.ofNat 1112146988837, Int.negSucc 133162203470, Int.ofNat 36970694735, Int.ofNat 782592961820, Int.ofNat 110455098516, Int.negSucc 943773160558, Int.negSucc 415233221703, Int.ofNat 223563977625,
    Int.negSucc 659965844353, Int.ofNat 30725707801, Int.ofNat 1236584872495, Int.ofNat 472189827990, Int.negSucc 230209820878, Int.negSucc 776959114440, Int.negSucc 763609728512, Int.ofNat 479258547017,
    Int.ofNat 529358484843, Int.negSucc 198583732266, Int.negSucc 164532791248, Int.negSucc 150741828525, Int.negSucc 17671882588, Int.ofNat 194773523781, Int.ofNat 136969633456, Int.ofNat 100606581728,
    Int.ofNat 54885439898, Int.ofNat 14739955537, Int.ofNat 8521029127, Int.ofNat 257988396, Int.ofNat 630026268, Int.negSucc 124372459, Int.ofNat 21564266, Int.negSucc 12431587
],
  [
    Int.ofNat 17530314497551208, Int.negSucc 33725506834121767, Int.ofNat 29849535122463579, Int.negSucc 23832697393004405, Int.ofNat 16354291809589980, Int.negSucc 8355387221003049, Int.ofNat 941226379786757, Int.ofNat 4806515468827248,
    Int.negSucc 8093707345583854, Int.ofNat 8663372932229781, Int.negSucc 6922953567210052, Int.ofNat 3849026425858992, Int.negSucc 666928840881716, Int.negSucc 1584114348194921, Int.ofNat 2409523828589372, Int.negSucc 1965553997841643,
    Int.ofNat 872992103912008, Int.ofNat 158766897559388, Int.negSucc 675120065113902, Int.ofNat 626231486625683, Int.negSucc 264958136058602, Int.negSucc 81951033619542, Int.ofNat 223480141190238, Int.negSucc 162979268326893,
    Int.ofNat 26703191473534, Int.ofNat 63979687505687, Int.negSucc 68184147359331, Int.ofNat 21477104347476, Int.ofNat 19256956425489, Int.negSucc 26604564472732, Int.ofNat 8934999755216, Int.ofNat 7858691874605,
    Int.negSucc 11122395235784, Int.ofNat 2848622134971, Int.ofNat 4489920112492, Int.negSucc 5142060150417, Int.ofNat 1189469696421, Int.ofNat 2814749808203, Int.negSucc 2311106973989, Int.ofNat 782372831552,
    Int.ofNat 1176786889100, Int.negSucc 1070207555562, Int.negSucc 19078156564, Int.ofNat 36664997997, Int.negSucc 574701105503, Int.negSucc 257415148094, Int.ofNat 22656558155, Int.negSucc 162121326361,
    Int.ofNat 448915848071, Int.ofNat 457771329702, Int.ofNat 12145326697, Int.ofNat 694441525935, Int.negSucc 196216626405, Int.negSucc 1026999530047, Int.negSucc 143500146378, Int.negSucc 76889352542,
    Int.negSucc 144479423716, Int.ofNat 83467323531, Int.ofNat 750548342354, Int.ofNat 1097777755614, Int.negSucc 724319489768, Int.negSucc 1369050519018, Int.ofNat 174840818666, Int.ofNat 425434505986,
    Int.ofNat 127823398374, Int.ofNat 83607886189, Int.negSucc 327818069365, Int.negSucc 158258656021, Int.ofNat 143528126860, Int.ofNat 126004925349, Int.ofNat 155371982918, Int.ofNat 89557446905,
    Int.ofNat 32712986150, Int.ofNat 18757964517, Int.ofNat 1495095006, Int.ofNat 1780086351, Int.negSucc 251605166, Int.ofNat 80403003, Int.negSucc 34587128, Int.ofNat 1453283
],
  [
    Int.negSucc 1015054061965322, Int.ofNat 1529437399072673, Int.negSucc 129640179009548, Int.negSucc 1876734241310352, Int.ofNat 4047056862685208, Int.negSucc 5866651282734784, Int.ofNat 6860102821335711, Int.negSucc 6724019726881819,
    Int.ofNat 5439549714305649, Int.negSucc 3316433829829775, Int.ofNat 925313586133474, Int.ofNat 1081483240539441, Int.negSucc 2203579885564293, Int.ofNat 2281877984066669, Int.negSucc 1544838815859042, Int.ofNat 484075478869053,
    Int.ofNat 387851914945808, Int.negSucc 763389144138518, Int.ofNat 642090565555241, Int.negSucc 256467704725599, Int.negSucc 101797735286256, Int.ofNat 254683113190664, Int.negSucc 197082345290935, Int.ofNat 47541287025407,
    Int.ofNat 66437354349893, Int.negSucc 87364203541282, Int.ofNat 40642929531869, Int.ofNat 13241803002487, Int.negSucc 34020606847360, Int.ofNat 20018036913882, Int.ofNat 2269483802488, Int.negSucc 13134205323786,
    Int.ofNat 7845475242985, Int.ofNat 1590436607856, Int.negSucc 5552340408324, Int.ofNat 2833933536789, Int.ofNat 2091960480703, Int.negSucc 2818926118496, Int.ofNat 1059216220965, Int.ofNat 1744109537392,
    Int.negSucc 1698404829104, Int.ofNat 15519445323, Int.ofNat 1181177436730, Int.negSucc 1464913207376, Int.negSucc 583930924819, Int.ofNat 984708723345, Int.negSucc 1104520185703, Int.ofNat 54711941272,
    Int.ofNat 1462505722413, Int.negSucc 377635520714, Int.ofNat 131254728584, Int.ofNat 710892476484, Int.negSucc 557504744596, Int.negSucc 910914054344, Int.negSucc 75776281802, Int.ofNat 254493149829,
    Int.negSucc 646464425798, Int.ofNat 341697157605, Int.ofNat 1661704320764, Int.negSucc 108834576796, Int.negSucc 1060054915825, Int.negSucc 397697010392, Int.negSucc 245936652559, Int.ofNat 456673201670,
    Int.ofNat 465571753653, Int.negSucc 373578224396, Int.negSucc 230098403190, Int.ofNat 2386136521, Int.ofNat 51733345070, Int.ofNat 205135604010, Int.ofNat 125201017281, Int.ofNat 64509626241,
    Int.ofNat 37094861172, Int.ofNat 5066801361, Int.ofNat 4537448585, Int.negSucc 425379837, Int.ofNat 262186740, Int.negSucc 89034156, Int.ofNat 6703062, Int.negSucc 5226519
],
  [
    Int.negSucc 2278427212168821, Int.ofNat 4592516110270570, Int.negSucc 4659129601686641, Int.ofNat 4646003724653224, Int.negSucc 4409053750412523, Int.ofNat 3821826604725936, Int.negSucc 2835241819780237, Int.ofNat 1521496463652917,
    Int.negSucc 84513417688786, Int.negSucc 1182569301564141, Int.ofNat 1988750349199101, Int.negSucc 2156554538458175, Int.ofNat 1706884333642280, Int.negSucc 864862348610537, Int.negSucc 22082739016758, Int.ofNat 632827925656435,
    Int.negSucc 803352707683552, Int.ofNat 585753978215160, Int.negSucc 187723698112193, Int.negSucc 150001502898086, Int.ofNat 284696731739425, Int.negSucc 217361980146723, Int.ofNat 58086938188221, Int.ofNat 69492713708507,
    Int.negSucc 102131969535794, Int.ofNat 56643229601181, Int.ofNat 6568980601873, Int.negSucc 39113525733856, Int.ofNat 30092702577757, Int.negSucc 3546472900029, Int.negSucc 14971083338906, Int.ofNat 14005144421242,
    Int.negSucc 2807247010308, Int.negSucc 6072822789605, Int.ofNat 6325345989660, Int.negSucc 1077242268563, Int.negSucc 2415681003641, Int.ofNat 2768741497994, Int.ofNat 28410114654, Int.negSucc 897656070758,
    Int.ofNat 512130170868, Int.ofNat 384345050951, Int.negSucc 919993924414, Int.negSucc 730412163387, Int.ofNat 665050011601, Int.negSucc 635498942030, Int.negSucc 324348697089, Int.ofNat 1035409843940,
    Int.ofNat 145772037444, Int.negSucc 64819878978, Int.ofNat 486748286184, Int.ofNat 391405040311, Int.negSucc 843393778329, Int.negSucc 840997517355, Int.ofNat 326136466765, Int.negSucc 336432078152,
    Int.negSucc 69315395548, Int.ofNat 961710610214, Int.ofNat 486811653616, Int.ofNat 188951448277, Int.negSucc 781552907440, Int.negSucc 1174629874670, Int.ofNat 510254196592, Int.ofNat 682303247383,
    Int.negSucc 195268575898, Int.negSucc 110042719183, Int.negSucc 206559250785, Int.negSucc 85179513754, Int.ofNat 219144904066, Int.ofNat 142328671986, Int.ofNat 113050976218, Int.ofNat 65529664745,
    Int.ofNat 13657282754, Int.ofNat 10494091177, Int.negSucc 513320013, Int.ofNat 766880401, Int.negSucc 211323252, Int.ofNat 25619269, Int.negSucc 15319215, Int.ofNat 311020
],
  [
    Int.ofNat 598425109248138, Int.negSucc 1131555725924712, Int.ofNat 932415706710934, Int.negSucc 593540221234703, Int.ofNat 121798775983647, Int.ofNat 447853607046761, Int.negSucc 1039256000367319, Int.ofNat 1540383722221383,
    Int.negSucc 1824868545958350, Int.ofNat 1796213301183916, Int.negSucc 1430722234393524, Int.ofNat 808810769241860, Int.negSucc 100991790334937, Int.negSucc 482867959906395, Int.ofNat 778969623474805, Int.negSucc 735332755511640,
    Int.ofNat 437197148335071, Int.negSucc 58362093480766, Int.negSucc 222191761299039, Int.ofNat 308602330574870, Int.negSucc 217766334003953, Int.ofNat 51155133443023, Int.ofNat 79893650227679, Int.negSucc 116002037828940,
    Int.ofNat 70537184284125, Int.negSucc 658411364542, Int.negSucc 41428861576662, Int.ofNat 38564835967550, Int.negSucc 10800392520846, Int.negSucc 13752649937657, Int.ofNat 17530312017808, Int.negSucc 6658462245659,
    Int.negSucc 5697810708011, Int.ofNat 8757133834648, Int.negSucc 3276934210121, Int.negSucc 2606815861218, Int.ofNat 5013789889798, Int.negSucc 1811858064339, Int.negSucc 1097838524613, Int.ofNat 2295244601025,
    Int.negSucc 1160892511923, Int.negSucc 837745572771, Int.ofNat 766662990680, Int.negSucc 671002480935, Int.negSucc 660603798613, Int.ofNat 625726839113, Int.negSucc 326406964461, Int.ofNat 179591304088,
    Int.ofNat 1058311348313, Int.negSucc 238361988677, Int.ofNat 301926430850, Int.ofNat 143959218040, Int.negSucc 1079200466574, Int.negSucc 407599748299, Int.ofNat 101126904779, Int.ofNat 141142135200,
    Int.negSucc 157318418468, Int.ofNat 497739784292, Int.ofNat 1463646261009, Int.negSucc 617085720918, Int.negSucc 1621815149815, Int.ofNat 161881175720, Int.ofNat 383115550942, Int.ofNat 168108338954,
    Int.ofNat 244460825545, Int.negSucc 397975136859, Int.negSucc 228764177176, Int.ofNat 159573121519, Int.ofNat 112700062302, Int.ofNat 174742192209, Int.ofNat 102109213668, Int.ofNat 31520815840,
    Int.ofNat 22057860544, Int.negSucc 53874823, Int.ofNat 2038168039, Int.negSucc 459631372, Int.ofNat 86087820, Int.negSucc 42063159, Int.ofNat 1461598, Int.negSucc 1439168
]
]

private def c2_HH_4_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 610186173943973, Int.negSucc 1240697771909245, Int.ofNat 1296620519890860, Int.negSucc 1371594782321897, Int.ofNat 1437637426359564, Int.negSucc 1455731102884647, Int.ofNat 1383081968865717, Int.negSucc 1184250506916611,
    Int.ofNat 849220945768029, Int.negSucc 406544145666556, Int.negSucc 70348904412307, Int.ofNat 479240144722391, Int.negSucc 718599887650219, Int.ofNat 731480934254375, Int.negSucc 532152559416282, Int.ofNat 211622243680045,
    Int.ofNat 100973495956822, Int.negSucc 289692168337895, Int.ofNat 307463132850815, Int.negSucc 187332628621394, Int.ofNat 21000192787837, Int.ofNat 99739045171581, Int.negSucc 127426490947088, Int.ofNat 76985940960697,
    Int.negSucc 2131471599537, Int.negSucc 46241168486273, Int.ofNat 47504851477113, Int.negSucc 18915024668062, Int.negSucc 11295781470708, Int.ofNat 21037917561089, Int.negSucc 12270429275736, Int.negSucc 2213643254273,
    Int.ofNat 9121570018799, Int.negSucc 5667232472497, Int.negSucc 886166142628, Int.ofNat 4803958887693, Int.negSucc 2564048017658, Int.negSucc 815439217287, Int.ofNat 2753257360889, Int.negSucc 1227128942466,
    Int.negSucc 1232125661692, Int.ofNat 1632408265669, Int.negSucc 967576318771, Int.negSucc 1546845687194, Int.ofNat 1494329279252, Int.negSucc 559998143639, Int.negSucc 572422099531, Int.ofNat 1827674628609,
    Int.negSucc 140360738616, Int.negSucc 428434978272, Int.ofNat 691205229245, Int.negSucc 239309326597, Int.negSucc 1073964766028, Int.negSucc 346425180769, Int.ofNat 589338454761, Int.negSucc 486847915641,
    Int.ofNat 81169669155, Int.ofNat 1693068340367, Int.negSucc 56229502590, Int.negSucc 1009352147296, Int.negSucc 385459377826, Int.negSucc 500662388604, Int.ofNat 512573726651, Int.ofNat 682873004831,
    Int.negSucc 446427471500, Int.negSucc 264022794996, Int.ofNat 2762364338, Int.ofNat 13378710192, Int.ofNat 233791857379, Int.ofNat 136748854047, Int.ofNat 63998605760, Int.ofNat 42060728137,
    Int.ofNat 2117344203, Int.ofNat 4956475880, Int.negSucc 906060864, Int.ofNat 261025358, Int.negSucc 108182840, Int.ofNat 5726915, Int.negSucc 4391820, Int.ofNat 35200
],
  [
    Int.negSucc 402840003247485, Int.ofNat 790303197050416, Int.negSucc 741376493434616, Int.ofNat 654675014312840, Int.negSucc 523078348757570, Int.ofNat 343993011243856, Int.negSucc 120466883506176, Int.negSucc 129583818701210,
    Int.ofNat 375260811638217, Int.negSucc 570703788056138, Int.ofNat 670552174917731, Int.negSucc 640820714998608, Int.ofNat 481916405710728, Int.negSucc 231493218951095, Int.negSucc 36010039530931, Int.ofNat 239816721881649,
    Int.negSucc 319598163790882, Int.ofNat 267418459566368, Int.negSucc 126700491032241, Int.negSucc 25867285864061, Int.ofNat 121577880343822, Int.negSucc 130810055698005, Int.ofNat 72394107851385, Int.ofNat 3745310263676,
    Int.negSucc 52093228400360, Int.ofNat 53332189442071, Int.negSucc 22900692576466, Int.negSucc 11122165263710, Int.ofNat 25153765306697, Int.negSucc 17684995408269, Int.ofNat 655761582634, Int.ofNat 10327463571644,
    Int.negSucc 9726522008644, Int.ofNat 2383842878688, Int.ofNat 4280839413216, Int.negSucc 4475191779689, Int.ofNat 1745604651225, Int.ofNat 1731155335986, Int.negSucc 1715737994308, Int.ofNat 34415850031,
    Int.ofNat 647429480134, Int.negSucc 890200137969, Int.negSucc 990826062610, Int.ofNat 846541986734, Int.negSucc 280809574674, Int.negSucc 434584050792, Int.ofNat 1005945514843, Int.ofNat 265312410993,
    Int.negSucc 22174888394, Int.ofNat 209920070052, Int.ofNat 360253644583, Int.negSucc 686386054759, Int.negSucc 1133479356064, Int.ofNat 372352116803, Int.negSucc 3524100530, Int.negSucc 42805968249,
    Int.ofNat 805465350405, Int.ofNat 331754749837, Int.ofNat 418986153315, Int.negSucc 708797344312, Int.negSucc 1520333417874, Int.ofNat 579049804878, Int.ofNat 860237672933, Int.negSucc 261436559961,
    Int.negSucc 68852645471, Int.negSucc 231398202029, Int.negSucc 147160045117, Int.ofNat 259342518386, Int.ofNat 148317420041, Int.ofNat 115425923764, Int.ofNat 72331963727, Int.ofNat 8395931215,
    Int.ofNat 11066556026, Int.negSucc 1585004209, Int.ofNat 723977715, Int.negSucc 260427186, Int.ofNat 19842666, Int.negSucc 12651342, Int.ofNat 167986, Int.negSucc 197907
],
  [
    Int.negSucc 125322900234672, Int.ofNat 263042600751892, Int.negSucc 298069275297571, Int.ofNat 353236852258347, Int.negSucc 420702312083421, Int.ofNat 490754007753809, Int.negSucc 547197793213249, Int.ofNat 572876540078471,
    Int.negSucc 548642523638146, Int.ofNat 463425042586788, Int.negSucc 316623455879402, Int.ofNat 127571391339762, Int.ofNat 68829671010028, Int.negSucc 225878347231894, Int.ofNat 304063430621009, Int.negSucc 284286697525065,
    Int.ofNat 181982164544655, Int.negSucc 41084419015236, Int.negSucc 80870357844408, Int.ofNat 140115410676966, Int.negSucc 124637197482142, Int.ofNat 58247481421817, Int.ofNat 15305693163450, Int.negSucc 58191202677647,
    Int.ofNat 56125413641528, Int.negSucc 24206114805518, Int.negSucc 11304545005062, Int.ofNat 26957211643285, Int.negSucc 20525507601397, Int.ofNat 2233539019931, Int.ofNat 11055388983583, Int.negSucc 12035807445736,
    Int.ofNat 4213822255808, Int.ofNat 4767072582116, Int.negSucc 6605630937539, Int.ofNat 3686409465094, Int.ofNat 1596328015164, Int.negSucc 3485395457541, Int.ofNat 1961049190743, Int.ofNat 258790701247,
    Int.negSucc 1997214151272, Int.ofNat 794374801009, Int.ofNat 124018789911, Int.negSucc 1318244632983, Int.ofNat 873358158177, Int.ofNat 187431648832, Int.negSucc 315344540397, Int.ofNat 1384640347596,
    Int.negSucc 170931206548, Int.negSucc 283468891731, Int.ofNat 253796630380, Int.negSucc 966532051996, Int.negSucc 537694957025, Int.ofNat 149751458318, Int.ofNat 434288846859, Int.negSucc 132975382095,
    Int.ofNat 187611838826, Int.ofNat 1627322847200, Int.negSucc 549673285658, Int.negSucc 1900599777824, Int.ofNat 266123729046, Int.ofNat 435441273450, Int.ofNat 122043033099, Int.ofNat 378872255558,
    Int.negSucc 461201595636, Int.negSucc 302978593926, Int.ofNat 211150555766, Int.ofNat 107580842192, Int.ofNat 184875703295, Int.ofNat 110835171022, Int.ofNat 22910045669, Int.ofNat 22704350564,
    Int.negSucc 2348325207, Int.ofNat 1851367559, Int.negSucc 585875397, Int.ofNat 62403617, Int.negSucc 34433638, Int.ofNat 674211, Int.negSucc 625388, Int.ofNat 0
],
  [
    Int.ofNat 226491034398347, Int.negSucc 450586682524328, Int.ofNat 443397504240046, Int.negSucc 427468793923692, Int.ofNat 399410170865885, Int.negSucc 353032664288981, Int.ofNat 285056954253500, Int.negSucc 192645585411545,
    Int.ofNat 80365568945179, Int.ofNat 42827862378783, Int.negSucc 158258756644070, Int.ofNat 245391307933709, Int.negSucc 282120072640722, Int.ofNat 258256587434916, Int.negSucc 176910806563203, Int.ofNat 62238385333402,
    Int.ofNat 51199619133698, Int.negSucc 126334816714958, Int.ofNat 142385083627380, Int.negSucc 101895522909438, Int.ofNat 30762242318619, Int.ofNat 34398056033309, Int.negSucc 66452425695754, Int.ofNat 56941427070116,
    Int.negSucc 22530010606886, Int.negSucc 13502385186062, Int.ofNat 29543523181823, Int.negSucc 23500290497471, Int.ofNat 4917524140959, Int.ofNat 10248076871403, Int.negSucc 13102501311856, Int.ofNat 6152946865021,
    Int.ofNat 3400940258130, Int.negSucc 6715570118219, Int.ofNat 4300459032814, Int.ofNat 1231136426771, Int.negSucc 3656060329789, Int.ofNat 2422064231586, Int.ofNat 665188034373, Int.negSucc 2737583046191,
    Int.ofNat 1219267644252, Int.ofNat 385763970253, Int.negSucc 2448109593314, Int.ofNat 1484744622143, Int.ofNat 565303244317, Int.negSucc 1208966081333, Int.ofNat 1816740780698, Int.ofNat 266309890649,
    Int.negSucc 957612038053, Int.ofNat 486299624095, Int.negSucc 1418803004, Int.negSucc 1081121464174, Int.negSucc 601492032452, Int.ofNat 883014889748, Int.negSucc 174352617301, Int.negSucc 164760908967,
    Int.ofNat 1708264420466, Int.negSucc 114468162103, Int.negSucc 1160452152154, Int.negSucc 233094634319, Int.negSucc 605559191997, Int.ofNat 515790854115, Int.ofNat 900783911013, Int.negSucc 561336963347,
    Int.negSucc 330469964236, Int.ofNat 57928835306, Int.negSucc 9140932527, Int.ofNat 260394687089, Int.ofNat 147731641882, Int.ofNat 51532016827, Int.ofNat 42731209910, Int.negSucc 2562420769,
    Int.ofNat 4385378335, Int.negSucc 1228330607, Int.ofNat 180654707, Int.negSucc 88609626, Int.ofNat 2408283, Int.negSucc 1876166, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 27754566989215, Int.ofNat 49977802034790, Int.negSucc 31764688732649, Int.ofNat 2890242453955, Int.ofNat 37344297582738, Int.negSucc 85075735391850, Int.ofNat 137928621807868, Int.negSucc 187986985961968,
    Int.ofNat 228373856659533, Int.negSucc 247995988129287, Int.ofNat 239730995118626, Int.negSucc 197894147562599, Int.ofNat 126531512840011, Int.negSucc 36650965891363, Int.negSucc 51372832073266, Int.ofNat 115628990196809,
    Int.negSucc 138815161792948, Int.ofNat 116308854095295, Int.negSucc 60272823122939, Int.negSucc 5941117940217, Int.ofNat 54654539493970, Int.negSucc 69981508322001, Int.ofNat 50527103371680, Int.negSucc 13547291899730,
    Int.negSucc 20221118584020, Int.ofNat 33520859019380, Int.negSucc 25320229513324, Int.ofNat 5259335467691, Int.ofNat 11384393233792, Int.negSucc 15873267675406, Int.ofNat 9100408484061, Int.ofNat 1527651059765,
    Int.negSucc 7046342349542, Int.ofNat 6433158180765, Int.negSucc 875509223776, Int.negSucc 2526592122376, Int.ofNat 2943850092538, Int.negSucc 659737229193, Int.negSucc 1758441832886, Int.ofNat 891242046860,
    Int.negSucc 47969341528, Int.negSucc 1692704895561, Int.ofNat 1056444520688, Int.ofNat 441437467895, Int.negSucc 831436311996, Int.ofNat 1080095536135, Int.ofNat 422511165152, Int.negSucc 192347463524,
    Int.ofNat 24026392137, Int.ofNat 203245564524, Int.negSucc 603818311594, Int.negSucc 1289234683947, Int.ofNat 524604366818, Int.ofNat 323230170681, Int.negSucc 69065847005, Int.ofNat 835276865108,
    Int.ofNat 95806565989, Int.ofNat 340980984658, Int.negSucc 548159236180, Int.negSucc 1767286754731, Int.ofNat 674179835803, Int.ofNat 1131086937092, Int.negSucc 427758113630, Int.negSucc 99897566855,
    Int.negSucc 195003478039, Int.negSucc 195289990140, Int.ofNat 314540984888, Int.ofNat 162283311873, Int.ofNat 100655649885, Int.ofNat 73436997730, Int.negSucc 602268572, Int.ofNat 9646610210,
    Int.negSucc 2388953775, Int.ofNat 485501952, Int.negSucc 215686323, Int.ofNat 7854645, Int.negSucc 5350547, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 100173708649530, Int.ofNat 201868349847600, Int.negSucc 205144144438721, Int.ofNat 209707794353382, Int.negSucc 212554935556748, Int.ofNat 211549432978026, Int.negSucc 202463163387630, Int.ofNat 182637339583455,
    Int.negSucc 148894738890462, Int.ofNat 101484954205217, Int.negSucc 42652911555897, Int.negSucc 20341262436002, Int.ofNat 77723880154065, Int.negSucc 117415800403272, Int.ofNat 129928704125188, Int.negSucc 111341068638562,
    Int.ofNat 66797745458722, Int.negSucc 10283978162784, Int.negSucc 39869537209998, Int.ofNat 66829407911040, Int.negSucc 64206408085508, Int.ofNat 36566235495218, Int.negSucc 641112122034, Int.negSucc 27255337812355,
    Int.ofNat 34376407368392, Int.negSucc 22987852548697, Int.ofNat 2038833801794, Int.ofNat 13907144367157, Int.negSucc 17541945964199, Int.ofNat 9915013928280, Int.ofNat 2124254626134, Int.negSucc 8673940458378,
    Int.ofNat 8651050643005, Int.negSucc 2250090602050, Int.negSucc 2994909405104, Int.ofNat 4698192778398, Int.negSucc 2639612550844, Int.negSucc 1052621249979, Int.ofNat 2038036157566, Int.negSucc 1728758183951,
    Int.negSucc 573163138058, Int.ofNat 1328360589448, Int.negSucc 1226639479106, Int.ofNat 273904140580, Int.ofNat 1099293298321, Int.negSucc 570477684565, Int.ofNat 1110544385613, Int.ofNat 62675750601,
    Int.negSucc 794404410010, Int.ofNat 135371447493, Int.negSucc 824501371043, Int.negSucc 422686406569, Int.ofNat 217536066515, Int.ofNat 594237848952, Int.ofNat 99505472336, Int.negSucc 156116011465,
    Int.ofNat 1567445244829, Int.negSucc 464295407476, Int.negSucc 2269277455424, Int.ofNat 478932173971, Int.ofNat 711782363949, Int.negSucc 61679069449, Int.ofNat 423103221153, Int.negSucc 483562638146,
    Int.negSucc 388316042930, Int.ofNat 306107066125, Int.ofNat 124343455090, Int.ofNat 173990907253, Int.ofNat 114202099160, Int.ofNat 6807134081, Int.ofNat 19723858216, Int.negSucc 4276588750,
    Int.ofNat 1217870857, Int.negSucc 496684977, Int.ofNat 23722034, Int.negSucc 14522915, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 53937483364375, Int.negSucc 105279022890858, Int.ofNat 98686573191579, Int.negSucc 86413380164896, Int.ofNat 69351343231006, Int.negSucc 45951848828453, Int.ofNat 17787644910613, Int.ofNat 15169242744460,
    Int.negSucc 49217662987917, Int.ofNat 81557759870105, Int.negSucc 106078530363149, Int.ofNat 118285489150410, Int.negSucc 113201626112669, Int.ofNat 90000453214149, Int.negSucc 51512287952948, Int.ofNat 5550333340413,
    Int.ofNat 36216026852806, Int.negSucc 63234651278724, Int.ofNat 67129149784210, Int.negSucc 49774855897999, Int.ofNat 17773904258956, Int.ofNat 13351174292393, Int.negSucc 33053453648669, Int.ofNat 33272237848347,
    Int.negSucc 18841510195726, Int.negSucc 1305801701552, Int.ofNat 15407104927475, Int.negSucc 17199898612035, Int.ofNat 9188713409308, Int.ofNat 2677672145898, Int.negSucc 9054474978933, Int.ofNat 8607493479900,
    Int.negSucc 2135071860765, Int.negSucc 3570694276239, Int.ofNat 5435601662043, Int.negSucc 2742745412050, Int.negSucc 1464801540167, Int.ofNat 3176234178477, Int.negSucc 2563070681492, Int.negSucc 942024394919,
    Int.ofNat 2293136334697, Int.negSucc 2386158001380, Int.ofNat 453739890940, Int.ofNat 2089608201559, Int.negSucc 1549237432179, Int.ofNat 1201476350518, Int.ofNat 794764996414, Int.negSucc 1433554871139,
    Int.ofNat 128774652930, Int.ofNat 189791785376, Int.negSucc 921509790169, Int.negSucc 737306301474, Int.ofNat 1129504705169, Int.ofNat 242761671881, Int.negSucc 503763845218, Int.ofNat 1708263755345,
    Int.negSucc 166791591453, Int.negSucc 1633555939551, Int.ofNat 67107420190, Int.negSucc 404144927010, Int.ofNat 390800819466, Int.ofNat 1078840484943, Int.negSucc 690288531311, Int.negSucc 464310031130,
    Int.ofNat 192756595958, Int.ofNat 4800785804, Int.ofNat 267283784970, Int.ofNat 157953588381, Int.ofNat 25150432652, Int.ofNat 37461720668, Int.negSucc 6949947564, Int.ofNat 2861903244,
    Int.negSucc 1081901989, Int.ofNat 66921480, Int.negSucc 37559263, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 30331808062900, Int.negSucc 62023384789621, Int.ofNat 66574278970427, Int.negSucc 73286676388594, Int.ofNat 81906357024918, Int.negSucc 90755459024751, Int.ofNat 98547017461680, Int.negSucc 102982983256365,
    Int.ofNat 101918935795031, Int.negSucc 93392763045774, Int.ofNat 75899168099407, Int.negSucc 50181426454115, Int.ofNat 17880087681109, Int.ofNat 15479284656046, Int.negSucc 44779070471842, Int.ofNat 62198315972321,
    Int.negSucc 64654442553998, Int.ofNat 49943226984727, Int.negSucc 24136595291061, Int.negSucc 5728696015240, Int.ofNat 28151132562462, Int.negSucc 37043580841040, Int.ofNat 29782577517520, Int.negSucc 12289615700728,
    Int.negSucc 6687769297585, Int.ofNat 18089008530416, Int.negSucc 17906081045968, Int.ofNat 8920749909440, Int.ofNat 2668913903405, Int.negSucc 9149209462202, Int.ofNat 9056929373383, Int.negSucc 2939209164463,
    Int.negSucc 2436970610246, Int.ofNat 4984186032531, Int.negSucc 2829010013206, Int.negSucc 913202141905, Int.ofNat 2393082818300, Int.negSucc 2268921834557, Int.negSucc 1015173149788, Int.ofNat 2089863058453,
    Int.negSucc 1893489217911, Int.ofNat 184774004882, Int.ofNat 1976635905947, Int.negSucc 1303712622123, Int.ofNat 654031271087, Int.ofNat 929899406176, Int.negSucc 652093612750, Int.negSucc 270250180626,
    Int.ofNat 191664534716, Int.negSucc 532838704888, Int.negSucc 1394123104592, Int.ofNat 844179281686, Int.ofNat 744481619100, Int.negSucc 342957457890, Int.ofNat 986437850099, Int.negSucc 91858292674,
    Int.negSucc 173982198265, Int.negSucc 247256136707, Int.negSucc 1772093876117, Int.ofNat 700606792352, Int.ofNat 1509085262864, Int.negSucc 691347139797, Int.negSucc 276469682484, Int.negSucc 45266688935,
    Int.negSucc 203370069357, Int.ofNat 362397964087, Int.ofNat 187486782757, Int.ofNat 62050602568, Int.ofNat 65936823041, Int.negSucc 9978495133, Int.ofNat 6315271787, Int.negSucc 2227913239,
    Int.ofNat 177386723, Int.negSucc 92646183, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 40915793493918, Int.ofNat 81290510196381, Int.negSucc 79692696274676, Int.ofNat 76549366872784, Int.negSucc 71514108250705, Int.ofNat 63783819711320, Int.negSucc 53017389238223, Int.ofNat 38610630957115,
    Int.negSucc 21012082250585, Int.ofNat 702397105354, Int.ofNat 20156081987739, Int.negSucc 39436196842529, Int.ofNat 53381892474756, Int.negSucc 59517882173058, Int.ofNat 55049452771399, Int.negSucc 40781769754613,
    Int.ofNat 18485252268152, Int.ofNat 5541183422277, Int.negSucc 25890873799056, Int.ofNat 35515099137775, Int.negSucc 33154708334225, Int.ofNat 19256841068685, Int.negSucc 1211792033104, Int.negSucc 14515429391456,
    Int.ofNat 20945700988983, Int.negSucc 17013708275681, Int.ofNat 6339977995421, Int.ofNat 5492661932834, Int.negSucc 11086044598028, Int.ofNat 10547551804667, Int.negSucc 3630988785725, Int.negSucc 2518918751088,
    Int.ofNat 5839861935477, Int.negSucc 4532114205768, Int.ofNat 425410960718, Int.ofNat 1925657443798, Int.negSucc 2934514188188, Int.ofNat 584048382588, Int.ofNat 1017812782384, Int.negSucc 1870289501695,
    Int.ofNat 1042394307008, Int.ofNat 476977536711, Int.negSucc 793210545992, Int.ofNat 1332115878543, Int.negSucc 64889922549, Int.ofNat 282878685251, Int.ofNat 61300990305, Int.negSucc 937085519531,
    Int.negSucc 51581369661, Int.negSucc 799211395052, Int.negSucc 8313435586, Int.ofNat 503960785229, Int.ofNat 418589836449, Int.ofNat 432368515152, Int.negSucc 454867820992, Int.ofNat 1146528833127,
    Int.negSucc 244748115520, Int.negSucc 2628779462137, Int.ofNat 707588204565, Int.ofNat 1312906573701, Int.negSucc 432101227485, Int.ofNat 257863482772, Int.negSucc 379050958939, Int.negSucc 458994927787,
    Int.ofNat 424208787820, Int.ofNat 174182314750, Int.ofNat 125811907395, Int.ofNat 107036192647, Int.negSucc 11866574907, Int.ofNat 13105311239, Int.negSucc 4332448058, Int.ofNat 443664347,
    Int.negSucc 218166818, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 847211998576, Int.negSucc 689639003809, Int.negSucc 2224690387257, Int.ofNat 7035825382319, Int.negSucc 13559825346620, Int.ofNat 21431180538429, Int.negSucc 30238107695683, Int.ofNat 38908868615634,
    Int.negSucc 46694783791098, Int.ofNat 51679976274087, Int.negSucc 53158794504520, Int.ofNat 48983835313609, Int.negSucc 39776287789865, Int.ofNat 24632600443304, Int.negSucc 7064907674977, Int.negSucc 11661566204106,
    Int.ofNat 25639131106252, Int.negSucc 33472416088615, Int.ofNat 31049068770671, Int.negSucc 21075214422323, Int.ofNat 5281292102945, Int.ofNat 9577399363084, Int.negSucc 18962082778740, Int.ofNat 19719219594539,
    Int.negSucc 11936833659173, Int.ofNat 1055386654985, Int.ofNat 9148063511151, Int.negSucc 12209177194786, Int.ofNat 9540549932927, Int.negSucc 1927457882855, Int.negSucc 4529674133416, Int.ofNat 7145947398486,
    Int.negSucc 5059829221946, Int.ofNat 174755530064, Int.ofNat 3245440076431, Int.negSucc 4273454854004, Int.ofNat 1503220749668, Int.ofNat 1084861555554, Int.negSucc 3286309334481, Int.ofNat 2363300172124,
    Int.negSucc 135068673716, Int.negSucc 1324000714509, Int.ofNat 2832276020744, Int.negSucc 910023984507, Int.negSucc 94326841487, Int.ofNat 1070287151645, Int.negSucc 1576527571031, Int.negSucc 307408329146,
    Int.ofNat 302691190222, Int.negSucc 485586286801, Int.negSucc 621015028244, Int.ofNat 1137146502588, Int.ofNat 725076351286, Int.negSucc 939458938247, Int.ofNat 1513472667533, Int.negSucc 37007937189,
    Int.negSucc 2404009764640, Int.ofNat 458208582849, Int.ofNat 320382702515, Int.ofNat 14498052857, Int.ofNat 1055736643730, Int.negSucc 719812588420, Int.negSucc 656641351995, Int.ofNat 404982652751,
    Int.ofNat 82752560568, Int.ofNat 221918104517, Int.ofNat 158864071316, Int.negSucc 9269146584, Int.ofNat 25592183285, Int.negSucc 7941221235, Int.ofNat 1050388130, Int.negSucc 490875341,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23230297062120, Int.negSucc 46987512551468, Int.ofNat 46951446131467, Int.negSucc 47725921523210, Int.ofNat 47379602446419, Int.negSucc 47135481948100, Int.ofNat 44746493126574, Int.negSucc 41475859575933,
    Int.ofNat 34984438708400, Int.negSucc 26988483644315, Int.ofNat 15617524087600, Int.negSucc 3600971937910, Int.negSucc 9834584623999, Int.ofNat 20858132278307, Int.negSucc 29320580099760, Int.ofNat 31641252619227,
    Int.negSucc 28405655616454, Int.ofNat 18855530760724, Int.negSucc 6037857647770, Int.negSucc 7100660207400, Int.ofNat 16624275553393, Int.negSucc 19461488689847, Int.ofNat 15618391154297, Int.negSucc 6274666697594,
    Int.negSucc 3472608205922, Int.ofNat 10584277239377, Int.negSucc 11225616347401, Int.ofNat 7109175627557, Int.ofNat 123749466466, Int.negSucc 5201126949654, Int.ofNat 6736787798982, Int.negSucc 3714685012513,
    Int.negSucc 894453909742, Int.ofNat 3747957991464, Int.negSucc 4209281244264, Int.ofNat 617534820868, Int.ofNat 1860705575651, Int.negSucc 3859515731127, Int.ofNat 2430592086830, Int.ofNat 623047993079,
    Int.negSucc 2031100036059, Int.ofNat 3058580772410, Int.negSucc 682553103245, Int.negSucc 850562479751, Int.ofNat 1474473318142, Int.negSucc 890462538126, Int.negSucc 854711501308, Int.ofNat 385053155024,
    Int.negSucc 199773706447, Int.negSucc 1460029230926, Int.ofNat 1130003536626, Int.ofNat 1367878041525, Int.negSucc 962465383444, Int.ofNat 1023743342146, Int.negSucc 3711825590, Int.negSucc 1211606828252,
    Int.ofNat 196043817428, Int.negSucc 1191230676325, Int.ofNat 461768679231, Int.ofNat 1823958730276, Int.negSucc 939967568721, Int.negSucc 641151290403, Int.ofNat 259514702063, Int.negSucc 114951488891,
    Int.ofNat 347528343499, Int.ofNat 212161990817, Int.ofNat 3799826068, Int.ofNat 47023447107, Int.negSucc 13679403706, Int.ofNat 2359876429, Int.negSucc 1056125733, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10067109523228, Int.ofNat 19356543695732, Int.negSucc 18183559620813, Int.ofNat 15398164552872, Int.negSucc 12124348512651, Int.ofNat 7177709924936, Int.negSucc 1773189811083, Int.negSucc 5045432235514,
    Int.ofNat 11775395584556, Int.negSucc 18928071260406, Int.ofNat 24608403294505, Int.negSucc 28904443230744, Int.ofNat 29842616952046, Int.negSucc 27685389236924, Int.ofNat 21304830854400, Int.negSucc 12181148716942,
    Int.ofNat 939572656366, Int.ofNat 9447997406195, Int.negSucc 17234849078561, Int.ofNat 19888219063564, Int.negSucc 17084959572304, Int.ofNat 9676969589124, Int.negSucc 61492459986, Int.negSucc 7798804220258,
    Int.ofNat 12182324857742, Int.negSucc 10408141880127, Int.ofNat 5710019407574, Int.ofNat 1351619072792, Int.negSucc 5306585996591, Int.ofNat 6276709544399, Int.negSucc 3484969491359, Int.negSucc 821461263905,
    Int.ofNat 2865560540452, Int.negSucc 3567448156872, Int.ofNat 471086891382, Int.ofNat 1511768347231, Int.negSucc 2881739131225, Int.ofNat 1925211215174, Int.ofNat 506168363111, Int.negSucc 1548486634360,
    Int.ofNat 2119676141959, Int.negSucc 438429002129, Int.negSucc 220589956898, Int.ofNat 850436540233, Int.negSucc 225202484140, Int.negSucc 621969225558, Int.negSucc 648410864744, Int.ofNat 137640723536,
    Int.negSucc 1013274351183, Int.ofNat 521835722880, Int.ofNat 1258752075469, Int.negSucc 318172480325, Int.ofNat 596591406083, Int.negSucc 421681753074, Int.ofNat 148264377129, Int.ofNat 168982445573,
    Int.negSucc 2549085734040, Int.ofNat 713307676197, Int.ofNat 2140907267011, Int.negSucc 929256519980, Int.negSucc 266010202445, Int.negSucc 30866936322, Int.negSucc 417619258635, Int.ofNat 485400843257,
    Int.ofNat 246790914988, Int.ofNat 36324124355, Int.ofNat 81211894082, Int.negSucc 22039587002, Int.ofNat 5041315576, Int.negSucc 2174376510, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9744467753601, Int.ofNat 19388160310541, Int.negSucc 20524257240199, Int.ofNat 21331992068645, Int.negSucc 23168839544314, Int.ofNat 24267809805716, Int.negSucc 25929354673814, Int.ofNat 26135766767113,
    Int.negSucc 26197190561346, Int.ofNat 23939574453706, Int.negSucc 20885824173505, Int.ofNat 15061134259958, Int.negSucc 8533790789851, Int.ofNat 68571941968, Int.ofNat 7595083511553, Int.negSucc 14702950679943,
    Int.ofNat 18588930277329, Int.negSucc 19132050351193, Int.ofNat 15540153407971, Int.negSucc 8419545384673, Int.ofNat 214911178613, Int.ofNat 8041352078075, Int.negSucc 12098686955065, Int.ofNat 13016159054204,
    Int.negSucc 8324725299305, Int.ofNat 2493715179495, Int.ofNat 4084467799062, Int.negSucc 7268980739738, Int.ofNat 6794573679193, Int.negSucc 3618795785140, Int.negSucc 1190635682183, Int.ofNat 3503952835598,
    Int.negSucc 4213228328876, Int.ofNat 1563181272165, Int.ofNat 904713985432, Int.negSucc 2893179001985, Int.ofNat 2555145318492, Int.negSucc 895245805205, Int.negSucc 760004549825, Int.ofNat 2248948645286,
    Int.negSucc 1277478439779, Int.ofNat 1203557089883, Int.ofNat 403585069723, Int.negSucc 959492285303, Int.ofNat 370728290457, Int.negSucc 1244841733003, Int.negSucc 273306989304, Int.ofNat 120384138906,
    Int.ofNat 135843944125, Int.ofNat 97356930430, Int.ofNat 511849326422, Int.ofNat 1001839015415, Int.negSucc 1124033878596, Int.ofNat 798401899744, Int.ofNat 389225270891, Int.negSucc 3063282079789,
    Int.ofNat 703050524614, Int.ofNat 1669611782560, Int.negSucc 662739689480, Int.ofNat 515063725438, Int.negSucc 434997483726, Int.negSucc 770670894746, Int.ofNat 600335084749, Int.ofNat 230395660568,
    Int.ofNat 99552222672, Int.ofNat 131542342857, Int.negSucc 32952020201, Int.ofNat 10257239632, Int.negSucc 4286627978, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9307695276921, Int.negSucc 19003612815360, Int.ofNat 17960585847174, Int.negSucc 17605204897241, Int.ofNat 15706543208527, Int.negSucc 14265514616507, Int.ofNat 11157253675361, Int.negSucc 8265347776692,
    Int.ofNat 3798419549004, Int.ofNat 459739362499, Int.negSucc 5658141860405, Int.ofNat 10159677803349, Int.negSucc 14231257713412, Int.ofNat 16679834317262, Int.negSucc 16996701280584, Int.ofNat 15119958022268,
    Int.negSucc 10335370715514, Int.ofNat 4451161862005, Int.ofNat 2927707649686, Int.negSucc 8368565194608, Int.ofNat 12417941002013, Int.negSucc 11959454470578, Int.ofNat 9014292403820, Int.negSucc 2918918230059,
    Int.negSucc 2884220707197, Int.ofNat 7245690553111, Int.negSucc 8114983070134, Int.ofNat 5570861877983, Int.negSucc 1173484518075, Int.negSucc 3357959040566, Int.ofNat 5182583705971, Int.negSucc 4682612236082,
    Int.ofNat 1022706765589, Int.ofNat 1888594064276, Int.negSucc 4413260367847, Int.ofNat 3510192871644, Int.negSucc 1132273713207, Int.negSucc 1240996286973, Int.ofNat 3650172046716, Int.negSucc 2258676246757,
    Int.ofNat 1342616344329, Int.ofNat 992943521627, Int.negSucc 2168904283239, Int.ofNat 927447118829, Int.negSucc 499178492860, Int.negSucc 1116887592718, Int.ofNat 429751917380, Int.ofNat 460463484292,
    Int.negSucc 1094504017088, Int.ofNat 824880125832, Int.ofNat 1975017450381, Int.negSucc 1580391127644, Int.ofNat 545727429057, Int.ofNat 572479869452, Int.negSucc 2518741691365, Int.ofNat 564323708163,
    Int.ofNat 401481322132, Int.negSucc 236560675422, Int.ofNat 1566011139454, Int.negSucc 864577317661, Int.negSucc 1054762539149, Int.ofNat 642137866760, Int.ofNat 122085633718, Int.ofNat 204513693898,
    Int.ofNat 199045454597, Int.negSucc 45092284563, Int.ofNat 19904422086, Int.negSucc 8096963958, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1522341998011, Int.negSucc 3370522686706, Int.ofNat 3918403502928, Int.negSucc 5069305452113, Int.ofNat 6415731600841, Int.negSucc 8187172011392, Int.ofNat 10037674100050, Int.negSucc 11931453815306,
    Int.ofNat 13615608014208, Int.negSucc 14720626167330, Int.ofNat 15165946378516, Int.negSucc 14317280772899, Int.ofNat 12458939408863, Int.negSucc 8956363535550, Int.ofNat 4733859148200, Int.ofNat 523622465833,
    Int.negSucc 5163172762271, Int.ofNat 9234772690058, Int.negSucc 10856400782672, Int.ofNat 10586996208286, Int.negSucc 7304108460235, Int.ofNat 2996129403962, Int.ofNat 2355465513137, Int.negSucc 5779154773691,
    Int.ofNat 7490553521704, Int.negSucc 5738005707691, Int.ofNat 2319553091078, Int.ofNat 1794393150728, Int.negSucc 4893482138393, Int.ofNat 4707192277951, Int.negSucc 3226209536306, Int.negSucc 1146704784765,
    Int.ofNat 3310214030157, Int.negSucc 4724338829885, Int.ofNat 3014006688328, Int.ofNat 321041888841, Int.negSucc 2267029158973, Int.ofNat 4046710169535, Int.negSucc 2025719620393, Int.ofNat 246351005399,
    Int.ofNat 1673902526840, Int.negSucc 2047341312287, Int.ofNat 490099599924, Int.ofNat 412324874706, Int.negSucc 1347840012376, Int.negSucc 466409570343, Int.ofNat 990318194729, Int.negSucc 1130128895035,
    Int.ofNat 488779445068, Int.ofNat 2443333020217, Int.negSucc 1399284741643, Int.ofNat 76431525752, Int.ofNat 363153153066, Int.negSucc 1393604182102, Int.ofNat 547548498411, Int.negSucc 1241307735229,
    Int.ofNat 167084872120, Int.ofNat 2557190231810, Int.negSucc 1196012775791, Int.negSucc 1102470096974, Int.ofNat 557995941336, Int.negSucc 116513886918, Int.ofNat 357527141868, Int.ofNat 279490318193,
    Int.negSucc 54966274771, Int.ofNat 36881709684, Int.negSucc 14662069871, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7217266094283, Int.ofNat 14257161511082, Int.negSucc 14436996295207, Int.ofNat 14212846232629, Int.negSucc 14220014363004, Int.ofNat 13685734055638, Int.negSucc 13146605785047, Int.ofNat 11890643391914,
    Int.negSucc 10348702116309, Int.ofNat 8011827257896, Int.negSucc 5217086987084, Int.ofNat 1883052606683, Int.ofNat 1759462650993, Int.negSucc 5128622403988, Int.ofNat 8261945042353, Int.negSucc 9851704734569,
    Int.ofNat 10645369635046, Int.negSucc 8890077158566, Int.ofNat 6614625349927, Int.negSucc 2102064616050, Int.negSucc 1328830324313, Int.ofNat 5190150842895, Int.negSucc 6202440894830, Int.ofNat 5959959090772,
    Int.negSucc 3385719121199, Int.negSucc 121647034107, Int.ofNat 2629536375303, Int.negSucc 4656009274532, Int.ofNat 3091771760004, Int.negSucc 1551461326171, Int.negSucc 1981492456054, Int.ofNat 3360463101646,
    Int.negSucc 3468369998030, Int.ofNat 1895904980418, Int.ofNat 981782373244, Int.negSucc 2213881689976, Int.ofNat 2974852243059, Int.negSucc 1275408495175, Int.ofNat 51400644822, Int.ofNat 1313492122775,
    Int.negSucc 918656840487, Int.ofNat 34499076429, Int.negSucc 27582842200, Int.negSucc 713428562716, Int.negSucc 1232125939405, Int.ofNat 874228352305, Int.negSucc 162143155579, Int.ofNat 127290882540,
    Int.ofNat 1729310769266, Int.negSucc 768682299727, Int.ofNat 308173050260, Int.negSucc 316147615902, Int.negSucc 553537231662, Int.ofNat 818646897208, Int.negSucc 2572510481447, Int.ofNat 383984764705,
    Int.ofNat 3067975240796, Int.negSucc 1321292367565, Int.negSucc 751325290496, Int.ofNat 313269852858, Int.negSucc 502855317022, Int.ofNat 554345630144, Int.ofNat 359888637507, Int.negSucc 55956990667,
    Int.ofNat 65320968347, Int.negSucc 25465700302, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r3_e0_p5 : List (List Int) := [
  [
    Int.ofNat 2292152464044, Int.negSucc 4402239523311, Int.ofNat 4002198916247, Int.negSucc 3193884278355, Int.ofNat 2230901729134, Int.negSucc 748777565733, Int.negSucc 715475321832, Int.ofNat 2812512383711,
    Int.negSucc 4531273118681, Int.ofNat 6908077564873, Int.negSucc 8297829140258, Int.ofNat 10223228755214, Int.negSucc 10374536175962, Int.ofNat 10872964417228, Int.negSucc 8965059401308, Int.ofNat 7438405424020,
    Int.negSucc 3595309279301, Int.ofNat 700764171830, Int.ofNat 3320724399031, Int.negSucc 5484947056558, Int.ofNat 6983990195985, Int.negSucc 6417294281220, Int.ofNat 4213417690962, Int.negSucc 1498591778774,
    Int.negSucc 2080520129006, Int.ofNat 3600660036606, Int.negSucc 4681725271875, Int.ofNat 2821527706858, Int.negSucc 874613929273, Int.negSucc 1969701380070, Int.ofNat 3267292818795, Int.negSucc 3306793984426,
    Int.ofNat 1833953777570, Int.ofNat 330363078318, Int.negSucc 1725517824024, Int.ofNat 2740101263102, Int.negSucc 1502248054750, Int.ofNat 1161943702007, Int.ofNat 597860614263, Int.negSucc 810850183743,
    Int.ofNat 534517271450, Int.negSucc 1287866339391, Int.negSucc 196685094615, Int.negSucc 648787572661, Int.ofNat 89496119033, Int.ofNat 416055929432, Int.ofNat 398841228467, Int.ofNat 417963350470,
    Int.negSucc 327136100167, Int.ofNat 1451101901521, Int.negSucc 1121919700367, Int.negSucc 585031773687, Int.ofNat 1289349724052, Int.negSucc 3034795779927, Int.ofNat 383696607644, Int.ofNat 2785254384900,
    Int.negSucc 1207742269942, Int.ofNat 76893253348, Int.negSucc 86002955290, Int.negSucc 1011891479821, Int.ofNat 774812233602, Int.ofNat 415416261187, Int.negSucc 37694398103, Int.ofNat 110675872884,
    Int.negSucc 42442833836, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4579943320490, Int.negSucc 8671104190154, Int.ofNat 9408500522469, Int.negSucc 9121865357109, Int.ofNat 10019593631673, Int.negSucc 9755047015472, Int.ofNat 10573117421126, Int.negSucc 10014375701209,
    Int.ofNat 10363573933448, Int.negSucc 9108812249205, Int.ofNat 8549464737481, Int.negSucc 6297102577512, Int.ofNat 4609230880566, Int.negSucc 1505421231194, Int.negSucc 917282642678, Int.ofNat 3948838275552,
    Int.negSucc 5903834063651, Int.ofNat 7313878299493, Int.negSucc 7321926706688, Int.ofNat 5987909283214, Int.negSucc 3673031419092, Int.ofNat 375447176383, Int.ofNat 2435948564598, Int.negSucc 4886517957222,
    Int.ofNat 5267366683061, Int.negSucc 4583100858025, Int.ofNat 1775038174573, Int.ofNat 748578749536, Int.negSucc 3729509682201, Int.ofNat 4333506002903, Int.negSucc 4080583761872, Int.ofNat 1802221743717,
    Int.ofNat 928834972237, Int.negSucc 2456752853753, Int.ofNat 4033876653279, Int.negSucc 2207492047288, Int.ofNat 1403335622100, Int.ofNat 934041612798, Int.negSucc 2111819743352, Int.ofNat 1358917376094,
    Int.negSucc 1483256538666, Int.negSucc 630304800707, Int.ofNat 606368022538, Int.negSucc 443925602190, Int.negSucc 306063289981, Int.ofNat 1177151636356, Int.negSucc 186001397762, Int.negSucc 524840114664,
    Int.ofNat 2718386724231, Int.negSucc 1543580995936, Int.negSucc 1294895244979, Int.ofNat 1641728540167, Int.negSucc 2582005586448, Int.ofNat 311673188156, Int.ofNat 1704395033816, Int.negSucc 931859837894,
    Int.ofNat 1302742786075, Int.negSucc 580330622233, Int.negSucc 1560073208996, Int.ofNat 980916349884, Int.ofNat 408336672682, Int.ofNat 13751520927, Int.ofNat 179531862782, Int.negSucc 67908534138,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3017350490902, Int.ofNat 6265674738559, Int.negSucc 5746355130859, Int.ofNat 5669267407775, Int.negSucc 4817323230281, Int.ofNat 4359862339234, Int.negSucc 3102114656778, Int.ofNat 2200825682617,
    Int.negSucc 523460787253, Int.negSucc 758868602701, Int.ofNat 2673889398620, Int.negSucc 4004015731760, Int.ofNat 5658221208117, Int.negSucc 6376696275938, Int.ofNat 7009246751457, Int.negSucc 6363131247605,
    Int.ofNat 5364123930030, Int.negSucc 3140519377556, Int.ofNat 760974422817, Int.ofNat 2010393157871, Int.negSucc 4276056221668, Int.ofNat 5470020414773, Int.negSucc 5751023496470, Int.ofNat 3845971616901,
    Int.negSucc 1916341809678, Int.negSucc 1862878056611, Int.ofNat 3616787646447, Int.negSucc 5646529488433, Int.ofNat 4650560736188, Int.negSucc 2792970370231, Int.ofNat 84365776090, Int.ofNat 3235168800110,
    Int.negSucc 3720370181658, Int.ofNat 4428243886475, Int.negSucc 1705590248820, Int.negSucc 174151302665, Int.ofNat 2024720478458, Int.negSucc 2824054710223, Int.ofNat 1205971015967, Int.negSucc 242704559444,
    Int.negSucc 1454657067767, Int.ofNat 821994593696, Int.negSucc 50826477445, Int.negSucc 1549942807456, Int.ofNat 1654663937805, Int.ofNat 493289506295, Int.negSucc 1129675836357, Int.ofNat 3063098290376,
    Int.negSucc 1368185253515, Int.negSucc 1846538241343, Int.ofNat 1568624338538, Int.negSucc 1758969239352, Int.ofNat 406219597533, Int.ofNat 202524240657, Int.negSucc 657031697726, Int.ofNat 2665907885117,
    Int.negSucc 1065042977235, Int.negSucc 2006006009904, Int.ofNat 1121189243127, Int.ofNat 290716385818, Int.ofNat 114354895282, Int.ofNat 279001179382, Int.negSucc 104347259774, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1222045652872, Int.ofNat 3004408398086, Int.negSucc 2680926381404, Int.ofNat 3479014987765, Int.negSucc 3340102479352, Int.ofNat 4315297127304, Int.negSucc 4242197187942, Int.ofNat 5240221983093,
    Int.negSucc 5024777921545, Int.ofNat 5771655046585, Int.negSucc 5129547769574, Int.ofNat 5268043139621, Int.negSucc 3953360632426, Int.ofNat 3208359264570, Int.negSucc 1266326189146, Int.negSucc 263114263505,
    Int.ofNat 2210102187627, Int.negSucc 3824787241215, Int.ofNat 4596183179095, Int.negSucc 5225141784326, Int.ofNat 3800289387237, Int.negSucc 2895886256220, Int.negSucc 341096777638, Int.ofNat 1862311571908,
    Int.negSucc 4619472135982, Int.ofNat 4809694286148, Int.negSucc 4578468100129, Int.ofNat 2708129596231, Int.ofNat 248891802956, Int.negSucc 2098030057660, Int.ofNat 4367630412741, Int.negSucc 3553511905942,
    Int.ofNat 2762635331930, Int.negSucc 165627469374, Int.negSucc 1513479182939, Int.ofNat 2283381090646, Int.negSucc 1798202358926, Int.ofNat 168352416780, Int.ofNat 648308986925, Int.negSucc 1498061053671,
    Int.negSucc 338752786622, Int.ofNat 770802506011, Int.negSucc 1790398697224, Int.ofNat 1313946733883, Int.ofNat 1599270687454, Int.negSucc 1453951598289, Int.ofNat 2264735399120, Int.negSucc 916366119636,
    Int.negSucc 1487730916480, Int.ofNat 1055110854884, Int.negSucc 1361882313288, Int.ofNat 826100956382, Int.negSucc 1099990737622, Int.negSucc 553265339704, Int.ofNat 3785571036777, Int.negSucc 1423614700448,
    Int.negSucc 2176226664838, Int.ofNat 1142837863349, Int.ofNat 12199108116, Int.ofNat 279029133562, Int.ofNat 415621560418, Int.negSucc 154036431095, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2308932822979, Int.negSucc 4008401289969, Int.ofNat 4558066464849, Int.negSucc 3902759732450, Int.ofNat 4320074463132, Int.negSucc 3584204936403, Int.ofNat 3742565074521, Int.negSucc 2869306805693,
    Int.ofNat 2619339704683, Int.negSucc 1585837642091, Int.ofNat 831906285896, Int.ofNat 259005662364, Int.negSucc 1438020013350, Int.ofNat 2265028057624, Int.negSucc 3512328921627, Int.ofNat 3549675484756,
    Int.negSucc 4286470092949, Int.ofNat 3072171682497, Int.negSucc 2847590237649, Int.ofNat 510939843008, Int.ofNat 467221010480, Int.negSucc 2815534225071, Int.ofNat 3515781105993, Int.negSucc 4251839069129,
    Int.ofNat 3621413793218, Int.negSucc 2109173789636, Int.ofNat 447272572648, Int.ofNat 1830531976542, Int.negSucc 2701951496290, Int.ofNat 3432031396075, Int.negSucc 2260098243202, Int.ofNat 1280774778047,
    Int.ofNat 632798013334, Int.negSucc 1061156086022, Int.ofNat 1461123642871, Int.negSucc 653169581315, Int.negSucc 376722133846, Int.negSucc 56263588384, Int.negSucc 698548148993, Int.negSucc 1296404834018,
    Int.ofNat 987905727808, Int.negSucc 733146026760, Int.ofNat 599485779914, Int.ofNat 1786849041380, Int.negSucc 1114647352173, Int.ofNat 1238226442554, Int.negSucc 775718693933, Int.negSucc 266384300181,
    Int.ofNat 451471742995, Int.negSucc 1874892708193, Int.ofNat 1505889277798, Int.negSucc 1651878225211, Int.negSucc 696389181050, Int.ofNat 4300885692440, Int.negSucc 1577034412721, Int.negSucc 1915929276526,
    Int.ofNat 1009916529234, Int.negSucc 467310371892, Int.ofNat 517158893498, Int.ofNat 593796477386, Int.negSucc 218516797600, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 408835182284, Int.ofNat 640448098925, Int.negSucc 641674549701, Int.ofNat 252696730953, Int.negSucc 112796252074, Int.negSucc 515815646705, Int.ofNat 749333051607, Int.negSucc 1605864450607,
    Int.ofNat 1841959215108, Int.negSucc 2827468965421, Int.ofNat 2899060203952, Int.negSucc 3790144045952, Int.ofNat 3456571008590, Int.negSucc 3932476934738, Int.ofNat 2970052772634, Int.negSucc 2764345054868,
    Int.ofNat 1168325200265, Int.negSucc 333655058315, Int.negSucc 1465825693084, Int.ofNat 2365836104631, Int.negSucc 3536117889068, Int.ofNat 3639524829969, Int.negSucc 3461965434700, Int.ofNat 2354109469883,
    Int.negSucc 981810589912, Int.negSucc 588577397617, Int.ofNat 2014933223731, Int.negSucc 2508412134399, Int.ofNat 2966002907416, Int.negSucc 1672327755005, Int.ofNat 1447534917398, Int.ofNat 425738185478,
    Int.negSucc 437274817665, Int.ofNat 1010979888112, Int.negSucc 1114965067787, Int.ofNat 57786988044, Int.negSucc 1118160708301, Int.negSucc 213727736297, Int.negSucc 757585580022, Int.ofNat 438557938007,
    Int.ofNat 234657313634, Int.ofNat 412576641090, Int.ofNat 802427989153, Int.negSucc 505865505358, Int.ofNat 1165405911557, Int.negSucc 1238859478755, Int.ofNat 929715358442, Int.ofNat 234818266807,
    Int.negSucc 3090322192796, Int.ofNat 2159678187043, Int.negSucc 1290802532607, Int.negSucc 1008501517958, Int.ofNat 4039944807474, Int.negSucc 1527767185834, Int.negSucc 1152043780723, Int.ofNat 722173168835,
    Int.negSucc 1162277985807, Int.ofNat 827647292986, Int.ofNat 813985346824, Int.negSucc 297977451273, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2024272853078, Int.ofNat 3880001705266, Int.negSucc 4128173343571, Int.ofNat 4021807063355, Int.negSucc 4320660049723, Int.ofNat 4211916689434, Int.negSucc 4482569391516, Int.ofNat 4257081430570,
    Int.negSucc 4372976637793, Int.ofNat 3876287312036, Int.negSucc 3692180848909, Int.ofNat 2775253406632, Int.negSucc 2205314145030, Int.ofNat 823162571557, Int.ofNat 35142533784, Int.negSucc 1693596303603,
    Int.ofNat 2460249165930, Int.negSucc 3907143283704, Int.ofNat 3994619989952, Int.negSucc 4590383169407, Int.ofNat 3581193108691, Int.negSucc 2946226406120, Int.ofNat 1141639996761, Int.ofNat 414159920328,
    Int.negSucc 1817455623137, Int.ofNat 3343583611854, Int.negSucc 3027092210681, Int.ofNat 3651983725143, Int.negSucc 1586049868891, Int.ofNat 1252886415556, Int.ofNat 793563875042, Int.negSucc 1482562693432,
    Int.ofNat 1527023511872, Int.negSucc 2103089183980, Int.ofNat 288978536523, Int.negSucc 689700274784, Int.negSucc 690728218462, Int.ofNat 400085139004, Int.ofNat 93637666788, Int.negSucc 203262548500,
    Int.ofNat 990120353900, Int.negSucc 145276422462, Int.negSucc 419258782809, Int.ofNat 2280830112038, Int.negSucc 1983248360954, Int.ofNat 1106071364375, Int.ofNat 626495137140, Int.negSucc 4229324826391,
    Int.ofNat 2457764994028, Int.negSucc 364809869633, Int.negSucc 1288123376121, Int.ofNat 3134026286644, Int.negSucc 1373197269672, Int.ofNat 54647538212, Int.ofNat 326769527914, Int.negSucc 2047751380896,
    Int.ofNat 1194939682528, Int.ofNat 1071029934689, Int.negSucc 390681547225, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1508251646929, Int.negSucc 3246638000672, Int.ofNat 2846461078417, Int.negSucc 2930613429387, Int.ofNat 2308090212954, Int.negSucc 2247147212987, Int.ofNat 1334566761262, Int.negSucc 1128479741305,
    Int.negSucc 121714720280, Int.ofNat 433722256754, Int.negSucc 1987482370972, Int.ofNat 2276627344899, Int.negSucc 3943711222655, Int.ofNat 3962824053039, Int.negSucc 5355266141226, Int.ofNat 4792526635267,
    Int.negSucc 5396290822141, Int.ofNat 4069941638570, Int.negSucc 3493295001704, Int.ofNat 1650110693755, Int.ofNat 15793602186, Int.negSucc 1534368144625, Int.ofNat 3520352106318, Int.negSucc 3614093039775,
    Int.ofNat 4798920965262, Int.negSucc 3041182471677, Int.ofNat 2797839426530, Int.negSucc 271491433137, Int.negSucc 863108036312, Int.ofNat 2059550136001, Int.negSucc 2814500758885, Int.ofNat 1625881288836,
    Int.negSucc 1438191258074, Int.negSucc 613950191106, Int.ofNat 777438601184, Int.negSucc 1225305908969, Int.ofNat 286769447899, Int.ofNat 755072245803, Int.negSucc 1540739070629, Int.ofNat 1545245745184,
    Int.ofNat 271996959028, Int.negSucc 1181607834000, Int.ofNat 3573923806111, Int.negSucc 2337904287341, Int.ofNat 46157011937, Int.ofNat 1388574712164, Int.negSucc 4514276737006, Int.ofNat 2265589240234,
    Int.ofNat 451843711546, Int.negSucc 1327504413733, Int.ofNat 2004117967810, Int.negSucc 1273731324585, Int.ofNat 1494089616041, Int.negSucc 84341454138, Int.negSucc 3052428713815, Int.ofNat 1587698768537,
    Int.ofNat 1353119991169, Int.negSucc 492598472588, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 1501155003197, Int.negSucc 3978182219971, Int.ofNat 3158901296166, Int.negSucc 4296117215999, Int.ofNat 3598781375426, Int.negSucc 4859760956664, Int.ofNat 4220272230802, Int.negSucc 5501708592521,
    Int.ofNat 4821942369202, Int.negSucc 5931685769409, Int.ofNat 5085653574797, Int.negSucc 5745152821152, Int.ofNat 4619414287241, Int.negSucc 4528606535047, Int.ofNat 3115573916552, Int.negSucc 2106427076226,
    Int.ofNat 631509316712, Int.ofNat 1123994517170, Int.negSucc 2138892935190, Int.ofNat 4011239258840, Int.negSucc 3914114877283, Int.ofNat 5010472195211, Int.negSucc 3504741647756, Int.ofNat 3261145140152,
    Int.negSucc 959696620508, Int.negSucc 223233726029, Int.ofNat 1837046776826, Int.negSucc 2691550784855, Int.ofNat 2383440231522, Int.negSucc 2016378792915, Int.ofNat 258555732380, Int.ofNat 513053548252,
    Int.negSucc 1704422644966, Int.ofNat 1056332087773, Int.negSucc 595853766084, Int.negSucc 1339148044400, Int.ofNat 1907077598935, Int.negSucc 1985578195883, Int.ofNat 1160414368779, Int.ofNat 1955512473644,
    Int.negSucc 2254209194723, Int.ofNat 3767698967459, Int.negSucc 1912836402334, Int.negSucc 1461836620788, Int.ofNat 1999792546198, Int.negSucc 3776081993991, Int.ofNat 1766223510043, Int.ofNat 565030265936,
    Int.negSucc 1054511792323, Int.ofNat 1202866356531, Int.negSucc 1382469170307, Int.ofNat 2844164209060, Int.negSucc 394290730124, Int.negSucc 4063011664082, Int.ofNat 1961413337460, Int.ofNat 1641886561164,
    Int.negSucc 597406658245, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2525482283231, Int.ofNat 4462577213018, Int.negSucc 4961455824448, Int.ofNat 4316998874116, Int.negSucc 4656125546748, Int.ofNat 3958725060221, Int.negSucc 4034396604328, Int.ofNat 3272151514739,
    Int.negSucc 2967582446870, Int.ofNat 2141310576233, Int.negSucc 1373941942746, Int.ofNat 539556093805, Int.ofNat 662878394534, Int.negSucc 1348461026361, Int.ofNat 2768096209197, Int.negSucc 3035062639724,
    Int.ofNat 4248183291352, Int.negSucc 3797190433077, Int.ofNat 4315927305678, Int.negSucc 3034027491521, Int.ofNat 2634920953995, Int.negSucc 859210582295, Int.negSucc 78010379836, Int.ofNat 1518111907641,
    Int.negSucc 2074699633635, Int.ofNat 2325261893715, Int.negSucc 1817905257500, Int.ofNat 826476261653, Int.ofNat 178521141324, Int.negSucc 1356819334711, Int.ofNat 1186954642031, Int.negSucc 1430241515836,
    Int.negSucc 594607590010, Int.ofNat 961139100505, Int.negSucc 2617167022625, Int.ofNat 2283366313072, Int.negSucc 660416433474, Int.negSucc 120126314715, Int.ofNat 3430942747863, Int.negSucc 2765598437150,
    Int.ofNat 2600373346510, Int.negSucc 982000253363, Int.negSucc 2300043352406, Int.ofNat 2089449560511, Int.negSucc 2618247288617, Int.ofNat 1354620621130, Int.negSucc 152762304959, Int.negSucc 609074132572,
    Int.ofNat 1171863421993, Int.negSucc 1765900960981, Int.ofNat 3756406899491, Int.negSucc 494468474696, Int.negSucc 4941349303188, Int.ofNat 2265198052650, Int.ofNat 1913924944789, Int.negSucc 696974434619,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5186337994, Int.ofNat 147830286316, Int.negSucc 144112680181, Int.ofNat 436563017235, Int.negSucc 538239491367, Int.ofNat 993670234860, Int.negSucc 1160800430171, Int.ofNat 1757546491105,
    Int.negSucc 1926061684084, Int.ofNat 2591442785457, Int.negSucc 2659954408760, Int.ofNat 3258079370757, Int.negSucc 3089107043400, Int.ofNat 3442708799023, Int.negSucc 2899763155556, Int.ofNat 2871383393118,
    Int.negSucc 1905250720404, Int.ofNat 1531026287457, Int.negSucc 289301357225, Int.negSucc 119661969699, Int.ofNat 1251997444445, Int.negSucc 1207829410157, Int.ofNat 1759427788808, Int.negSucc 1010944433757,
    Int.ofNat 771911169770, Int.ofNat 181788247837, Int.negSucc 891446360985, Int.ofNat 858696791166, Int.negSucc 1423606667437, Int.negSucc 305109198904, Int.ofNat 97507364083, Int.negSucc 2280439625699,
    Int.ofNat 1986466254927, Int.negSucc 2004370365151, Int.ofNat 1431804634672, Int.ofNat 1308616979659, Int.negSucc 1327871200498, Int.ofNat 3470020020028, Int.negSucc 2417644940607, Int.ofNat 1086464923869,
    Int.negSucc 223768722241, Int.negSucc 2016696752289, Int.ofNat 1765519281092, Int.negSucc 1982600613513, Int.ofNat 1357129130624, Int.negSucc 1246650025543, Int.negSucc 294257475666, Int.ofNat 2028134641645,
    Int.negSucc 2355011610322, Int.ofNat 3963980803976, Int.negSucc 320505634324, Int.negSucc 5551636355445, Int.ofNat 2451649349291, Int.ofNat 2143709273946, Int.negSucc 782318242939, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1089664557039, Int.negSucc 2187755890407, Int.ofNat 2210362656691, Int.negSucc 2230552706075, Int.ofNat 2284726578037, Int.negSucc 2276229859871, Int.ofNat 2347035870868, Int.negSucc 2247281339117,
    Int.ofNat 2311464851877, Int.negSucc 2041127396469, Int.ofNat 2083091110185, Int.negSucc 1565440477843, Int.ofNat 1604006314639, Int.negSucc 803853792443, Int.ofNat 919542342549, Int.ofNat 104747833345,
    Int.ofNat 226171674117, Int.ofNat 834903103093, Int.negSucc 175513156748, Int.ofNat 987291316200, Int.negSucc 86457758759, Int.ofNat 390435953482, Int.ofNat 301120788752, Int.negSucc 566512942508,
    Int.ofNat 342549496621, Int.negSucc 979964240713, Int.negSucc 528618836194, Int.negSucc 179760517534, Int.negSucc 1877013892542, Int.ofNat 1276104989949, Int.negSucc 2127534205023, Int.ofNat 1712345732148,
    Int.negSucc 258440181392, Int.ofNat 222732601958, Int.ofNat 2191329305693, Int.negSucc 1702096977112, Int.ofNat 2431863169432, Int.negSucc 1770135883095, Int.ofNat 468371220908, Int.negSucc 49875095792,
    Int.negSucc 1246280442531, Int.ofNat 1539802457164, Int.negSucc 2426768222890, Int.ofNat 1770639445983, Int.negSucc 1924181807222, Int.negSucc 416532185212, Int.ofNat 3489385416598, Int.negSucc 2955506720488,
    Int.ofNat 3372372959059, Int.ofNat 122329320058, Int.negSucc 5790910952266, Int.ofNat 2487363588549, Int.ofNat 2307453317619, Int.negSucc 844903702375, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 693953744471, Int.ofNat 1858647400072, Int.negSucc 1354696461174, Int.ofNat 1835684651386, Int.negSucc 1248331199582, Int.ofNat 1775544600114, Int.negSucc 1053022966172, Int.ofNat 1655908712214,
    Int.negSucc 757493552714, Int.ofNat 1458749860702, Int.negSucc 376896216865, Int.ofNat 1186631536425, Int.ofNat 23877505311, Int.ofNat 873926484777, Int.ofNat 323957829069, Int.ofNat 576628557644,
    Int.ofNat 384921887425, Int.ofNat 327986138979, Int.ofNat 148831465249, Int.ofNat 77678274016, Int.negSucc 244458014987, Int.negSucc 313753500963, Int.negSucc 443066050137, Int.negSucc 936494432463,
    Int.negSucc 105986548343, Int.negSucc 1585196510272, Int.ofNat 695386918802, Int.negSucc 1697747835061, Int.ofNat 1299018111989, Int.negSucc 817084168547, Int.ofNat 941773800518, Int.ofNat 698001348256,
    Int.negSucc 347591435034, Int.ofNat 1770690495091, Int.negSucc 1545949288235, Int.ofNat 1787898698161, Int.negSucc 1576519529321, Int.ofNat 917313518448, Int.negSucc 174563907652, Int.negSucc 1159052053357,
    Int.ofNat 1888092832349, Int.negSucc 3658261716850, Int.ofNat 2217821156780, Int.negSucc 1521386400337, Int.negSucc 1102194214671, Int.ofNat 4982003934808, Int.negSucc 3318192743789, Int.ofNat 2096660838282,
    Int.ofNat 754977520582, Int.negSucc 5614044794718, Int.ofNat 2361143040430, Int.ofNat 2387130330941, Int.negSucc 878037180899, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 889841345688, Int.negSucc 586711401949, Int.ofNat 1742513205827, Int.negSucc 511156029663, Int.ofNat 1626998184451, Int.negSucc 364744022675, Int.ofNat 1423712403362, Int.negSucc 162142422545,
    Int.ofNat 1125181470794, Int.ofNat 64117941105, Int.ofNat 736240392748, Int.ofNat 259349856313, Int.ofNat 283185643647, Int.ofNat 355779179853, Int.negSucc 184657845546, Int.ofNat 303673446902,
    Int.negSucc 605893727578, Int.ofNat 120470668125, Int.negSucc 927362989651, Int.negSucc 72763272417, Int.negSucc 1119434909818, Int.negSucc 82082740825, Int.negSucc 1171508743620, Int.ofNat 225847881789,
    Int.negSucc 1073460078354, Int.ofNat 743595602114, Int.negSucc 806030348863, Int.ofNat 1064561902083, Int.negSucc 332908325559, Int.ofNat 703253610211, Int.ofNat 431918341893, Int.negSucc 455826090283,
    Int.ofNat 1524738392092, Int.negSucc 1765191648141, Int.ofNat 2365276046516, Int.negSucc 1884050969633, Int.ofNat 1304318169813, Int.ofNat 137409821789, Int.negSucc 2407192336797, Int.ofNat 2800468139078,
    Int.negSucc 4682497860053, Int.ofNat 2167982352868, Int.ofNat 92268977996, Int.negSucc 2198283927740, Int.ofNat 5883348497231, Int.negSucc 3240065275613, Int.ofNat 429148709077, Int.ofNat 1444635192126,
    Int.negSucc 5045441099380, Int.ofNat 2087346285807, Int.ofNat 2373720274668, Int.negSucc 878037180899, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 273795165013, Int.negSucc 55786892025, Int.ofNat 567597949964, Int.negSucc 154772962716, Int.ofNat 619173634620, Int.negSucc 339283692072, Int.ofNat 676809855347, Int.negSucc 579040243259,
    Int.ofNat 699159604629, Int.negSucc 823423708667, Int.ofNat 636403388875, Int.negSucc 1004113035949, Int.ofNat 449633662732, Int.negSucc 1051818172509, Int.ofNat 144164884083, Int.negSucc 931468432817,
    Int.negSucc 193869798746, Int.negSucc 686990348574, Int.negSucc 388226140870, Int.negSucc 463827515319, Int.negSucc 234794454829, Int.negSucc 457472750369, Int.ofNat 341766487447, Int.negSucc 751216886504,
    Int.ofNat 1096463482020, Int.negSucc 1096306264422, Int.ofNat 1418646994319, Int.negSucc 855633954273, Int.ofNat 662169660407, Int.ofNat 551669975238, Int.negSucc 1128376828722, Int.ofNat 2648581418997,
    Int.negSucc 2630726059639, Int.ofNat 3282032406574, Int.negSucc 1882860293880, Int.ofNat 288401043899, Int.ofNat 1349887652838, Int.negSucc 4474605987839, Int.ofNat 3698644517724, Int.negSucc 4462497968119,
    Int.ofNat 1283962117533, Int.ofNat 2412425553313, Int.negSucc 3320209806267, Int.ofNat 5782362789541, Int.negSucc 2650253739413, Int.negSucc 1250967720242, Int.ofNat 2042507601452, Int.negSucc 4173612269518,
    Int.ofNat 1703216824351, Int.ofNat 2268880192817, Int.negSucc 844903702375, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 675114002597, Int.ofNat 952230786593, Int.negSucc 1372473883421, Int.ofNat 954680472820, Int.negSucc 1435560849453, Int.ofNat 960129036290, Int.negSucc 1531251590301, Int.ofNat 976731142214,
    Int.negSucc 1654639313541, Int.ofNat 1032141037593, Int.negSucc 1815241578975, Int.ofNat 1183012320429, Int.negSucc 2043944459851, Int.ofNat 1506326974565, Int.negSucc 2380003655885, Int.ofNat 2049628772460,
    Int.negSucc 2817264102503, Int.ofNat 2726078779891, Int.negSucc 3203205349267, Int.ofNat 3186705118361, Int.negSucc 3138310153907, Int.ofNat 2792636337988, Int.negSucc 2013752504212, Int.ofNat 888140980896,
    Int.ofNat 620881717599, Int.negSucc 2514261792616, Int.ofNat 4318505830605, Int.negSucc 5954411785926, Int.ofNat 7086443306011, Int.negSucc 6616986942885, Int.ofNat 5934804029166, Int.negSucc 2339857449974,
    Int.negSucc 452367864465, Int.ofNat 5082783024168, Int.negSucc 8273741390718, Int.ofNat 9037774275172, Int.negSucc 9315577891351, Int.ofNat 3856042618843, Int.ofNat 213398378627, Int.negSucc 6217906348146,
    Int.ofNat 10417873365629, Int.negSucc 8663635005668, Int.ofNat 6750072003732, Int.negSucc 161724929289, Int.negSucc 5488280509274, Int.ofNat 5729392982063, Int.negSucc 5678202897904, Int.ofNat 1858279579866,
    Int.ofNat 2084612561431, Int.negSucc 782318242939, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_HH_4_r3_e0_M : List (List Int) := c2_HH_4_r3_e0_p0 ++ c2_HH_4_r3_e0_p1 ++ c2_HH_4_r3_e0_p2 ++ c2_HH_4_r3_e0_p3 ++ c2_HH_4_r3_e0_p4 ++ c2_HH_4_r3_e0_p5 ++ c2_HH_4_r3_e0_p6
private def c2_HH_4_r3_e0 : List (List Int) × Nat := (c2_HH_4_r3_e0_M, 117263971906083432)
private def c2_HH_4_r3 : List (List (List Int) × Nat) := [c2_HH_4_r3_e0]

private def c2_HH_4_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x3b9c8c905dff5574c663 0xde6ae0b32d89dc15c876 true 0x7ced0c314eb2fa3c77149a90ad7f2558feabf7611b5639fba03765208ac29d7932200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbc1fe04a57670535d835f962bcaf6710903e976da967b18a1a4ed4169aba95c7bac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b185f998f860e7a7904f5f1240bc62fb2e9617d91fc31b95155ed405790c8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005169edc9d9d5023929ebf44920cb505eed0bc2e7bf04e9fdb06869dec090f79aea350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001675e63d4d3b7fdb35257b2d8fd195481b8a7d124c475151e5fe216669f668890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1ddb244f6a6b95fd98d4d19f477ab5cac0a356f72a71e89abe970726abc658ae300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000748107821a54e5ec9934f4fa2ee73de4c257d71eea267d2302c908972d27b7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a536684bb882e21ad5e132919421ff5eb0c8e0c6d27b028be4b3e329b60edce1b1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7af69fe0455cab710702a69195bdb57beb1d00c78d294d48c77fd0a287d9c1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006446dc7ab74ac2bbc5ef77bf8de06fe62367d7598b304b355a7490de2a57a5d01d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebeb769362041f68ef29724b1ae87e91d4ba6983b975b827d88fa702bf21c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000278ac2103e11b0994e4eddd2aa0c4b16afaf9af0b9f079a8b8b9a6da517a1eab3b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e6fdc483f7bd16c4219ecc3f52f0f9c1e89fc88d650c6f6616bf6eda8f4654000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abd8ca48b5a7612708c95da38e2f32742579e8ba9eeb49a6238be8500a0e7e8f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037aecb742c44172d8efc7428e96d9e49c162ac80920bf52cf1080435c5753e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000217ea2c416b9548dfd8fcbed67207a59535e310ff12a646bfbd973af7db744540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eefbbfcf1f0016ef264a8ac1332cd5b7a3f9307670e061ca2701bead059ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d34ed1b5d5ffcafdda93064b73e1ecf4f12bdb90cf95e3b2d82a439508ba9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dcc02bd1a3e4c61110c84b19a028b369c83ea3ad601f04d2e361973b9880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000866f9ba8186b2a487757f7c3e7227168f768f7311e89caf5c508f18fef6fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006741b5f8dc2c6e3e251d1d39524ab40df1a7544b5ff3f4893da803bdc9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3af6b4c5bb51f1fe16290eb401a0347aa13c9d9b612b4d6a691ada76c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aed16ca88e06932202e7e39821a42fa3e71ce0e9d5bbd95ab2f26db8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba7d8c134d57f724ac67f425e13dc142daa3f58005e39869dd29585a7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e19c09f4feac775152095cde486633317f51b68676e74f34082ff54800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000977b190e3fabdbb401d382b55a5fe31c56686b66be3dce199aa53bd2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e03c57a8bab4aad9351e209dfc07ae15a79d9d879f67c863d9fba2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060bee090685a32bc3cd389f7efca29fadd00bed465c5272b225e4d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acbb678eae15d54efd734844057a636f6470f6d0cb6d1e3911aa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030a9dc3abfe6f349acb5291ef7bd293a683eb74398fe3844d4b52800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006767c208b72aa5b8cc576954a3bfed74e4fca7f9aab5b3e1e42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013412ee385df775e0a1931ebfcd525e76e948661c7d22037600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030121183ebc98b8646935e0241ab32ec335dc825db04dbd40c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f79683223dee1ae8c1b45f9a1b1c2b6674ada9ebb9ff0d5f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001146f1d3b2e7bedbe908824446ccc3ecae1ef2c1226d27f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016ff96d0f25c7d898065c84f9737801227b34449248c1f9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c2b33ec7248e6c08add9864aa0367a8e17a5cd200fe580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000441aee40983e0a1087bc0fd36018ed2caa6438c9d0e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe1039c85f1095abded147729056922bfa11e4fbd440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000986e4332fef7b58b3dd1d5bd0ae82b93f1b11f74db200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000274fcade9960551f682bb984104a7e92a36acd4090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc09b4c67a42953c745ae3b1b9eeed8f2a5cd5b580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000464ed950aacc9254d8f37bfa511540ea99461780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a438468f0fb76e4198aa4f8812ef631e6be70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057714ec2c4b71fcce089a8ba0d7b324b393f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f186fbe0bcc56a34f2b73a5cff8401626c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047999d49129c7b2ec55ce936f6a470d624000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d3e2d301d6c49121c8100fe89df6d304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000238df3d08c3c3985e97a1f8d4e3122c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025739d5c730e37ea778e2d3d0d7a1d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009612c3591dc60039a3c90ff97f1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000558e62cb492db446bee628a10e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a01cc9dafcbcdb6c41f9559000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000394fed6d074a1adc68628d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec2294c778f2ebe66036 0x3efd80979adc9ed1b2d201b39ed41e8bb52db2da999b53cc8e87d6a9310d5258c26400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002987cb4025c404d9112cd94997f4ec2a74772e88042ccbaa387de0ac6c6ff550ddea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059bbcfca98de42e93f0ae286cb139ec3785803458dbc279cdfec1693338e39200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e6777c731a1ef2b4fc36143e3e6c1c95dd8e0237498344e520c92d27663e4b38e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b5f40e2b34d5d6942a00bc9bb69fa77c52cb1d4b2ab44dd61092eed1f9ff3f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afc8a69f7610580bfdd5171803efd51df0e21f2200c66d712b848a0c61750997b540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4f6109f0b518aabefc86f20ed00fa0c8ac28acd7a5237abaeee471afd592900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088785b34362ad1fbc647fdfd842b6eb8764edda1d12b6310773973fed961f2cbeda0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb65a6e3fd0e83004653882bc83bb816a58e4c7af45cad4ba1f91b9bdab4fc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000422e3d6986eae07d1ff8ecb1b191df6c5ffada07ccdbdcf4ff4262f34b3c17469e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c26ffd303a184477ffe87632bfb2fddf20082f1f0139363cb59b044779be873000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001587791f3894e4c475837737c545731685795c422afc55068b4e181c0ac2ba461c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005da437b6ca85f4ce7fbf5d24d8aa11dc72798948e47979da00644624c51b2980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004eeb178dd728a2f1cd0a658c38b30cd128e89ab60fa2dab8d71efa6be87d0e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e24c7f4d6944b89ec80ec8212f0354ac9bb2e7f84372fda2d169a679db2d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2eca6be8305b3772434f7bff400b2710f27a97f8d8a9036829dc051641019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ce354e282a0617b30d9f50b01484afea72d88f8ea7c29db8768bb35b2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a596440383e7a786c03246581fa7c24a0b0c00918acb81c63818c780c0bb20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d6c3cabb7f75062fb344866db351b22a0f7a4dc08c813e3115a56b14860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000282103c41dd7ab4fe21c303b77e291fcfedf9dfa1a9930836cdf8c6f59aa800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c6bdfdbf945214913ee284183ad6ccdaa96b223aa3ec2a72c1e094c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f350c2c8dc9f5c6d65e534cfc85bae0d101b991478879147553d43d0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033531cda58928995c84b90b6a5319c1bafdadf3924a2f1484179901e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b4f8c3243ee0d6beef358b1241c9d17a8fde3465a26067c3cec4ef1fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a11805a99e39256e8e7cc0371caf0ab58a65615f89e334b6e312dac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f2ec22ab69ec2ab24dca35d97dfb6e005c4d97293c89bbf9ee1dcc50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032c807b1e0ea33ea34ab9e04c9b81fa2098296abe7c8063cc10613000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ac6df15d81e48b663cb5f6ba4f0ed4f0616273b2dca48ae60f7a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000227af19d478222485a77191fd428d507bf9c26984643d002360e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e32039a941ddabcc5d7a75a96ea8e25c99633c17c1611f9109000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123204f38153c6b40bfdc69701a06ff9b974aca7929d73abbe7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c38fb2e382cf23bf07b48a477ec2422b1632b9f05401de92e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007717f5bf786bc90829e9b64f09c6ad610598fe8e1735d63f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c18d8def47fb740338d350e1c67828ea13dac988427333be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025872843eda5619b62ec71ba13e03fa66ab5914cb8d159200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028f058b86cde32f284138291668a122e50055aae5fe46580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090323832b2632ff6d938d77ee1dd0bae64881c57f36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069a668b5361401dadf17dd069d6e689f0b5ced633088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f8b282985e75079b6ccabcf814662edc3caba0e4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbeb75c1fc09e028910ebcc6f10faeab64746786f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036de19885b05dcd86957c92fd16cf4ae3f5c3bde000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e9445c6c2db04bb81bf89dfd92a937f2104f28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000524aee9834672fdf6ba1204e43d812e58ab66000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a6cc6de69788881f2c704edc41d54b7e1e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053bad172ff9437e9cf85274ab23c65e633e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8dffb1c19168a5b2c633e3dfc13153700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003612335a9fdbf2ad0e90e936194b6d33e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a055da3da9b5b606a552969da6cad90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013fd07b6c178764da4998d8688554e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fcd9e79a2fd9c5e5fdbf57bc7bbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038e79a484fb2656bc505f67a0a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015b3626ff9aeae004396a80170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003660935102f415124d65a5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8e5f26d2e7c6dc92d6a 0x8cfb394b2149644b61aba10c426a188af1216e46bc9eb95198b0bd708f9c7d99efe0e0fccd8d443689da496a6ea9dd4f92cf0985516 0x419def25ace2dcd50f78c258655f31b5848b8ed81707edd1ecf8e43b2c0673c4a363f4c91471847967cd86ae74617abfaf7cda92fb6,
  BSMonomPM.mk 56 0x42f75d8785d4b016c9fe 0xb84c7a79c437b09b67f2 true 0x27d204d8004747e30c0f6eaef1f23016324d8e8ff4eaf9140fcd6fce134528e7c38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029fe74f4216bf094b5de91f8402b1c4174ea43a591be8a6e093040216cb0556d68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019cf3c07428d03ed3bf70a1c0e983b9c9bdcef5d4e2684fec7df3a3e74c9452debc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bcb167aa7601fbc5fec281e12b8d23e888481d4a3ddb73d87878f99fd9d80fb4bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d322afe01882960951e39cb94dcca34e63a34fdcf05f901b4a64323905b473a08c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054e01f7181626dc73dbbfff6cad35e5e67f98ee06f0d68b0161a94b2be15b8b6b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006974c23e69b5268c7b7bf5b654ac84a09a2174c6c57d1174222dc84026e2706b8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000765bbb49fbf6ba57c7ab75f793eeb39db4c7a312025c31f15b5d009eff4e269f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050659a41730a1cff0c78b3454dc2db8af087276f6af02466d9131bf859dc59acae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c149f306284fbcc78142704c417fc17cd6b85cdb06b7e7ed4be1814b1e84a29f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002646611e7e5c2e9346fdae2f03e0a25134fd3608e1a7dc47e4233e894ac8c85360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb68d15ef9e8df09835e3da25f59cfeb509dc975fbd8f677628d61bed733c4470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c389de18e0d52812f9832bc56aa671d9f01d95afe6d5029c5a93917ea0ff3e740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8d384553c95e17b3b24997599f1d0565a84aa2d6985aff73a9c9517fee7293800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bf8812d8432b9a45fb5ea47150145ee4a90e1f24b139e3e5d4ced3f356f00200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354e8942fdc3883a2ae64df76639ddcdc9592c61f4766e9e9e501bcd0b1e9fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073624706ad92c859d80a9f57212306303dc63e99645466b0c1dfa64b1a48840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e343e716926b7516ddbe5993cb1723f4c587d1a9fb9ff044639c721cb7e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e29c0a0983114e2add365f3fa2c1b9ec7540d93f4b029f4ca4b46f9a1b1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b47e3e7a9660ee14d1bb92c76f8db2c8a155a95cb1b966a67c36e52119600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000153a0b3f140206911129721e65acbbb58f465f964a9e9e7775f1a64ad670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad3d72fc5c91094b709789f9b1d2aeb7e398e6b954f87dbb7415d52eba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a37b2b5c11cf543f9df1ac9e3809ce03a1dae83f05787286e09e53f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f55b6402a57d4946e2fb8ac04a80d1e92a89e902f2dee11dde6758548000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001666815bc1b51635c0b964decb86a45422ded82e5de0eda0eae3793d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c79237821290f3f319cb92b7331152b3295295f736caaaa25d7b8e280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001016f4c8d2253d97d5bfa88f7a6f11bb153f6ab4a877c74a615f4420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143e38ecbaec819b08ca648cb5cfefe7ef9f7fa93758ed1f80be1df000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000930c3dfea5e27903936dc4f25dfd78613c6a29dea54d6b9618b4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b49c12b89e2ae9f5e93d27d6f792d4afc29d85d8d77bf46a375e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000431f5d1d9c846272295e982341c09bbbd104cb6d2f9fcc22636000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ef146ed922e9810e518ec2afb203b1dbc86132614ba5028f3e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018908b31bf1c28fda973a40bd70ded21b8fe7bc5975365721c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af105d1df85c13945037868a3fae9f6ea8769c1097f6273180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073749613c9caf8d3bc6d1e6540883141aca98e5920f25280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007203de3b58eaf769ac9e38794ea42719ef40c8a6e3e611200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b2a29fe1c9d37b239591c03e3a394bb68f67049c211780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171a342699079d19b378e911d0e74f2bc24fded208b64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051483cf9db56248a3037c368828aabed2320e5f535c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000386d5c9f2789222376a63c9dba5614b2c63c7fcce69000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be3c74e86a7c100af5c85e756247cfcb8b625e2bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006571966f8d59a1afe5e8c421057ab50967e7606d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152cdd670129b4fe1ca06e391e6e8c5ba2bb5c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081fb6b48429860072d3e120649ea1a43b03b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b84c44bc4a03e306a432cb184ba01909bed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000717b7dc5c1371fa824aad52dec9fbf15d38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018929f6ee6c512329170a82c9a98706594000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f44b106dccf3e2243671aa18be4e22ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd49ed769bc1731b57c9ce64cc3dd680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146684ab756562430ab15d04dd941800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004470fde9d98e57978f78b2cf0b280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033bd8f969b3e9088eefd78ae6f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008af4894a9064cc3f95bd0c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002df56e2baafe217d270273000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000927c0276139205de8705 0x4fa409b0008e8fc6181edd5de3e4602c649b1d1fe9d5f2281f9adf9c268a51cf8700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000531cc9ef5559e75de2aadf716ecff22d5edcaa84466dceac11bd436dca9ce647f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009dce84f93082c78d42c1e60aa260f7746888b03a7ebfa2330f379ea2724af7708b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a82bc988998a2fa2f75c1b718252c0e64a9699543957599d4f623739817367ad04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032287b90d6eb0e08e4e8c924d4cdb18df061de5ba1f3b139a0979a7450a30165146000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036942b8dc9f0601d1f0e500bed08a610709bbf51ebff08b39e1e09017a52885b12c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061faef4503684e65f8bae2d3053659a9f7f33e750a8cc7d4aeefa26635f52ae96c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cd861d399228b3229af04587518e552adea7aeec13ab595b827b6a91493ccee24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006238c8f2fcfbdaf65633367308881076ee2ea00db6c1fa426c81343027cfbedc2f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f5dfc51be307ea0f66713a52dfffcc5b537818b6f3bc1674aec0fbe88317fead8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a88a5ebfe02b39e51faa891462c4e128e71fc85a974fa27a7358e267f2c57c6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043b629e51e6803c30e154ded21526858c4b9aa666b54bbcb8d83b2c58b522a1e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a8255d3ffbc7d7232fa27e399533e5d15e07bf04ed1be221e667c70e22091120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab96a33ec3c7628b0afca6feaf0c3a15772b5937235a78fdafa0f6c32bd8beb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060a49566d63154218720ed0af10a80f2b524578e793158d4a3f2ca15d79172880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000742187e4a0faa19a9d702e50fb6ad1f549d3bc2a7c07a4d978008967de3f1dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000127d965ac2ea48e983f2b3b91d2f04574279ad7960e6b59466d67007f1f176900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000169b66cebf13fca6e77052dc1396d8e1ae43a79792eda07fbfacd81d608859400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029dc30c9f118935533f8bedcc5e38ae47454d267d5d2242442c0f3f79ac5e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033f9bd3cdccf82fc63368c40d8833849cafe49f4f8f6bc3c165e4d432aa7a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047aa93a5bfc9680f085f23d4b4ccd098c1da4bde9b06d3b43787d3b795b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a1fedc3e5058ab142d531c530326d8b5cfdda8be96b35d29d55b870b8500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e5f6cfbd824bb400da7ecb97e05381176500431df8902caef83f4be5f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077bb073807db5f6e7a85e83a07e596e815e98b430fa4e23596be5da8580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060d3e9ab24b4ccbc97c7489635080e2c648d878f5d1bffce030ddbe10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b3c1b6e4cf07d4e23b203807be0b906c630015903b74e63cf028c2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e2c5f1a952981137add94661626c9b16084918056e3e59a397879d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063002fc5b3bde6f51e416bcf5e2afabda176fa3f9f9fe9ac455fa010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032097e918ca722565e40be474b3f4b25704c9a6cbe45ab9c756e74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e53e35058d53ed2e0591f0288a46f3ee115136ffc1e20e8fcf93000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019897a7a1454ce1f90a9d2f3d95aad8947f5bee23011653dab3700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec781258c58514e30a8c29195ad4167df951e9544c437538098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6f35201906a3d7168d2542e96461e58806dd8e77f05bf550f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be561fd156fad20f6727082ccfb8738431dfa7737b011c2e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036bd9ad9bc6f0a98e59f6216a54cf348fd012df8b5a9484f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003940b87dedd4dede5c9ca67521d7a24a23ecd36ae3fa3f680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e662f152a57a9465f6bdaab29c9d052d256a4a2c76213c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d46fea198732605e85b34a10bd7377f4e1f678c5172fb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000306518b4caf41248ed30d5f8dd53f54be3e1dda0835c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025744740d78a1392d6b1d3a2aa936ce7ac5370cf08c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008068bc0303759169d19056d8ac1d28991129825e06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec0835bddda67b72d9bcc61a12257d5c006effa640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001074921c94219579e31a19cd271f4ea1d721ed24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007816caa28a62ebb8067991bc4fc2f9bb2844d7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019310e77a11418459710240cb10b228301c9ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fdc8be56a360c7e8720b93d0402316c953e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b61163fce05b04d5efc383fe706e3f6f3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a151b9129c82b3049ed11fc062861b6380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013aa0a5a92eae7cdde4b359fa33545fd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026c9885eb1115e9401b505a042632d080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086418c9c168f1c67033d9b05603b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090046b710c8c594dcc3fe2649770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c24872efca4307d7dd419c8b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7c47cbfd1d35dea4ccdeb300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc0928bf192b52da1ce3aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b031582a5fb3d40980e2 0x2c2fda140d5f33f43109d454a3b37dca6ab7ce82b0959cc739c6e638fe19c652206b4e6294b3a6d525a1782b9d1d81abf216ff0d35 0x5f90e5583e20c6d1c8080dc52fbcbbb019011805320194a35c8b25af9205fb2ec60886b40d53ba5af7b9c604e109c5715108c8b78c,
  BSMonomPM.mk 56 0x37cd0f091ec06a8c3f7d 0x9088d774f87795a1262e true 0x13b3023b38a6bcf2e1fd8441f6b11adb7e53cc470beabc42aee9583d9fb72f1ce29a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ceafb3f48b1ee93be68978807933910a2f5a7a242d612ba0829ca3e850a078134d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007951fbb02e507987109071bba9c4c0c4f49c3eb52fde318d73295d6fa2e107000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000271c5b2989833f93f548dd2015714963615c5cc56946536b837e773c88cd6d11eb24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007cc3f17dab701c599a08600b0efb56f5cf22ae36e9b6bb0533c246f1f607758000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000361c958a17ff46bb9d716a2f8d3adae301c985207d522f2ed5d6aecca249e1e010c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212bbb84baf5632100a7d2b8fa995c7e60132f57ae7f2ccc76161abda855879000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029cd68de7349eb1915a4878fdce29fce5ca7d316c4ee77d1108d38d32d8521ad6a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c9b542cc136032d918c60aea3758e80765f95439b3641cfaa32fa0c4bf8afc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142cf6e975d8626a5e1e9db88acca281dce6aac5811b684cbf68bf87a6656ede270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b63f81281c5b6ba20d2c92dcf1982d783fed0b4f8bdd48099a11c82c76c4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068894abc88d1a28e06a9991b4b8aeb9b492ef680feda0e16fac3c79080bab108c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002354b815bddcefcb8d160b6c5ae6be0e94698ad4878b080211e504077c420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d89dc793b713fe7dac5e1a6b95d1cd1a703270d5a866410ba22dc25137840c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dcba57c909ea63a3297f1be0c4dde5f2c709500d2fbf43251f216959198a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f7956156b921151a0b589b5f6f5a8a444136c54694542c841855aab6604e1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ba322c3d507bebf9f50e3c1194eaef80e7c2eb8b816fcd95a9825b961f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e62eca3818be8ce72d1f5bc8a2140c905c355bf2d595fa21312d59d87b5e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b92b4050c2583622fd13a6df4c3653bd6beebeb81649f241889cc6a3f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bfce274218d5bdb96815e392469f4b8b8fea853e25524a40ceae9ea6668800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a8358fd450eef1e7372b7cce1fcb87b45bdad6f71f858c3ea2db52890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0e98f613029ddd1a6c9e8d821f35f28acf29139ef94f2354015eb7b980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002db2ee6453dddd3976cf0544c8e2f56155d8a086bdbc927450aa53cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdc0350154cce5241b81ef70267f8b5fc302608f13e9bd5e24d2cd2ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c173fe7b1a39bb2dcb7e54c9afb2c2cb5225887829a4b287d6105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093c13e5bd94d3d33c7dc8bb42b7c32cf40655a2e97f517d5fb3e0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cd771b90812af2b15c5aefb3c5ca1046ea2479cbcce5e4ab578b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000538e31a61cb4108c6f65f5ffca9a66dfcf07110e7735a2b71d202800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fafd8463e12d6f2909d5578c92f5e349ac2e4fd2f7997cee82800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025373e5af49339f69e9735b349e09ce4b6d1005a88b227005be60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cfb5eaedac626dca3d9bfdb4d44f9ba9744913328ffcb7fc2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d050295e67e2fc513ac1399ba1d53861b2ed62c897d5a7db2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da181484796a33521657a68f8e3ca6fce47a7f7ed971cf80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038e6a6447c834cc06bd22bdfaf86dc906085fc2f38fe2c8600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004eea2b7d1dd04561be613ffaa3e2ac43cff9d6b6b4bdee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0539c536ce0d70aaada24242ead84564396f938b02b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015be123bf44a09a8874c6a0fcaec4a33f50f11963f7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001efe54e5f2a21a567a94333ca339c771fb4d63b7b65c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047d8452fe0c5cd9f0239d6ce0d70f83c95fb3d79c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bd201cea95d93bc03ef37310c1f6dd0c43f2294f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adf93480e5a8a4941e057fc257cff2b2299558b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005440f0f6ab262ee36075ee842b1a253a02ea5ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b0b140eff52e15d282f8af06fc724082a546000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053a991f8127a1df1a97b80cc11b4383fa00500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015cd6a93269ca7d18b677aef317d0b32495000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037d3d5ca989aeda15db69915bdc8c66abc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102cd05a7c908285a4dff8be20efc33700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001750da8a3fd1e1d442905e2ae9a92188000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e709bc7aa344e5bcd9d2123fe40a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005708112a8194c202f2c915acf44400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000167bf78a6831b9663310e91a87c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000954febf3fcfc2fb783695f0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150a1dbb007bd60458f40760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084415a4f19587a864d26 0x272d302b5383a87897c58f49cd405ac1321a2911c39f244cb20fd5d415dfcdc7fda800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e84f1cd9236ed712949620cd7395b1ff7c9841532e79402ac3a8801731770786880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b269a63f459e6538c5da607e57a7588bcd85554d4b27f68904891aee5f5ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019419de52ec8e7bf704392c0739440dc2e89f76ba32f454301f1afccf32b86e3cc1b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000269111ca2587ae3074e5ab8ab53b970f722f990706e90df9c8345582a6e2e0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031f4393c8ba4ca361c07f6857a3a1cf3d591e47a50108660154b49bb6504d9c7ef600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123fc6efda362ff0c76cdfd89bafe985ede8e83caa99308f3d3be97469c756c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032bb0fbb52d7292c22d43aba92d5f165fffb842283b4f05b6c721fac5d0a46817aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030fb8df9e9992b33d81f86473174a2d7cbb6761a63d95cf8903a03478f4455a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea4662a7bd49f174f0e79ff072603abc7f90da31516e7b61c15e924342d8e7dc94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004042ee84fdc13b1577a04ec0d1495ea515ad6c648b329c78252b0f997c0dca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c06e579ac2464d87e7365da2730038ab944b0482bdc88b6801b660247020a5f74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000307b7d893b1af7ee18c650c291bf1c05d1e386f6b4cd579b077881f547715400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034095cc669879bba37eceffa2163c4f18c9a98f43a28d486f4ea96ca391c22628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000172eee8d3aad1c898d7c34a5e0fcfe57b6c85aca55aed4ebd98004e8bf08200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a19920f4f23a08d313bded63cbee98a6234408a877c99467093015dee57d7430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077d2af7e7823dfaae9e464288ebf18b261392e3356001f255caa940290280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017305f512c5db55be159f9c810cc10be3b0593ecbcdf23ebf1cd479aab7e8b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b545820eb4933f067e13b9c996bbded19d203aced783bbdfe312089d740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000283ad08fa62fcb20db7933310d84c644fcc1955eccb9696ace6f8a5499a0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048ae812eb06d660ffc92adf43c060ca242457f013408ab4f340caa8fe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003596e4bd297881b8627ab010c1b7da284ed6b18f8e65052f1e3c8212ed30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009021e64aef89ac8834840d1bdf6dee7dd9ccbd5d815bec53e8c47ec800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003772f72447b91cb1cdec43cddc1861b1d5f642605e8f32f53566b96b510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8ada3b61fac3eeb39d13727579b3a9d8c2b0f45b1026ec9d8148f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ceaaa1815ff48506dd41ddc3d770ece71de72ef99db95272dea45a7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f9c98124107db343418e29ac9682f1d204effaaaeaf9a604ffe4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9e1ec1b153a79b6ca92ebba686fb6b45443f43b88eb653076eb500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000de6bf26e216347dbb80b828ed4d5a576a46fb09ff71b22d5c0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e5d5a5d21dc5f93b2072e902312fa00e83abb5f03951c88c826d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099839268d8cec2c909d9c0ce851fdf1bd2c33791709fd01f42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ac60ed9b34ef86ecde1b01189ddd3e63cac298fa4e48ad39fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000521d4cc3a097b1bec1a79996ce5df8e40a042883ed4c906f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c165d6213ad152172967b3b4680f8b9d2567945a32dfcbf680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021e88ccb211c9fdd70c453a173628fdd480cca1e30577040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c1b869d0036bc037a3a7927ba7c635916541beabbabbc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab93349a50e312582c15dd3c89f3e7a047c47b8275720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013fca4ebdcf7cf198d02e3577adb3df5771981a4e5605000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029060958fb819c4d8386b97a08775754d13c14e570800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cb58abc695c12e929c1c76fa4e97eb72d0793c71e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000746e5f57612df8ceeec38f545c8fcf00606a3a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049fc7a6cbf946c01dbab9c73349aaf2c286321dd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eea836c61702844a8fed6d3bb58fa334b7eff200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057ef83c22859ff7685bc429dcfdc27cb3d16b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015432fed17ca52881e042966c956b2a9432780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048179c3070cfe07f292f39704a067999c1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013f981702244b2dbd3a0a254b4281e899400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000267a40f77acd89ffad0fdbfa357dcb7960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6b75e48da1653418fb98bf9d01ddc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3a644abc46e705cd7aeaa75590d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037af07d94b2355f74371847f2e8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffbcc43f719c6d0e883cc3cb3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c490752e2cb589d0ceba9070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f6fa4b2383250b8df61636000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ef37f96350e407493ca 0x14842719c87c7ee1682783eab4b09107a62e0d41b8120c76e7d9903d6788b6581bcfbc6d9ce838413aaa171559e9599e47041436a0c 0x2c2ef30dfef45fb8b8a2ce56891c1cde50b84c685af2d3672b562828049d9df2ce49b2d66fa5d51888704fbb3010ef5710144501a30,
  BSMonomPM.mk 56 0x2f2783fa0690113ab37f 0x70d15e46da219c4c21bb true 0x16383019944e8aefa0469804e92ce8aaab892484bd5d85a745578b1524ad89301ed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c93700047614512d2d77c32b44b6868fe20b7ba7a9769e7a8bd5f55e684fa38ee08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000864204967077b043eacda846a0d7a95d283f4d1494ee22cffeb4adabce853ebb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e59653731b662f6ebe687e66a91443cc9586866b644eb35d75d4d7e3f2b4a2518fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d620e213390181c3ca02e5e0a4d76b74b62dd9412a39594389dd355a4f0504500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c65a3fa34e3be5ad05c47c97a4afc59b4ea48fdb1c1933eb3f7ebc277bab560a6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012b660eac4a29e5e54f41aa3f33d9bfaf95df5e3ab9fc29fe342d725f070b65e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd93388723679a9cf59b10b96124cbaae7038fba0c9bc62b7353266878aa8a19598000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5e08c67b6eb54df1955f858cbf5ca60305e1a087b4c9ab3ce3ca08faa944f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000116d3d587e4fd31945752b61395a281a4be104b7d24bce06d8c1c358c3bc108ce38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000164e22a4026032045b852a4df76d51a1bd2e775a048e7ecc1c6abdd646a62eb90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d6be51544135b8bf553c9be354fea90f2fdbfab8d994523697508a27c2a6649500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b555ced90e20a18d31e04d15dc0317c20649880dc78203e6fb41fcc425cb7740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d9390f968bd64c4ce5d5580c6988704fab171a50e420da8c1a56214558d19e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dabfb8e06e67a8469d4abfdfaf327a9095692e1db42abd761593014e9a9f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bc7e4943b418610c6ded1861e39dd7efe17f55609db8c908286a62547f1ab80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebc1e9b762266acaa37eacc9afea7e41880b7b5bae71c3fb7efaceecae11c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2805e2d368714b4c94e57599e70dec79804be62edc247d12cfc87432d3340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028f41fa6d8f0b00a791de378b969615f612a7d8a0de6daf50ecb37e85916000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016cadff7da1cc50dcbf3b0a74202fd32654681ebbaab70f65331485ae2df200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054d8ab8883cc0a33653894f0d8420fdc38e6d4c630f42d9c0b1729d39d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e4ee9e875381b1303ca5bfac3918a37689448324d9f1ad0268388afa7d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000856e81f1f7226ecc47b6505803d271b1a82cfb270d732699d8e18aa5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f4b46e9d6da6e71c86ad9acc9d903d4d026c1e81c4acab2ecafa7d202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a15df5575165d484f28e9766cdce1a648d6bcd0a29e2b3427c98b070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001949cfc51b28511614cbc9806139abe186a31535216813ec6c40f4ea8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097662660a2c52909c531b8122c5c1faf2afb35401914ce7278c0840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101199ccdc79cc6aeb72f8450bc665f92920dec23f5896a04ac91f30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ec58e81657110ac2907db45578e88e25804b583df95fe87c3af800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080b12b77225b4304af17c0a1fa4bc1dbb145170fb760c24b197c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f512739909a7a9ce085bb3ad29755934a22afbe960276cf6300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032b192dce37f85c715472524e87489594cdf1f465db3318c6550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c3b7521df342c8ad77702acb6746d4948ace90572490d4e6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa77e5d9a2f963b2cd9884d7bdb80264e481cc2824122bbe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c550d8185c92de782862cb4745fc88a93ccba866fb562e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c37641f4c31f3ee0b029df199ad1629b6338c814b338e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000299e7f42b46b1b375fb264dcdef92477106423eea656b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b27d1d303d40ebaa579b9ed556067563fdb3379142150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000868314d4316a722acc861efb621588956080d9b16c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191e8b90ae6e49ba2874993c7feb9e1827388fe1c92000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001436bd9c55c686bc3abca5bc5bd3cdfef428dea6b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2623d9dfa87e955c7b5d24ba41aa4b5dddaf0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000232b727ae40c501146ef16d10058785fa9cafdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033570be0100897f7e04f54880b1d38d153d2f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a98053de03b29822ba81a82892bb5b35a680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bbc0de4e0fd9aee463ab1278df08eeb60b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f9d532f6eb985c40027904f6c8836bf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189af9dc743a58b5d5f8e563cdfb487c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010703e7698cd757bf0acc78fab162240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008521554911fba43d7e2fe059fcf4100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004346278818be4eb8a847cb15d650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001719db5f652de2226c8bec6b00400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c158779060e9e3fd668b5d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017447e8c591ccb1965fc59a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052ebad4e7a79b6dbbdbd 0xb2da4cd999a0cdfffd50b36fc097f75d0f9102e22a8bef5fa24df0271541c8f1c0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001031a67abbaeba15272f1a974867903f0d191ee5a5c248d8efe045db735b4a1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075629a89ed01f35e9f46c7881c557f6aced92957231a74708ddba1855cdb883fd480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002273ecab79199c1b16002b82f51d81d1362863027d16fef0295b7004e2765d660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000163a34f7bb56b138e75f42f1b8bef34d6282d8ab5618c695f25f7d4fedffe2ff86a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbebf47867472aa0f995a1f17cd58b92bafe004f3e9cf753c13d44bf6d99dbc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec44434440405b95ccfea101b2c95976d0bc921e2450cb22d2eb0d3073032c06d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001894233e597b6113a4a41075d195526d66de2f08d6ee5c19c6abf941df0821440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c5f2936d0409b196dc4b2421e7b56a015a76d1e6c8e77b80b54d839d6540d90980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a5c4f97a1cc859b920ff6ce1a0f326eb62cbaffe3688b1885cdaf96cb20c509000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7944c02148565b4ee2b5db4eb49c483076d06f866fbcfcd52d90d86596aabc4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c7e356d3a3f31dc1cb53dd34081bf6d79d01731453ec43403bdd39bb022e580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b6e694508a8ff5ec15976e612cd6b98f899b8cee02d117f00892e48956db8478000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ed01d6027ca680f131e88f388b6623210dc52a7a3a88f1e052164ebf9097d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8c946790ffff811f99b6c735f7e5a91b78884419a787d99d5781137c182b980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f6df88a8490b24711eae0b4a74df104fab8d1e93b39f91daf3a18a3fcdce9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002408680277ba46e9f1d8ac18f61a93864894d58108edc462615ceea2a38483000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006613a4bf530a56970f770768ce79b1b3ebdc3f171457d2cb395b6326214a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047a89b2eae367674cc03e95902252a9a182caacbafaceba35606c990feda4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f44c79265cf2f04e589d516f93f267b94b5fc6ee94fc10644c3c0a3f39c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c9408cfbf5078832c1aba434462164379fc9cf56550d315bff0ffc06d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b81eb1c4892ff67e5e516e42b9747a4fa003be6e91c5b383b20591f1900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f12ee066ee086667d88c208abf511d3b955c622798f419671cce8c91c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025e257ada5186bb381da6460bbeb69fa65f71db7aa689d1e7efdb2f7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073fbe238c2fde761fe17a8b758cb4ebd110f3e4e7d721c8d391b7c8d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002851c737801bd016ffb80f6956cf59999adb1bcc153e595dc052de600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005313d0a9a9c09938c40a0ab23f97601572e01436b965a7029d2c3aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021642d54034855d66a45cffab4d8112f4eb5b34338f930be21cb30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ed9cfa3a2b33f09898568019a1c7bcfaae9e10676a768379af99c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001597ef312c4d4c01456576d7fe9c8e4bc61cc82e17d82b92ea0a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014cf6102121a76314d338600f11ebe713c0a6b4c2d83c0a8077e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae7de1acbc3d5bd716dcfbe75eb8d794f231af7054b7def39a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000743461334a64172a520b2d6c672823fe15bc61d76e69c8c1bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000449abdfce9375d92689711d34f6ae46805b54c0f0d0c73c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb2337f427ffdca109e4ff071b68c8761a94aecb1852c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014da68e2f8264af69852b73c971e17c5f5cd76bd11f0f9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b3099624d6c2e07fd8ad73acee5e2c57ee0cb8faf7e98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d8827111f3b7ff65dbf729eeb5f1fd08979c914d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001157ee6f879e3b358f530fa81293a3b76901ce32212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8c2b06eb2dcc8b34440cfd589af586801eaf792710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ce44722a5b82753ed24c299ad994fb34b48017c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bd2717871fa0930dea90821e45f853a896b3ccf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003083e3b048ff177268c026ec123df4e35ab33ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289e459c419461c5e7cfef70d7fa49adc63450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b2a7698b264930a74899c6ac80c8fb0b8a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002840f8cbc465bc555a03df8d660c52d978f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022b6f7a6b9499e403bedaa7f1ae8c20ee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001953ae26eae70b5a5dea41bd4cca8a3d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5ef1641fed35dfe276864dbe7150a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091da7e37a4fe229ce538140afb07f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d19743e977a9a12f4144f67e1840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c0ef7889e9814ffd4982e70b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e2007bae7d7a15931045f2b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012dfe0d0421543e4b57012a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000601f1e3b464fa3052916 0x190fe5c40e0d05f598840ece7e69ea144449307c4e021e019291d20b0604bcd6830ac46c18a55dad2f604c64f419198a22e26e440b7 0xba47f5df1104ca108845c325a89aba4d3c17bc527b20a1d2e4d1da5e594be3238cc8d29637f73874b7f08cf5f5530939ccc2d31bf0
]

private theorem c2_HH_4_hne :
    (bsSlice 16 4 raw_sep_bpH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_HH_4_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice 16 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_4_r0) = true := by decide +kernel

private theorem c2_HH_4_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (16 + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_4_r1) = true := by decide +kernel

private theorem c2_HH_4_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (16 + 2) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_4_r2) = true := by decide +kernel

private theorem c2_HH_4_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice ((16 + 2) + 1) 1 raw_sep_bpH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_HH_4_r3) = true := by decide +kernel

private theorem c2_HH_4_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 16 4 raw_sep_bpH_cH_2a_uvs) c2_HH_4_pms = true := by decide +kernel

private theorem c2_HH_4_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_HH_4_pms ((c2_HH_4_r0 ++ c2_HH_4_r1) ++ (c2_HH_4_r2 ++ c2_HH_4_r3)) st_HH_ccc4.1 1121916141182875563 = true := by decide +kernel

private theorem c2_HH_4_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_HH_4_pms ((c2_HH_4_r0 ++ c2_HH_4_r1) ++ (c2_HH_4_r2 ++ c2_HH_4_r3)) st_HH_ccc4.1 122275435382300943 = true := by decide +kernel

private theorem c2_HH_4_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_HH_4_pms ((c2_HH_4_r0 ++ c2_HH_4_r1) ++ (c2_HH_4_r2 ++ c2_HH_4_r3)) st_HH_ccc4.1 3942467420959042 = true := by decide +kernel

private theorem c2_HH_4_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_HH_4_pms ((c2_HH_4_r0 ++ c2_HH_4_r1) ++ (c2_HH_4_r2 ++ c2_HH_4_r3)) st_HH_ccc4.1 56046370440139 = true := by decide +kernel

private theorem c2_HH_4_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_HH_4_pms ((c2_HH_4_r0 ++ c2_HH_4_r1) ++ (c2_HH_4_r2 ++ c2_HH_4_r3)) st_HH_ccc4.1 10425074248960 = true := by decide +kernel

private theorem c2_HH_4_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_HH_4_pms ((c2_HH_4_r0 ++ c2_HH_4_r1) ++ (c2_HH_4_r2 ++ c2_HH_4_r3)) st_HH_ccc4.1 7022051293031 = true := by decide +kernel

private theorem c2_HH_4_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_HH_4_pms ((c2_HH_4_r0 ++ c2_HH_4_r1) ++ (c2_HH_4_r2 ++ c2_HH_4_r3)) st_HH_ccc4.1 5755411361038 = true := by decide +kernel

private theorem c2_HH_4_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_HH_4_pms ((c2_HH_4_r0 ++ c2_HH_4_r1) ++ (c2_HH_4_r2 ++ c2_HH_4_r3)) st_HH_ccc4.1 3521187980999 = true := by decide +kernel

private theorem c2_HH_4_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_HH_4_pms ((c2_HH_4_r0 ++ c2_HH_4_r1) ++ (c2_HH_4_r2 ++ c2_HH_4_r3)) st_HH_ccc4.1 1614509161345 = true := by decide +kernel

private theorem c2_HH_4_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_HH_4_pms ((c2_HH_4_r0 ++ c2_HH_4_r1) ++ (c2_HH_4_r2 ++ c2_HH_4_r3)) st_HH_ccc4.1 316425680312 = true := by decide +kernel

private theorem c2_HH_4_hj :
    bsCheckConv80JoinFast c2_HH_4_pms ((c2_HH_4_r0 ++ c2_HH_4_r1) ++ (c2_HH_4_r2 ++ c2_HH_4_r3)) st_HH_ccc4 (1121916141182875563 + 122275435382300943) (3942467420959042 + 56046370440139) (10425074248960 + 7022051293031) (5755411361038 + 3521187980999) (1614509161345 + 316425680312) = true := by decide +kernel

theorem cert_HH_ccc4 :
    bTube2DEq (fStageC2Chunk false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_HH_ccc4 = true :=
  cert_fStageC2Chunk_v10 false 16 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a
    c2_HH_4_r0 c2_HH_4_r1 c2_HH_4_r2 c2_HH_4_r3 c2_HH_4_pms st_HH_ccc4 1121916141182875563 122275435382300943 3942467420959042 56046370440139 10425074248960 7022051293031 5755411361038 3521187980999 1614509161345 316425680312
    eq_pURev_bpH_cH_2a c2_HH_4_hne c2_HH_4_hp0 c2_HH_4_hp1 c2_HH_4_hp2 c2_HH_4_hp3 c2_HH_4_hpm c2_HH_4_hs0 c2_HH_4_hs1 c2_HH_4_hs2 c2_HH_4_hs3 c2_HH_4_hs4 c2_HH_4_hs5 c2_HH_4_hs6 c2_HH_4_hs7 c2_HH_4_hs8 c2_HH_4_hs9 c2_HH_4_hj

end TruthMines.UnconditionalPrimeGaps
