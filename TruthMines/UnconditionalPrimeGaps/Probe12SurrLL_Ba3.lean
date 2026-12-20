import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LL_bxc3_p0 : List (List Int) := [
  [
    Int.ofNat 36295891452664, Int.negSucc 133442338425813, Int.ofNat 255770858605017, Int.negSucc 318438988141202, Int.ofNat 254534733974180, Int.negSucc 104730847955910, Int.negSucc 33312296011740, Int.ofNat 93345357839135,
    Int.negSucc 79366268261114, Int.ofNat 36842924563399, Int.negSucc 4369661442269, Int.negSucc 7519082009145, Int.ofNat 6811216078125, Int.negSucc 3247739163666, Int.ofNat 1012584634975, Int.negSucc 215473098983,
    Int.ofNat 32150541310, Int.negSucc 2796239035, Int.negSucc 367313120, Int.ofNat 387218043, Int.negSucc 551425740, Int.negSucc 40751181, Int.ofNat 1113271740, Int.negSucc 894116009,
    Int.negSucc 511340178, Int.ofNat 974448545, Int.negSucc 14446767, Int.negSucc 602615241, Int.ofNat 141582117, Int.ofNat 286173968, Int.negSucc 92676420, Int.negSucc 120290154,
    Int.ofNat 33490822, Int.ofNat 46651586, Int.negSucc 4056025, Int.negSucc 15266118, Int.negSucc 3937684, Int.ofNat 2733882, Int.ofNat 3433765, Int.ofNat 1255029,
    Int.negSucc 1447855, Int.negSucc 1793790, Int.ofNat 177095, Int.ofNat 1328871, Int.ofNat 303807, Int.negSucc 822988, Int.negSucc 366906, Int.ofNat 507730,
    Int.ofNat 273121, Int.negSucc 343302, Int.negSucc 148677, Int.ofNat 257611, Int.ofNat 30951, Int.negSucc 183021, Int.ofNat 57549, Int.ofNat 77786,
    Int.negSucc 72451, Int.ofNat 12235, Int.ofNat 25092, Int.negSucc 26409, Int.ofNat 8039, Int.ofNat 2793, Int.negSucc 4555, Int.ofNat 3274,
    Int.negSucc 1027, Int.ofNat 112, Int.ofNat 150, Int.negSucc 155, Int.ofNat 69, Int.negSucc 34, Int.ofNat 9, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 152751176572411, Int.ofNat 245083773594670, Int.negSucc 105691676380862, Int.negSucc 23210462410428, Int.ofNat 77020248033545, Int.negSucc 56704688805596, Int.ofNat 8918560222669, Int.ofNat 22612207173243,
    Int.negSucc 25835224900017, Int.ofNat 13622239572840, Int.negSucc 1925258910707, Int.negSucc 2950365030701, Int.ofNat 2883941822591, Int.negSucc 1465005737738, Int.ofNat 487817364319, Int.negSucc 111017549933,
    Int.ofNat 19293204888, Int.negSucc 4040940067, Int.ofNat 388136158, Int.ofNat 1094127972, Int.negSucc 619738847, Int.negSucc 739768471, Int.ofNat 1367912082, Int.negSucc 568533174,
    Int.negSucc 657458894, Int.ofNat 811312893, Int.ofNat 16810022, Int.negSucc 475487537, Int.ofNat 139786010, Int.ofNat 193959934, Int.negSucc 94188793, Int.negSucc 68017736,
    Int.ofNat 38343203, Int.ofNat 23607560, Int.negSucc 10767653, Int.negSucc 8136590, Int.ofNat 1672822, Int.ofNat 2280576, Int.ofNat 141744, Int.negSucc 151517,
    Int.negSucc 66355, Int.negSucc 404692, Int.negSucc 154603, Int.ofNat 396228, Int.ofNat 221472, Int.negSucc 276963, Int.negSucc 188918, Int.ofNat 189767,
    Int.ofNat 121526, Int.negSucc 142613, Int.negSucc 55034, Int.ofNat 117383, Int.ofNat 2631, Int.negSucc 88979, Int.ofNat 27570, Int.ofNat 39652,
    Int.negSucc 26681, Int.ofNat 5533, Int.ofNat 7665, Int.negSucc 13239, Int.ofNat 2897, Int.ofNat 1405, Int.negSucc 1386, Int.ofNat 1674,
    Int.negSucc 313, Int.ofNat 60, Int.ofNat 40, Int.negSucc 81, Int.ofNat 16, Int.negSucc 18, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 372131241304894, Int.ofNat 790069939794482, Int.negSucc 852476000261981, Int.ofNat 788598551725275, Int.negSucc 542914009187933, Int.ofNat 208897432749513, Int.ofNat 56768167990056, Int.negSucc 164438897177890,
    Int.ofNat 138938708418787, Int.negSucc 65016911925812, Int.ofNat 9118306899079, Int.ofNat 11573008549293, Int.negSucc 10874979592195, Int.ofNat 5217643091610, Int.negSucc 1633068227825, Int.ofNat 351084701153,
    Int.negSucc 49862933221, Int.negSucc 179011606, Int.ofNat 1824213421, Int.ofNat 1318981273, Int.negSucc 117127809, Int.negSucc 1506358632, Int.ofNat 430170030, Int.ofNat 907517144,
    Int.negSucc 333492547, Int.negSucc 544945927, Int.ofNat 168176518, Int.ofNat 373013989, Int.negSucc 92743046, Int.negSucc 233925981, Int.ofNat 46174156, Int.ofNat 122923549,
    Int.negSucc 9778846, Int.negSucc 52874295, Int.negSucc 8693040, Int.ofNat 16508767, Int.ofNat 11656265, Int.negSucc 1164397, Int.negSucc 7926770, Int.negSucc 3319314,
    Int.ofNat 3743363, Int.ofNat 3412515, Int.negSucc 1189901, Int.negSucc 2373806, Int.ofNat 88785, Int.ofNat 1429041, Int.ofNat 227267, Int.negSucc 833639,
    Int.negSucc 225977, Int.ofNat 505312, Int.ofNat 135454, Int.negSucc 329816, Int.negSucc 18944, Int.ofNat 205953, Int.negSucc 87799, Int.negSucc 73081,
    Int.ofNat 104616, Int.negSucc 23303, Int.negSucc 34219, Int.ofNat 30007, Int.negSucc 13217, Int.negSucc 1783, Int.ofNat 6514, Int.negSucc 3623,
    Int.ofNat 1706, Int.negSucc 224, Int.negSucc 186, Int.ofNat 142, Int.negSucc 105, Int.ofNat 32, Int.negSucc 15, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 82377018507767, Int.ofNat 254458167908587, Int.negSucc 443820747823617, Int.ofNat 565978517205200, Int.negSucc 512289077107783, Int.ofNat 312635389803451, Int.negSucc 89241803552132, Int.negSucc 52011242794871,
    Int.ofNat 87596368001958, Int.negSucc 60150698200072, Int.ofNat 22547322116493, Int.negSucc 1056325525847, Int.negSucc 4445012084931, Int.ofNat 3140254904625, Int.negSucc 1237450060759, Int.ofNat 326896693106,
    Int.negSucc 58870964427, Int.ofNat 3905484475, Int.ofNat 1183251920, Int.ofNat 1138072561, Int.negSucc 610408261, Int.negSucc 1115344274, Int.ofNat 1026571012, Int.ofNat 136660579,
    Int.negSucc 505457142, Int.ofNat 124037685, Int.ofNat 72867763, Int.negSucc 18858364, Int.ofNat 38595252, Int.negSucc 49603869, Int.negSucc 34273982, Int.ofNat 46696997,
    Int.ofNat 22535688, Int.negSucc 24720044, Int.negSucc 16128649, Int.ofNat 8280993, Int.ofNat 10844866, Int.negSucc 438447, Int.negSucc 6108003, Int.negSucc 1916282,
    Int.ofNat 2754895, Int.ofNat 1917133, Int.negSucc 921684, Int.negSucc 1316766, Int.ofNat 136685, Int.ofNat 785359, Int.ofNat 110675, Int.negSucc 456881,
    Int.negSucc 137603, Int.ofNat 280368, Int.ofNat 93079, Int.negSucc 186044, Int.negSucc 21976, Int.ofNat 115595, Int.negSucc 47487, Int.negSucc 40351,
    Int.ofNat 63076, Int.negSucc 12949, Int.negSucc 22412, Int.ofNat 16892, Int.negSucc 7817, Int.negSucc 1200, Int.ofNat 4362, Int.negSucc 2110,
    Int.ofNat 1073, Int.negSucc 99, Int.negSucc 157, Int.ofNat 99, Int.negSucc 80, Int.ofNat 23, Int.negSucc 12, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 376291910047399, Int.negSucc 701230633985240, Int.ofNat 547425670587876, Int.negSucc 310276528856652, Int.ofNat 51945637746131, Int.ofNat 140505399302032, Int.negSucc 211026729940054, Int.ofNat 172370517365755,
    Int.negSucc 87560118300350, Int.ofNat 17588123159429, Int.ofNat 13838721694686, Int.negSucc 16409425413411, Int.ofNat 9068835243869, Int.negSucc 3099976399019, Int.ofNat 610863773451, Int.negSucc 28016395227,
    Int.negSucc 19321353020, Int.ofNat 5513367856, Int.negSucc 361543518, Int.ofNat 617861317, Int.negSucc 1273306846, Int.negSucc 122684794, Int.ofNat 1944151449, Int.negSucc 1407634197,
    Int.negSucc 773309024, Int.ofNat 1430793624, Int.negSucc 71678908, Int.negSucc 813786348, Int.ofNat 232145109, Int.ofNat 354941040, Int.negSucc 141848087, Int.negSucc 138958545,
    Int.ofNat 53060458, Int.ofNat 51598589, Int.negSucc 11131799, Int.negSucc 16670216, Int.negSucc 1170788, Int.ofNat 3140200, Int.ofNat 2132425, Int.ofNat 1141759,
    Int.negSucc 743588, Int.negSucc 1751610, Int.negSucc 220321, Int.ofNat 1297766, Int.ofNat 528027, Int.negSucc 799461, Int.negSucc 493273, Int.ofNat 498369,
    Int.ofNat 341542, Int.negSucc 348181, Int.negSucc 181078, Int.ofNat 273225, Int.ofNat 42346, Int.negSucc 203600, Int.ofNat 56341, Int.ofNat 92685,
    Int.negSucc 74283, Int.ofNat 9232, Int.ofNat 26501, Int.negSucc 28895, Int.ofNat 7640, Int.ofNat 3667, Int.negSucc 4614, Int.ofNat 3547,
    Int.negSucc 964, Int.ofNat 80, Int.ofNat 151, Int.negSucc 170, Int.ofNat 63, Int.negSucc 35, Int.ofNat 8, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 500212696982239, Int.negSucc 1020830033724818, Int.ofNat 1015727505523561, Int.negSucc 865020250669476, Int.ofNat 540940596265973, Int.negSucc 158025593278892, Int.negSucc 121095793371289, Int.ofNat 216030158600582,
    Int.negSucc 168003137556140, Int.ofNat 75233555396235, Int.negSucc 9400868714129, Int.negSucc 13958667577538, Int.ofNat 12624756221205, Int.negSucc 5873006457841, Int.ofNat 1713966620095, Int.negSucc 297709930718,
    Int.ofNat 18455223190, Int.ofNat 4622763354, Int.negSucc 1181921193, Int.ofNat 446784947, Int.negSucc 1345781220, Int.ofNat 364197703, Int.ofNat 1929248022, Int.negSucc 1910214061,
    Int.negSucc 579842426, Int.ofNat 1723687005, Int.negSucc 255098044, Int.negSucc 947115122, Int.ofNat 335552216, Int.ofNat 415472427, Int.negSucc 183131412, Int.negSucc 168889587,
    Int.ofNat 62416462, Int.ofNat 65725357, Int.negSucc 8633352, Int.negSucc 21631176, Int.negSucc 5650492, Int.ofNat 3499661, Int.ofNat 5227221, Int.ofNat 2365484,
    Int.negSucc 2188170, Int.negSucc 3071193, Int.ofNat 215222, Int.ofNat 2254427, Int.ofNat 523428, Int.negSucc 1400808, Int.negSucc 602488, Int.ofNat 866694,
    Int.ofNat 435307, Int.negSucc 582298, Int.negSucc 224428, Int.ofNat 429668, Int.ofNat 31661, Int.negSucc 299137, Int.ofNat 104882, Int.ofNat 124184,
    Int.negSucc 119336, Int.ofNat 21677, Int.ofNat 38776, Int.negSucc 43361, Int.ofNat 13774, Int.ofNat 4465, Int.negSucc 7272, Int.ofNat 5406,
    Int.negSucc 1717, Int.ofNat 177, Int.ofNat 243, Int.negSucc 263, Int.ofNat 116, Int.negSucc 58, Int.ofNat 16, Int.negSucc 6,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 45848509249343, Int.negSucc 149892946779517, Int.ofNat 282566803653023, Int.negSucc 395284785394006, Int.ofNat 409770294994387, Int.negSucc 315621510345452, Int.ofNat 167632237328878, Int.negSucc 38281177687129,
    Int.negSucc 30968252122933, Int.ofNat 43722138904166, Int.negSucc 28484481419421, Int.ofNat 11011738559254, Int.negSucc 1664872043609, Int.negSucc 809029396349, Int.ofNat 608461997025, Int.negSucc 169341618976,
    Int.ofNat 13348678263, Int.ofNat 3040726345, Int.negSucc 331931543, Int.ofNat 719912668, Int.negSucc 714424140, Int.negSucc 125694535, Int.ofNat 606734171, Int.negSucc 498802492,
    Int.ofNat 119143421, Int.ofNat 236617884, Int.negSucc 295159038, Int.ofNat 40011180, Int.ofNat 165402873, Int.negSucc 91190831, Int.negSucc 56122096, Int.ofNat 54453210,
    Int.ofNat 15625158, Int.negSucc 21022058, Int.negSucc 5977026, Int.ofNat 5330941, Int.ofNat 3607294, Int.negSucc 137007, Int.negSucc 2215548, Int.negSucc 916636,
    Int.ofNat 1161564, Int.ofNat 793317, Int.negSucc 528185, Int.negSucc 499526, Int.ofNat 225590, Int.ofNat 270502, Int.negSucc 97601, Int.negSucc 126946,
    Int.ofNat 39019, Int.ofNat 46594, Int.negSucc 3625, Int.negSucc 9063, Int.negSucc 11478, Int.negSucc 3150, Int.ofNat 2581, Int.ofNat 5587,
    Int.ofNat 8132, Int.negSucc 2693, Int.negSucc 4394, Int.negSucc 1218, Int.negSucc 926, Int.ofNat 854, Int.ofNat 469, Int.ofNat 356,
    Int.ofNat 136, Int.negSucc 67, Int.ofNat 25, Int.negSucc 57, Int.ofNat 7, Int.negSucc 13, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 396832220291357, Int.ofNat 765513672998423, Int.negSucc 657872427501606, Int.ofNat 442270510184923, Int.negSucc 153946472288172, Int.negSucc 104019606979905, Int.ofNat 235066980853161, Int.negSucc 222811375449266,
    Int.ofNat 130683020190740, Int.negSucc 39468541244168, Int.negSucc 8901231085961, Int.ofNat 18376047439989, Int.negSucc 11410991285036, Int.ofNat 4146158635340, Int.negSucc 877667728604, Int.ofNat 90056454332,
    Int.negSucc 10656480278, Int.ofNat 4865969617, Int.negSucc 203993310, Int.ofNat 904179828, Int.negSucc 782932099, Int.negSucc 439307538, Int.ofNat 348037955, Int.ofNat 118479501,
    Int.ofNat 230771363, Int.negSucc 374909009, Int.negSucc 223099740, Int.ofNat 437700115, Int.ofNat 66792747, Int.negSucc 299060712, Int.negSucc 5175925, Int.ofNat 152965930,
    Int.ofNat 6635628, Int.negSucc 63918883, Int.negSucc 14543274, Int.ofNat 20684615, Int.ofNat 13806418, Int.negSucc 3114234, Int.negSucc 8644674, Int.negSucc 2205563,
    Int.ofNat 3945258, Int.ofNat 2724498, Int.negSucc 1233620, Int.negSucc 1947530, Int.ofNat 85200, Int.ofNat 1171299, Int.ofNat 253427, Int.negSucc 687067,
    Int.negSucc 266061, Int.ofNat 434119, Int.ofNat 178683, Int.negSucc 306081, Int.negSucc 55810, Int.ofNat 206118, Int.negSucc 63879, Int.negSucc 80888,
    Int.ofNat 97012, Int.negSucc 17726, Int.negSucc 36822, Int.ofNat 29317, Int.negSucc 10822, Int.negSucc 2550, Int.ofNat 6631, Int.negSucc 3544,
    Int.ofNat 1474, Int.negSucc 157, Int.negSucc 224, Int.ofNat 153, Int.negSucc 103, Int.ofNat 33, Int.negSucc 14, Int.ofNat 3,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def st_LL_bxc3_p1 : List (List Int) := [
  [
    Int.negSucc 313966034854773, Int.ofNat 648131280106467, Int.negSucc 667786308000683, Int.ofNat 607477137439952, Int.negSucc 433896710042510, Int.ofNat 199029296794761, Int.ofNat 1167929964064, Int.negSucc 101646700745398,
    Int.ofNat 105727944694228, Int.negSucc 62646457260035, Int.ofNat 20532326103819, Int.ofNat 669825067459, Int.negSucc 4934801774144, Int.ofNat 2891639575916, Int.negSucc 873223756002, Int.ofNat 128076745510,
    Int.negSucc 9643940758, Int.ofNat 6620067007, Int.negSucc 2178202307, Int.ofNat 663364957, Int.negSucc 1352113638, Int.ofNat 437810129, Int.ofNat 851466072, Int.negSucc 903812920,
    Int.ofNat 167022273, Int.ofNat 361186611, Int.negSucc 337539729, Int.ofNat 17854057, Int.ofNat 177225482, Int.negSucc 89371112, Int.negSucc 63596402, Int.ofNat 58410689,
    Int.ofNat 24327003, Int.negSucc 26452690, Int.negSucc 13574993, Int.ofNat 9232697, Int.ofNat 8736893, Int.negSucc 1921157, Int.negSucc 5035527, Int.negSucc 489009,
    Int.ofNat 2422731, Int.ofNat 908100, Int.negSucc 949563, Int.negSucc 721947, Int.ofNat 276937, Int.ofNat 465621, Int.negSucc 27855, Int.negSucc 283911,
    Int.negSucc 39349, Int.ofNat 178326, Int.ofNat 39869, Int.negSucc 116964, Int.negSucc 10237, Int.ofNat 66415, Int.negSucc 27746, Int.negSucc 16377,
    Int.ofNat 37514, Int.negSucc 12147, Int.negSucc 13513, Int.ofNat 9762, Int.negSucc 4786, Int.ofNat 39, Int.ofNat 2684, Int.negSucc 1231,
    Int.ofNat 663, Int.negSucc 106, Int.negSucc 101, Int.ofNat 54, Int.negSucc 52, Int.ofNat 14, Int.negSucc 8, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 100036068671572, Int.negSucc 165502123902011, Int.ofNat 65519768508268, Int.ofNat 77411746785083, Int.negSucc 210925467331820, Int.ofNat 274445208078994, Int.negSucc 243194004118268, Int.ofNat 148302055287588,
    Int.negSucc 49750322209850, Int.negSucc 9608233968641, Int.ofNat 25427450198996, Int.negSucc 18042838451050, Int.ofNat 7537817316245, Int.negSucc 1885829950047, Int.ofNat 250655176312, Int.negSucc 37973047919,
    Int.ofNat 16408581788, Int.ofNat 3644443812, Int.negSucc 4497776306, Int.ofNat 757020345, Int.negSucc 1646728209, Int.ofNat 1508621922, Int.ofNat 1216347142, Int.negSucc 2148050473,
    Int.ofNat 117408261, Int.ofNat 1329187769, Int.negSucc 445057843, Int.negSucc 597101509, Int.ofNat 289219762, Int.ofNat 250051774, Int.negSucc 121019126, Int.negSucc 107668198,
    Int.ofNat 33299696, Int.ofNat 43643567, Int.negSucc 923354, Int.negSucc 13198019, Int.negSucc 5687789, Int.ofNat 450776, Int.ofNat 3913398, Int.ofNat 3163405,
    Int.negSucc 1295851, Int.negSucc 3054043, Int.negSucc 155682, Int.ofNat 2046084, Int.ofNat 604783, Int.negSucc 1204212, Int.negSucc 573329, Int.ofNat 712323,
    Int.ofNat 387906, Int.negSucc 459308, Int.negSucc 195415, Int.ofNat 331006, Int.ofNat 32249, Int.negSucc 233717, Int.ofNat 80382, Int.ofNat 103292,
    Int.negSucc 93830, Int.ofNat 11809, Int.ofNat 30879, Int.negSucc 33063, Int.ofNat 10409, Int.ofNat 4150, Int.negSucc 5580, Int.ofNat 4032,
    Int.negSucc 1280, Int.ofNat 82, Int.ofNat 179, Int.negSucc 195, Int.ofNat 83, Int.negSucc 40, Int.ofNat 11, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 323985500792616, Int.negSucc 638445464285204, Int.ofNat 580792203058609, Int.negSucc 428810850015712, Int.ofNat 192553296575938, Int.ofNat 44623599770966, Int.negSucc 187504131272588, Int.ofNat 203153947911581,
    Int.negSucc 134829132809522, Int.ofNat 53502974686742, Int.negSucc 3676680754422, Int.negSucc 11201112533883, Int.ofNat 8547995765417, Int.negSucc 3383880205407, Int.ofNat 797097091675, Int.negSucc 130795824230,
    Int.ofNat 33393873783, Int.negSucc 5572037121, Int.negSucc 3930322597, Int.ofNat 1628096578, Int.negSucc 1138976605, Int.ofNat 1898045009, Int.negSucc 173614477, Int.negSucc 1714333720,
    Int.ofNat 1025420664, Int.ofNat 605998661, Int.negSucc 733671438, Int.negSucc 94813583, Int.ofNat 308634018, Int.ofNat 6345112, Int.negSucc 90447402, Int.negSucc 12470481,
    Int.ofNat 13221689, Int.ofNat 12919549, Int.ofNat 7091635, Int.negSucc 5924772, Int.negSucc 8497281, Int.ofNat 149732, Int.ofNat 5233977, Int.ofNat 2149175,
    Int.negSucc 2219382, Int.negSucc 2221811, Int.ofNat 525176, Int.ofNat 1566017, Int.ofNat 152507, Int.negSucc 956486, Int.negSucc 301883, Int.ofNat 580438,
    Int.ofNat 238662, Int.negSucc 381356, Int.negSucc 116551, Int.ofNat 275184, Int.negSucc 5673, Int.negSucc 187302, Int.ofNat 84972, Int.ofNat 76703,
    Int.negSucc 81344, Int.ofNat 14544, Int.ofNat 23551, Int.negSucc 28856, Int.ofNat 10262, Int.ofNat 3344, Int.negSucc 5031, Int.ofNat 3802,
    Int.negSucc 1268, Int.ofNat 62, Int.ofNat 207, Int.negSucc 220, Int.ofNat 102, Int.negSucc 49, Int.ofNat 15, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 129793757748030, Int.negSucc 278857966209873, Int.ofNat 319460605159256, Int.negSucc 340816330840527, Int.ofNat 306840984014609, Int.negSucc 213660885941474, Int.ofNat 95063751058722, Int.ofNat 1342783450461,
    Int.negSucc 47404803286688, Int.ofNat 48278602423490, Int.negSucc 28859180544487, Int.ofNat 10941471845831, Int.negSucc 2139410124080, Int.negSucc 113550031440, Int.ofNat 148054793263, Int.negSucc 23793527422,
    Int.ofNat 17220251628, Int.negSucc 14184656965, Int.ofNat 1003308305, Int.ofNat 2585901709, Int.negSucc 815980194, Int.ofNat 969417512, Int.negSucc 1597269816, Int.ofNat 242435299,
    Int.ofNat 1462296403, Int.negSucc 1078048033, Int.negSucc 499686144, Int.ofNat 856082170, Int.ofNat 12070875, Int.negSucc 429795432, Int.ofNat 68795814, Int.ofNat 170912965,
    Int.negSucc 35783566, Int.negSucc 59008293, Int.ofNat 7707460, Int.ofNat 17331469, Int.ofNat 1854704, Int.negSucc 3317938, Int.negSucc 2492920, Int.negSucc 552637,
    Int.ofNat 1143933, Int.ofNat 1086190, Int.negSucc 177066, Int.negSucc 790590, Int.negSucc 201485, Int.ofNat 463581, Int.ofNat 269846, Int.negSucc 274278,
    Int.negSucc 225310, Int.ofNat 189619, Int.ofNat 156532, Int.negSucc 153389, Int.negSucc 78550, Int.ofNat 116576, Int.negSucc 4050, Int.negSucc 52954,
    Int.ofNat 44350, Int.negSucc 3434, Int.negSucc 23589, Int.ofNat 13889, Int.negSucc 2873, Int.negSucc 1838, Int.ofNat 3463, Int.negSucc 1432,
    Int.ofNat 476, Int.negSucc 33, Int.negSucc 113, Int.ofNat 41, Int.negSucc 30, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 164782466135901, Int.ofNat 309678958242233, Int.negSucc 236746306020637, Int.ofNat 98737431097291, Int.ofNat 71269367733224, Int.negSucc 200061682950435, Int.ofNat 231203430703292, Int.negSucc 171516234756930,
    Int.ofNat 78570333843405, Int.negSucc 8800850846770, Int.negSucc 18772591549420, Int.ofNat 17792334054567, Int.negSucc 8878872823174, Int.ofNat 2817224105188, Int.negSucc 600633988674, Int.ofNat 109233578637,
    Int.negSucc 12594708371, Int.negSucc 13195843832, Int.ofNat 7281076793, Int.ofNat 1224087854, Int.negSucc 1626488346, Int.ofNat 816350921, Int.negSucc 1600379849, Int.ofNat 966926315,
    Int.ofNat 1152836061, Int.negSucc 1520762000, Int.negSucc 176226565, Int.ofNat 1015102529, Int.negSucc 153339075, Int.negSucc 485912834, Int.ofNat 119968368, Int.ofNat 201448944,
    Int.negSucc 39805208, Int.negSucc 76909670, Int.negSucc 457442, Int.ofNat 24816248, Int.ofNat 9490364, Int.negSucc 4413599, Int.negSucc 6759713, Int.negSucc 1927096,
    Int.ofNat 2712801, Int.ofNat 2748478, Int.negSucc 343478, Int.negSucc 2026704, Int.negSucc 531934, Int.ofNat 1262847, Int.ofNat 654113, Int.negSucc 797362,
    Int.negSucc 500915, Int.ofNat 557903, Int.ofNat 293693, Int.negSucc 424147, Int.negSucc 91971, Int.ofNat 292806, Int.negSucc 72472, Int.negSucc 117714,
    Int.ofNat 118479, Int.negSucc 20155, Int.negSucc 47458, Int.ofNat 39143, Int.negSucc 11798, Int.negSucc 4119, Int.ofNat 8333, Int.negSucc 4697,
    Int.ofNat 1630, Int.negSucc 123, Int.negSucc 322, Int.ofNat 227, Int.negSucc 129, Int.ofNat 48, Int.negSucc 17, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 211723854259685, Int.ofNat 424202281411550, Int.negSucc 404333794754656, Int.ofNat 324951973098682, Int.negSucc 181703689142443, Int.ofNat 22281325680682, Int.ofNat 88748574748689, Int.negSucc 120109643122649,
    Int.ofNat 90381112030615, Int.negSucc 42594373885415, Int.ofNat 8787463075074, Int.ofNat 4040906133995, Int.negSucc 4490545592484, Int.ofNat 2006512030674, Int.negSucc 525821657476, Int.ofNat 103894245209,
    Int.negSucc 25746445085, Int.negSucc 2727298006, Int.ofNat 9655593392, Int.negSucc 3008377004, Int.negSucc 1545944764, Int.ofNat 1609367433, Int.negSucc 959815506, Int.ofNat 501933953,
    Int.ofNat 278174623, Int.negSucc 746328783, Int.ofNat 299085700, Int.ofNat 327476592, Int.negSucc 295954940, Int.negSucc 74896532, Int.ofNat 147630389, Int.ofNat 8722746,
    Int.negSucc 53034310, Int.negSucc 2516991, Int.ofNat 14282830, Int.ofNat 3091527, Int.negSucc 1982474, Int.negSucc 2143113, Int.negSucc 756271, Int.ofNat 872121,
    Int.ofNat 775179, Int.negSucc 117981, Int.negSucc 369683, Int.negSucc 159130, Int.ofNat 92822, Int.ofNat 210916, Int.ofNat 21919, Int.negSucc 195696,
    Int.negSucc 39884, Int.ofNat 167419, Int.ofNat 17962, Int.negSucc 127469, Int.ofNat 11877, Int.ofNat 68216, Int.negSucc 30922, Int.negSucc 9964,
    Int.ofNat 28522, Int.negSucc 15759, Int.negSucc 9420, Int.ofNat 9966, Int.negSucc 3861, Int.ofNat 204, Int.ofNat 2376, Int.negSucc 1383,
    Int.ofNat 543, Int.negSucc 79, Int.negSucc 134, Int.ofNat 87, Int.negSucc 59, Int.ofNat 22, Int.negSucc 9, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 23410989372286, Int.negSucc 32169363071334, Int.negSucc 13641621206795, Int.ofNat 84712983229349, Int.negSucc 152906744816176, Int.ofNat 179857732557676, Int.negSucc 149094017074158, Int.ofNat 81830159013484,
    Int.negSucc 17906189731688, Int.negSucc 16432186593945, Int.ofNat 21739110801453, Int.negSucc 13679142436506, Int.ofNat 5532055774075, Int.negSucc 1501304243996, Int.ofNat 288793018134, Int.negSucc 38823888041,
    Int.negSucc 11904802701, Int.ofNat 9158857835, Int.ofNat 5453689127, Int.negSucc 7023693836, Int.ofNat 620724245, Int.ofNat 2282397975, Int.negSucc 844038072, Int.negSucc 343277966,
    Int.negSucc 165583633, Int.ofNat 375708576, Int.ofNat 339678341, Int.negSucc 499257476, Int.negSucc 147930790, Int.ofNat 364442588, Int.ofNat 34602011, Int.negSucc 188522240,
    Int.negSucc 14510125, Int.ofNat 77190203, Int.ofNat 16478259, Int.negSucc 24035569, Int.negSucc 14203535, Int.ofNat 3219724, Int.ofNat 8620554, Int.ofNat 2756301,
    Int.negSucc 3845976, Int.negSucc 3163930, Int.ofNat 1158334, Int.ofNat 2169855, Int.negSucc 48543, Int.negSucc 1244210, Int.negSucc 262414, Int.ofNat 683306,
    Int.ofNat 260665, Int.negSucc 400904, Int.negSucc 163989, Int.ofNat 275674, Int.ofNat 36886, Int.negSucc 198602, Int.ofNat 73083, Int.ofNat 92148,
    Int.negSucc 91338, Int.ofNat 8362, Int.ofNat 30692, Int.negSucc 29089, Int.ofNat 10013, Int.ofNat 4024, Int.negSucc 5399, Int.ofNat 3504,
    Int.negSucc 1217, Int.ofNat 53, Int.ofNat 164, Int.negSucc 163, Int.ofNat 74, Int.negSucc 32, Int.ofNat 9, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 120346014358947, Int.negSucc 235529698504198, Int.ofNat 208959877097098, Int.negSucc 143903739420847, Int.ofNat 46217946400740, Int.ofNat 48880367870573, Int.negSucc 102172738486905, Int.ofNat 101132689191439,
    Int.negSucc 65544475239539, Int.ofNat 26544932195975, Int.negSucc 3109197884393, Int.negSucc 4067909530364, Int.ofNat 3268352894263, Int.negSucc 1290735985481, Int.ofNat 321464580374, Int.negSucc 62101545075,
    Int.ofNat 1950057189, Int.ofNat 12259100484, Int.negSucc 2595440036, Int.negSucc 6878996825, Int.ofNat 5162620097, Int.ofNat 439591391, Int.negSucc 2602870926, Int.ofNat 1319251569,
    Int.ofNat 325598409, Int.negSucc 692295691, Int.ofNat 250222529, Int.ofNat 117264177, Int.negSucc 165758782, Int.ofNat 42830914, Int.ofNat 63503624, Int.negSucc 44029133,
    Int.negSucc 26850443, Int.ofNat 23997391, Int.ofNat 15790043, Int.negSucc 10189748, Int.negSucc 9961628, Int.ofNat 3020018, Int.ofNat 5616803, Int.negSucc 110371,
    Int.negSucc 2680672, Int.negSucc 638603, Int.ofNat 1028574, Int.ofNat 588973, Int.negSucc 256325, Int.negSucc 389287, Int.negSucc 32730, Int.ofNat 241860,
    Int.ofNat 97526, Int.negSucc 161439, Int.negSucc 67751, Int.ofNat 119663, Int.ofNat 2037, Int.negSucc 84522, Int.ofNat 49441, Int.ofNat 36668,
    Int.negSucc 48020, Int.ofNat 6501, Int.ofNat 12802, Int.negSucc 14665, Int.ofNat 6456, Int.ofNat 1929, Int.negSucc 2853, Int.ofNat 2043,
    Int.negSucc 774, Int.ofNat 13, Int.ofNat 124, Int.negSucc 131, Int.ofNat 64, Int.negSucc 29, Int.ofNat 10, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc3_p2 : List (List Int) := [
  [
    Int.ofNat 104866185329231, Int.negSucc 214410948591316, Int.ofNat 217651089591478, Int.negSucc 198198130576095, Int.ofNat 146481786929889, Int.negSucc 75885354226896, Int.ofNat 13071512626432, Int.ofNat 22056390670688,
    Int.negSucc 28188966047535, Int.ofNat 18277343741559, Int.negSucc 6693016819256, Int.ofNat 372487124330, Int.ofNat 1103899789263, Int.negSucc 673203530125, Int.ofNat 203143225528, Int.negSucc 44705897849,
    Int.ofNat 9717389538, Int.ofNat 7721785232, Int.negSucc 9599850133, Int.negSucc 402609754, Int.ofNat 6497859446, Int.negSucc 3891030549, Int.negSucc 1160827782, Int.ofNat 2714980183,
    Int.negSucc 854697393, Int.negSucc 831414063, Int.ofNat 654951764, Int.ofNat 86533797, Int.negSucc 204642571, Int.ofNat 17657174, Int.ofNat 16100249, Int.negSucc 210311,
    Int.ofNat 21489570, Int.negSucc 5489719, Int.negSucc 18001744, Int.ofNat 1851492, Int.ofNat 9606575, Int.ofNat 1122092, Int.negSucc 3702282, Int.negSucc 1806568,
    Int.ofNat 718455, Int.ofNat 1372988, Int.ofNat 372397, Int.negSucc 791365, Int.negSucc 580765, Int.ofNat 415644, Int.ofNat 489375, Int.negSucc 250442,
    Int.negSucc 334817, Int.ofNat 199768, Int.ofNat 195683, Int.negSucc 184127, Int.negSucc 83787, Int.ofNat 147930, Int.negSucc 4151, Int.negSucc 71562,
    Int.ofNat 44283, Int.ofNat 11, Int.negSucc 25733, Int.ofNat 17433, Int.negSucc 2039, Int.negSucc 3357, Int.ofNat 4118, Int.negSucc 2001,
    Int.ofNat 441, Int.ofNat 85, Int.negSucc 216, Int.ofNat 124, Int.negSucc 63, Int.ofNat 22, Int.negSucc 7, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 135638174830365, Int.ofNat 259223178018339, Int.negSucc 206948475144539, Int.ofNat 94966522287166, Int.ofNat 52750505506151, Int.negSucc 169838469695178, Int.ofNat 201466040083496, Int.negSucc 150631445194897,
    Int.ofNat 68523716031378, Int.negSucc 6554235967186, Int.negSucc 17728856726828, Int.ofNat 16536487450276, Int.negSucc 8354683150951, Int.ofNat 2762052757641, Int.negSucc 625410665453, Int.ofNat 97526979968,
    Int.negSucc 765885678, Int.negSucc 2843960259, Int.negSucc 8875555227, Int.ofNat 7039094668, Int.ofNat 2848010815, Int.negSucc 6043376916, Int.ofNat 1376921484, Int.ofNat 2636123404,
    Int.negSucc 1638155090, Int.negSucc 726472361, Int.ofNat 761149788, Int.ofNat 246005577, Int.negSucc 240062281, Int.negSucc 171159582, Int.ofNat 61640629, Int.ofNat 115470130,
    Int.negSucc 4642219, Int.negSucc 58208576, Int.negSucc 13696953, Int.ofNat 20243093, Int.ofNat 14603892, Int.negSucc 2100006, Int.negSucc 9225076, Int.negSucc 3785902,
    Int.ofNat 4103569, Int.ofNat 4187141, Int.negSucc 1184116, Int.negSucc 3002638, Int.ofNat 17494, Int.ofNat 1840795, Int.ofNat 260320, Int.negSucc 1083247,
    Int.negSucc 209619, Int.ofNat 659667, Int.ofNat 91508, Int.negSucc 434187, Int.ofNat 24546, Int.ofNat 270507, Int.negSucc 113068, Int.negSucc 92617,
    Int.ofNat 112663, Int.negSucc 32468, Int.negSucc 34898, Int.ofNat 38805, Int.negSucc 13966, Int.negSucc 2060, Int.ofNat 6899, Int.negSucc 4662,
    Int.ofNat 1736, Int.negSucc 275, Int.negSucc 214, Int.ofNat 194, Int.negSucc 110, Int.ofNat 45, Int.negSucc 15, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 62552043201861, Int.ofNat 132817418022887, Int.negSucc 151438193042746, Int.ofNat 166052437484935, Int.negSucc 155374301812183, Int.ofNat 108255356054938, Int.negSucc 38387386522097, Int.negSucc 22940486417290,
    Int.ofNat 51765433584039, Int.negSucc 48123674754474, Int.ofNat 29490579607124, Int.negSucc 12692364476724, Int.ofNat 3796414911881, Int.negSucc 761802488632, Int.ofNat 97571720510, Int.negSucc 1715162486,
    Int.negSucc 27162565, Int.negSucc 5537548591, Int.negSucc 2160435601, Int.ofNat 9864981815, Int.negSucc 5531489012, Int.negSucc 3839922088, Int.ofNat 6848135094, Int.negSucc 1846567897,
    Int.negSucc 3438901123, Int.ofNat 2830758364, Int.ofNat 803061761, Int.negSucc 1747569352, Int.ofNat 63564590, Int.ofNat 770880849, Int.negSucc 134962249, Int.negSucc 284123376,
    Int.ofNat 61627723, Int.ofNat 89188762, Int.negSucc 15843826, Int.negSucc 19443454, Int.ofNat 1403518, Int.negSucc 1528191, Int.ofNat 167817, Int.ofNat 5139997,
    Int.ofNat 851993, Int.negSucc 3980870, Int.negSucc 1358569, Int.ofNat 2361127, Int.ofNat 1218405, Int.negSucc 1276527, Int.negSucc 860476, Int.ofNat 699823,
    Int.ofNat 527894, Int.negSucc 409914, Int.negSucc 291798, Int.ofNat 269100, Int.ofNat 115961, Int.negSucc 192232, Int.ofNat 27596, Int.ofNat 97759,
    Int.negSucc 78030, Int.negSucc 2933, Int.ofNat 32953, Int.negSucc 22157, Int.ofNat 5969, Int.ofNat 3839, Int.negSucc 4162, Int.ofNat 2172,
    Int.negSucc 737, Int.ofNat 59, Int.ofNat 33, Int.negSucc 31, Int.ofNat 5, Int.ofNat 0, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 59217113449918, Int.negSucc 111627450338432, Int.ofNat 81867627073731, Int.negSucc 17557846330472, Int.negSucc 67921261947403, Int.ofNat 135627126382569, Int.negSucc 151817924619594, Int.ofNat 116545695464588,
    Int.negSucc 60215768804812, Int.ofNat 15465280278749, Int.ofNat 5010726597375, Int.negSucc 7729628561510, Int.ofNat 4338951066457, Int.negSucc 1501978771149, Int.ofNat 353597951263, Int.negSucc 60130219980,
    Int.ofNat 6937055653, Int.negSucc 5737922941, Int.ofNat 6317736960, Int.ofNat 2863265865, Int.negSucc 9437877119, Int.ofNat 4780463404, Int.ofNat 3887450413, Int.negSucc 5815376368,
    Int.ofNat 712217711, Int.ofNat 3102341863, Int.negSucc 1590256293, Int.negSucc 1019594705, Int.ofNat 948033778, Int.ofNat 245336503, Int.negSucc 362104364, Int.negSucc 69147991,
    Int.ofNat 94406182, Int.ofNat 34263187, Int.negSucc 7534224, Int.negSucc 17458799, Int.negSucc 10765702, Int.ofNat 6008295, Int.ofNat 9153889, Int.negSucc 407427,
    Int.negSucc 4563654, Int.negSucc 1228914, Int.ofNat 1443452, Int.ofNat 1196988, Int.ofNat 17521, Int.negSucc 840730, Int.negSucc 489901, Int.ofNat 605094,
    Int.ofNat 496311, Int.negSucc 493736, Int.negSucc 316037, Int.ofNat 409533, Int.ofNat 83307, Int.negSucc 281892, Int.ofNat 92142, Int.ofNat 114741,
    Int.negSucc 124241, Int.ofNat 14613, Int.ofNat 47021, Int.negSucc 39522, Int.ofNat 12024, Int.ofNat 6698, Int.negSucc 9165, Int.ofNat 5193,
    Int.negSucc 1573, Int.negSucc 190, Int.ofNat 506, Int.negSucc 372, Int.ofNat 185, Int.negSucc 75, Int.ofNat 25, Int.negSucc 7,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 45946342639070, Int.negSucc 92196239681722, Int.ofNat 88993293210238, Int.negSucc 73812940324660, Int.ofNat 42707129577075, Int.negSucc 2788261338219, Int.negSucc 30617445854736, Int.ofNat 45008041274669,
    Int.negSucc 39760597330848, Int.ofNat 24684954494816, Int.negSucc 10780235962452, Int.ofNat 3004128948990, Int.negSucc 329403023525, Int.negSucc 99410666241, Int.ofNat 52110229072, Int.negSucc 13732975770,
    Int.ofNat 2021313466, Int.negSucc 3098226934, Int.ofNat 8297186762, Int.negSucc 5626686215, Int.negSucc 3140458336, Int.ofNat 7314094724, Int.negSucc 3351318205, Int.negSucc 2635850823,
    Int.ofNat 3892385013, Int.negSucc 653417924, Int.negSucc 1869910596, Int.ofNat 1151195465, Int.ofNat 480075539, Int.negSucc 660722616, Int.negSucc 30096439, Int.ofNat 258662765,
    Int.negSucc 30300599, Int.negSucc 83306152, Int.ofNat 15804007, Int.ofNat 25276129, Int.negSucc 4524156, Int.negSucc 8196633, Int.ofNat 616468, Int.ofNat 3193205,
    Int.ofNat 290371, Int.negSucc 1613706, Int.negSucc 333918, Int.ofNat 1020177, Int.ofNat 174975, Int.negSucc 701631, Int.negSucc 9924, Int.ofNat 455324,
    Int.negSucc 86648, Int.negSucc 246195, Int.ofNat 104386, Int.ofNat 88974, Int.negSucc 80241, Int.negSucc 376, Int.ofNat 49515, Int.negSucc 26429,
    Int.negSucc 17729, Int.ofNat 18244, Int.negSucc 4615, Int.negSucc 3208, Int.ofNat 5691, Int.negSucc 2287, Int.negSucc 12, Int.ofNat 669,
    Int.negSucc 597, Int.ofNat 233, Int.negSucc 59, Int.negSucc 13, Int.ofNat 19, Int.negSucc 11, Int.ofNat 5, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 96909911020572, Int.negSucc 195393801199140, Int.ofNat 190212237391154, Int.negSucc 160305123962413, Int.ofNat 101779633404267, Int.negSucc 33152527357449, Int.negSucc 18475222784034, Int.ofNat 38334647972265,
    Int.negSucc 31943034770591, Int.ofNat 15859942011243, Int.negSucc 3450084485056, Int.negSucc 1510352477071, Int.ofNat 1759704454670, Int.negSucc 812103917071, Int.ofNat 220428572348, Int.negSucc 38684625936,
    Int.ofNat 2237117929, Int.ofNat 2654040663, Int.ofNat 3782484154, Int.negSucc 8340119290, Int.ofNat 3538045740, Int.ofNat 4329000037, Int.negSucc 5959565199, Int.ofNat 906824834,
    Int.ofNat 3351059122, Int.negSucc 2205634311, Int.negSucc 896284237, Int.ofNat 1386602551, Int.ofNat 31841671, Int.negSucc 565433547, Int.ofNat 54632080, Int.ofNat 184647951,
    Int.negSucc 8172303, Int.negSucc 52311991, Int.negSucc 9812010, Int.ofNat 9822795, Int.ofNat 7012581, Int.ofNat 2557376, Int.negSucc 1501064, Int.negSucc 4326196,
    Int.negSucc 1412849, Int.ofNat 3086531, Int.ofNat 2099313, Int.negSucc 1729575, Int.negSucc 1778123, Int.ofNat 917683, Int.ofNat 1218152, Int.negSucc 534953,
    Int.negSucc 722596, Int.ofNat 363764, Int.ofNat 370509, Int.negSucc 289616, Int.negSucc 137634, Int.ofNat 235033, Int.negSucc 18306, Int.negSucc 126352,
    Int.ofNat 77191, Int.ofNat 7060, Int.negSucc 39255, Int.ofNat 27449, Int.negSucc 4431, Int.negSucc 5551, Int.ofNat 5760, Int.negSucc 2991,
    Int.ofNat 758, Int.ofNat 68, Int.negSucc 223, Int.ofNat 145, Int.negSucc 67, Int.ofNat 25, Int.negSucc 7, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 171758470179145, Int.ofNat 327949441312696, Int.negSucc 257217379835572, Int.ofNat 102705827542215, Int.ofNat 99424770297542, Int.negSucc 252482614859931, Int.ofNat 280998262718745, Int.negSucc 196191327533206,
    Int.ofNat 76018736761513, Int.ofNat 7537409620051, Int.negSucc 34841273391380, Int.ofNat 27628059161197, Int.negSucc 13231878167503, Int.ofNat 4286034488879, Int.negSucc 964545550641, Int.ofNat 153383177293,
    Int.negSucc 14104106613, Int.ofNat 2690143513, Int.negSucc 3221525294, Int.negSucc 5602859621, Int.ofNat 10791418070, Int.negSucc 3037548473, Int.negSucc 7600960561, Int.ofNat 7409269745,
    Int.ofNat 1450855508, Int.negSucc 5567118720, Int.ofNat 1230655515, Int.ofNat 2666730268, Int.negSucc 1237089304, Int.negSucc 1014596251, Int.ofNat 636335785, Int.ofNat 363103478,
    Int.negSucc 229461734, Int.negSucc 131392797, Int.ofNat 53661082, Int.ofNat 42060317, Int.ofNat 902566, Int.negSucc 6612983, Int.negSucc 9451816, Int.negSucc 4719081,
    Int.ofNat 6052183, Int.ofNat 6044736, Int.negSucc 2293333, Int.negSucc 4408601, Int.ofNat 333355, Int.ofNat 2671071, Int.ofNat 334577, Int.negSucc 1552470,
    Int.negSucc 384111, Int.ofNat 956528, Int.ofNat 207718, Int.negSucc 651974, Int.ofNat 25441, Int.ofNat 419118, Int.negSucc 193201, Int.negSucc 150825,
    Int.ofNat 184824, Int.negSucc 44006, Int.negSucc 54927, Int.ofNat 60046, Int.negSucc 21733, Int.negSucc 4899, Int.ofNat 10974, Int.negSucc 7194,
    Int.ofNat 2551, Int.negSucc 237, Int.negSucc 392, Int.ofNat 335, Int.negSucc 174, Int.ofNat 70, Int.negSucc 23, Int.ofNat 6,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 66919743025225, Int.ofNat 144247367353123, Int.negSucc 170366920371173, Int.ofNat 193544642777861, Int.negSucc 184706056810519, Int.ofNat 126816168097341, Int.negSucc 36901983893310, Int.negSucc 42612477312642,
    Int.ofNat 78540981730470, Int.negSucc 70699844196998, Int.ofNat 43068600449903, Int.negSucc 18692650057670, Int.ofNat 5732067687597, Int.negSucc 1204688593894, Int.ofNat 164411859460, Int.negSucc 4061563880,
    Int.negSucc 8168269131, Int.ofNat 6168769585, Int.negSucc 10135662091, Int.ofNat 7697580928, Int.ofNat 4472963284, Int.negSucc 12481994019, Int.ofNat 6875134367, Int.ofNat 5014320060,
    Int.negSucc 8635835815, Int.ofNat 1397715019, Int.ofNat 4892255079, Int.negSucc 2757770087, Int.negSucc 1737560357, Int.ofNat 1812950922, Int.ofNat 419831657, Int.negSucc 812322356,
    Int.negSucc 82692150, Int.ofNat 278907043, Int.ofNat 28819957, Int.negSucc 68385153, Int.negSucc 17361023, Int.ofNat 3061135, Int.ofNat 7912788, Int.ofNat 10125404,
    Int.negSucc 1452644, Int.negSucc 8683599, Int.negSucc 1160456, Int.ofNat 5136866, Int.ofNat 1532035, Int.negSucc 2593449, Int.negSucc 1186051, Int.ofNat 1254183,
    Int.ofNat 789162, Int.negSucc 673843, Int.negSucc 500811, Int.ofNat 473882, Int.ofNat 246814, Int.negSucc 374789, Int.ofNat 11680, Int.ofNat 197525,
    Int.negSucc 129719, Int.negSucc 10698, Int.ofNat 65373, Int.negSucc 40483, Int.ofNat 6914, Int.ofNat 7987, Int.negSucc 7969, Int.ofNat 3739,
    Int.negSucc 1005, Int.ofNat 1, Int.ofNat 126, Int.negSucc 62, Int.ofNat 12, Int.ofNat 3, Int.negSucc 4, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc3_p3 : List (List Int) := [
  [
    Int.ofNat 173086168040028, Int.negSucc 333062300545472, Int.ofNat 268038224883634, Int.negSucc 117279242804661, Int.negSucc 89703604473841, Int.ofNat 258178296595504, Int.negSucc 305891315312884, Int.ofNat 233104484926461,
    Int.negSucc 112022413791821, Int.ofNat 18063109239246, Int.ofNat 21268426839659, Int.negSucc 22318138744343, Int.ofNat 11753847537674, Int.negSucc 4015572664583, Int.ofNat 942013255137, Int.negSucc 159386304854,
    Int.ofNat 17092502439, Int.negSucc 658715979, Int.negSucc 1703515783, Int.ofNat 10490568320, Int.negSucc 12310624056, Int.negSucc 9412826, Int.ofNat 12194182787, Int.negSucc 8984427898,
    Int.negSucc 3888788326, Int.ofNat 8420995952, Int.negSucc 1231388060, Int.negSucc 4447803582, Int.ofNat 1963598069, Int.ofNat 1692853728, Int.negSucc 1155517398, Int.negSucc 554221749,
    Int.ofNat 451819254, Int.ofNat 194877750, Int.negSucc 120518249, Int.negSucc 80498457, Int.ofNat 11261884, Int.ofNat 33039377, Int.ofNat 11119784, Int.negSucc 10858102,
    Int.negSucc 9308337, Int.ofNat 1915922, Int.ofNat 4412236, Int.ofNat 709759, Int.negSucc 1240061, Int.negSucc 1125085, Int.negSucc 119948, Int.ofNat 1060358,
    Int.ofNat 403973, Int.negSucc 938351, Int.negSucc 226033, Int.ofNat 753077, Int.negSucc 54745, Int.negSucc 463020, Int.ofNat 233841, Int.ofNat 138837,
    Int.negSucc 209865, Int.ofNat 61086, Int.ofNat 60701, Int.negSucc 68313, Int.ofNat 26083, Int.ofNat 5866, Int.negSucc 13688, Int.ofNat 8817,
    Int.negSucc 3058, Int.ofNat 78, Int.ofNat 666, Int.negSucc 536, Int.ofNat 278, Int.negSucc 114, Int.ofNat 39, Int.negSucc 11,
    Int.ofNat 3, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 10216892998905, Int.negSucc 32412119730488, Int.ofNat 71106688644727, Int.negSucc 130036576466549, Int.ofNat 176618349608782, Int.negSucc 171052918316114, Int.ofNat 106330407611825, Int.negSucc 19336961263987,
    Int.negSucc 42227097469365, Int.ofNat 58698671382834, Int.negSucc 43999250683807, Int.ofNat 22520153736087, Int.negSucc 8222390948417, Int.ofNat 2149364545941, Int.negSucc 398444500914, Int.ofNat 42658609519,
    Int.ofNat 6990825212, Int.negSucc 8822951664, Int.ofNat 9329842614, Int.negSucc 4996817021, Int.negSucc 6062117844, Int.ofNat 12508115528, Int.negSucc 6240062522, Int.negSucc 5888147172,
    Int.ofNat 9463335053, Int.negSucc 1388120355, Int.negSucc 5834968710, Int.ofNat 3381740684, Int.ofNat 2167688817, Int.negSucc 2414689000, Int.negSucc 501064844, Int.ofNat 1167398863,
    Int.ofNat 70238962, Int.negSucc 446440430, Int.negSucc 24086292, Int.ofNat 141508611, Int.ofNat 27360563, Int.negSucc 34951455, Int.negSucc 20522778, Int.ofNat 3816188,
    Int.ofNat 10427868, Int.ofNat 2668597, Int.negSucc 3646482, Int.negSucc 2558525, Int.ofNat 455695, Int.ofNat 1536700, Int.ofNat 652033, Int.negSucc 929060,
    Int.negSucc 784417, Int.ofNat 685808, Int.ofNat 531775, Int.negSucc 570834, Int.negSucc 181758, Int.ofNat 430352, Int.negSucc 94815, Int.negSucc 199957,
    Int.ofNat 165554, Int.negSucc 6644, Int.negSucc 67408, Int.ofNat 51472, Int.negSucc 12146, Int.negSucc 8574, Int.ofNat 10092, Int.negSucc 5318,
    Int.ofNat 1468, Int.ofNat 64, Int.negSucc 320, Int.ofNat 203, Int.negSucc 84, Int.ofNat 26, Int.negSucc 6, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 104262505896179, Int.ofNat 203060886912220, Int.negSucc 171197757116105, Int.ofNat 90185667216798, Int.ofNat 29014328150858, Int.negSucc 135865034607835, Int.ofNat 179723448692455, Int.negSucc 151820148200934,
    Int.ofNat 86860540039999, Int.negSucc 28642694402970, Int.negSucc 1559750630348, Int.ofNat 8263369590958, Int.negSucc 5341956310871, Int.ofNat 2000818807537, Int.negSucc 499122055283, Int.ofNat 91683748008,
    Int.negSucc 11823312923, Int.ofNat 54930630, Int.ofNat 2442972357, Int.negSucc 8162190162, Int.ofNat 8809452113, Int.ofNat 363944812, Int.negSucc 9255871107, Int.ofNat 6894882985,
    Int.ofNat 2777501230, Int.negSucc 6592633925, Int.ofNat 1373057208, Int.ofNat 3383415307, Int.negSucc 1898937718, Int.negSucc 1151850210, Int.ofNat 1115953955, Int.ofNat 290392522,
    Int.negSucc 450206880, Int.negSucc 75311446, Int.ofNat 135716236, Int.ofNat 34144553, Int.negSucc 28399391, Int.negSucc 19354618, Int.ofNat 1480050, Int.ofNat 8743083,
    Int.ofNat 2125877, Int.negSucc 2460981, Int.negSucc 1172455, Int.negSucc 209586, Int.ofNat 267062, Int.ofNat 938347, Int.ofNat 46082, Int.negSucc 890646,
    Int.negSucc 52844, Int.ofNat 631635, Int.negSucc 18626, Int.negSucc 394721, Int.ofNat 104760, Int.ofNat 214360, Int.negSucc 157537, Int.negSucc 57775,
    Int.ofNat 120781, Int.negSucc 41411, Int.negSucc 29903, Int.ofNat 40706, Int.negSucc 17542, Int.negSucc 2487, Int.ofNat 8069, Int.negSucc 5641,
    Int.ofNat 2079, Int.negSucc 132, Int.negSucc 411, Int.ofNat 353, Int.negSucc 191, Int.ofNat 81, Int.negSucc 28, Int.ofNat 8,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 9039379901108, Int.negSucc 10416404282007, Int.negSucc 16619412020305, Int.ofNat 62954569110724, Int.negSucc 108204038763909, Int.ofNat 121549027593400, Int.negSucc 90942455265010, Int.ofNat 36171011423803,
    Int.ofNat 9847002350149, Int.negSucc 28828805263439, Int.ofNat 25366413362163, Int.negSucc 14192181830901, Int.ofNat 5556149378884, Int.negSucc 1548935277609, Int.ofNat 306583101672, Int.negSucc 37433833467,
    Int.negSucc 3774731758, Int.ofNat 6083595052, Int.negSucc 5422380880, Int.ofNat 2558489728, Int.ofNat 3841786725, Int.negSucc 7862617543, Int.ofNat 4161274185, Int.ofNat 3774956796,
    Int.negSucc 6499627078, Int.ofNat 1130945815, Int.ofNat 4110001021, Int.negSucc 2548105702, Int.negSucc 1554437811, Int.ofNat 1867582121, Int.ofNat 356067872, Int.negSucc 946874936,
    Int.negSucc 40392600, Int.ofNat 391160302, Int.ofNat 10026088, Int.negSucc 141392388, Int.negSucc 17202348, Int.ofNat 45182485, Int.ofNat 14837615, Int.negSucc 11805121,
    Int.negSucc 8028440, Int.ofNat 1562004, Int.ofNat 2880018, Int.ofNat 934569, Int.negSucc 426733, Int.negSucc 1190678, Int.negSucc 297101, Int.ofNat 946742,
    Int.ofNat 284830, Int.negSucc 659153, Int.negSucc 118054, Int.ofNat 444201, Int.negSucc 16822, Int.negSucc 279483, Int.ofNat 111411, Int.ofNat 105778,
    Int.negSucc 118667, Int.ofNat 23575, Int.ofNat 40459, Int.negSucc 38508, Int.ofNat 12557, Int.ofNat 3972, Int.negSucc 7138, Int.ofNat 4302,
    Int.negSucc 1456, Int.ofNat 110, Int.ofNat 209, Int.negSucc 166, Int.ofNat 80, Int.negSucc 29, Int.ofNat 8, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 49312954350850, Int.negSucc 97369059385371, Int.ofNat 86267500324511, Int.negSucc 53299786861599, Int.ofNat 88833843074, Int.ofNat 52917764520058, Int.negSucc 81333038151181, Int.ofNat 76488635658435,
    Int.negSucc 50212142499128, Int.ofNat 22216626864893, Int.negSucc 4851148070301, Int.negSucc 1307099611629, Int.ofNat 1647625184658, Int.negSucc 733749229127, Int.ofNat 200601046251, Int.negSucc 40501309083,
    Int.ofNat 6083594860, Int.ofNat 36231397, Int.negSucc 1413583522, Int.ofNat 4202034236, Int.negSucc 4578733979, Int.negSucc 58224777, Int.ofNat 4749675853, Int.negSucc 3778573949,
    Int.negSucc 1198744198, Int.ofNat 3518331741, Int.negSucc 1029262329, Int.negSucc 1711632903, Int.ofNat 1233935096, Int.ofNat 494026223, Int.negSucc 726647208, Int.negSucc 55478838,
    Int.ofNat 310059577, Int.negSucc 26406978, Int.negSucc 108065469, Int.ofNat 20684000, Int.ofNat 32759408, Int.negSucc 9821699, Int.negSucc 8952917, Int.ofNat 4628654,
    Int.ofNat 2182046, Int.negSucc 2469545, Int.negSucc 356117, Int.ofNat 1320212, Int.negSucc 78333, Int.negSucc 576708, Int.ofNat 77213, Int.ofNat 159607,
    Int.ofNat 37889, Int.negSucc 42453, Int.negSucc 98028, Int.ofNat 90529, Int.ofNat 56359, Int.negSucc 118447, Int.ofNat 21266, Int.ofNat 63746,
    Int.negSucc 52349, Int.ofNat 4109, Int.ofNat 24335, Int.negSucc 20444, Int.ofNat 5332, Int.ofNat 3742, Int.negSucc 5076, Int.ofNat 2896,
    Int.negSucc 831, Int.negSucc 136, Int.ofNat 328, Int.negSucc 237, Int.ofNat 121, Int.negSucc 49, Int.ofNat 17, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 9807958795717, Int.ofNat 15818940885955, Int.negSucc 1350476768744, Int.negSucc 25636584525414, Int.ofNat 55163390452255, Int.negSucc 69312464210528, Int.ofNat 58510427364079, Int.negSucc 30892708463846,
    Int.ofNat 4142179849825, Int.ofNat 9805400816865, Int.negSucc 11165235973144, Int.ofNat 6924865944169, Int.negSucc 2897658072922, Int.ofNat 851492149199, Int.negSucc 176719835640, Int.ofNat 23515131300,
    Int.ofNat 1299024134, Int.negSucc 2902920727, Int.ofNat 2256770430, Int.negSucc 1084611430, Int.negSucc 1626709150, Int.ofNat 3651247633, Int.negSucc 2117768273, Int.negSucc 1773878128,
    Int.ofNat 3267899303, Int.negSucc 586666574, Int.negSucc 2126365535, Int.ofNat 1300753356, Int.ofNat 859043962, Int.negSucc 981304249, Int.negSucc 233312352, Int.ofNat 521241129,
    Int.ofNat 43729954, Int.negSucc 228046559, Int.negSucc 8648768, Int.ofNat 86179304, Int.ofNat 5081333, Int.negSucc 27101188, Int.negSucc 3654162, Int.ofNat 5665947,
    Int.ofNat 1960261, Int.ofNat 594250, Int.negSucc 879255, Int.negSucc 1542868, Int.ofNat 433363, Int.ofNat 1061204, Int.negSucc 237124, Int.negSucc 498520,
    Int.ofNat 59140, Int.ofNat 205697, Int.ofNat 82734, Int.negSucc 145514, Int.negSucc 87216, Int.ofNat 148136, Int.negSucc 11972, Int.negSucc 90269,
    Int.ofNat 68934, Int.ofNat 2434, Int.negSucc 35049, Int.ofNat 25012, Int.negSucc 5250, Int.negSucc 5174, Int.ofNat 5791, Int.negSucc 3028,
    Int.ofNat 804, Int.ofNat 115, Int.negSucc 264, Int.ofNat 175, Int.negSucc 81, Int.ofNat 30, Int.negSucc 9, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21604428147310, Int.ofNat 43460909988953, Int.negSucc 41115656442452, Int.ofNat 30365846769883, Int.negSucc 9805953722238, Int.negSucc 14008123594265, Int.ofNat 30618696863281, Int.negSucc 33766770330880,
    Int.ofNat 25694536065406, Int.negSucc 13999572387686, Int.ofNat 5131648194514, Int.negSucc 913229642179, Int.negSucc 193765651981, Int.ofNat 187216545728, Int.negSucc 63756987525, Int.ofNat 14985751840,
    Int.negSucc 2625029928, Int.negSucc 47594810, Int.ofNat 542130068, Int.negSucc 1601957386, Int.ofNat 1865998501, Int.negSucc 92739614, Int.negSucc 1857065049, Int.ofNat 1619396822,
    Int.ofNat 363181263, Int.negSucc 1469343470, Int.ofNat 554350999, Int.ofNat 696935568, Int.negSucc 617761633, Int.negSucc 179539955, Int.ofNat 379213951, Int.negSucc 7426036,
    Int.negSucc 179074875, Int.ofNat 39615058, Int.ofNat 73140227, Int.negSucc 29991658, Int.negSucc 26982695, Int.ofNat 16597403, Int.ofNat 8973542, Int.negSucc 7405541,
    Int.negSucc 2694930, Int.ofNat 2460358, Int.ofNat 903554, Int.negSucc 349614, Int.negSucc 590838, Int.negSucc 207932, Int.ofNat 563313, Int.ofNat 104494,
    Int.negSucc 447880, Int.ofNat 105967, Int.ofNat 246817, Int.negSucc 176421, Int.negSucc 64769, Int.ofNat 118329, Int.negSucc 29751, Int.negSucc 36908,
    Int.ofNat 38172, Int.negSucc 7157, Int.negSucc 11587, Int.ofNat 10889, Int.negSucc 3651, Int.negSucc 1281, Int.ofNat 2237, Int.negSucc 1371,
    Int.ofNat 431, Int.ofNat 32, Int.negSucc 139, Int.ofNat 105, Int.negSucc 55, Int.ofNat 23, Int.negSucc 8, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 8862103390958, Int.negSucc 16134180667892, Int.ofNat 9047840980700, Int.ofNat 6089672837856, Int.negSucc 25150655813044, Int.ofNat 38051650618578, Int.negSucc 37388919398624, Int.ofNat 25109572846742,
    Int.negSucc 10035068278199, Int.negSucc 95458388521, Int.ofNat 3492897847135, Int.negSucc 2865309931663, Int.ofNat 1373162883886, Int.negSucc 442090244465, Int.ofNat 98655185980, Int.negSucc 14636378249,
    Int.ofNat 14164633, Int.ofNat 1118942343, Int.negSucc 672787868, Int.ofNat 387003544, Int.ofNat 473865964, Int.negSucc 1368532498, Int.ofNat 887335425, Int.ofNat 706090794,
    Int.negSucc 1339263397, Int.ofNat 187644203, Int.ofNat 922337613, Int.negSucc 492062046, Int.negSucc 419416605, Int.ofNat 392028271, Int.ofNat 143377320, Int.negSucc 216286561,
    Int.negSucc 40004994, Int.ofNat 94954018, Int.ofNat 9050455, Int.negSucc 33189484, Int.negSucc 910806, Int.ofNat 7748090, Int.negSucc 655891, Int.ofNat 141837,
    Int.ofNat 507678, Int.negSucc 1218972, Int.negSucc 250328, Int.ofNat 544257, Int.ofNat 283291, Int.ofNat 17574, Int.negSucc 464873, Int.negSucc 126083,
    Int.ofNat 539661, Int.negSucc 11490, Int.negSucc 417755, Int.ofNat 158948, Int.ofNat 194105, Int.negSucc 195131, Int.negSucc 4699, Int.ofNat 112280,
    Int.negSucc 66917, Int.negSucc 8567, Int.ofNat 35573, Int.negSucc 22736, Int.ofNat 3485, Int.ofNat 5276, Int.negSucc 5263, Int.ofNat 2581,
    Int.negSucc 612, Int.negSucc 154, Int.ofNat 256, Int.negSucc 164, Int.ofNat 76, Int.negSucc 28, Int.ofNat 9, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc3_p4 : List (List Int) := [
  [
    Int.ofNat 7498975071005, Int.negSucc 15617638291375, Int.ofNat 16726056234539, Int.negSucc 16356077870095, Int.ofNat 12537324982065, Int.negSucc 5226550997235, Int.negSucc 2910531836875, Int.ofNat 8269783029052,
    Int.negSucc 9146472140346, Int.ofNat 6736971353496, Int.negSucc 3561450081753, Int.ofNat 1343107996598, Int.negSucc 341373704275, Int.ofNat 50068316024, Int.negSucc 767746345, Int.negSucc 2206648017,
    Int.ofNat 840701536, Int.ofNat 2955756, Int.negSucc 179468049, Int.ofNat 459275815, Int.negSucc 608236817, Int.ofNat 119582883, Int.ofNat 567398677, Int.negSucc 614934570,
    Int.negSucc 52052320, Int.ofNat 558973678, Int.negSucc 269905987, Int.negSucc 280527656, Int.ofNat 290670999, Int.ofNat 78626262, Int.negSucc 188722434, Int.ofNat 1338595,
    Int.ofNat 94420961, Int.negSucc 16021447, Int.negSucc 39689848, Int.ofNat 11314085, Int.ofNat 14512270, Int.negSucc 5256756, Int.negSucc 4804639, Int.ofNat 1722232,
    Int.ofNat 1771523, Int.negSucc 399761, Int.negSucc 1021700, Int.ofNat 275019, Int.ofNat 710461, Int.negSucc 480976, Int.negSucc 352760, Int.ofNat 529282,
    Int.ofNat 26738, Int.negSucc 353656, Int.ofNat 145363, Int.ofNat 123014, Int.negSucc 153951, Int.ofNat 21410, Int.ofNat 70222, Int.negSucc 51922,
    Int.ofNat 2647, Int.ofNat 20028, Int.negSucc 15384, Int.ofNat 3674, Int.ofNat 2371, Int.negSucc 2874, Int.ofNat 1462, Int.negSucc 361,
    Int.negSucc 57, Int.ofNat 106, Int.negSucc 59, Int.ofNat 20, Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6708063810160, Int.ofNat 13017425350788, Int.negSucc 10384873388778, Int.ofNat 3383596300246, Int.ofNat 7027570782871, Int.negSucc 16209549314000, Int.ofNat 19480292276166, Int.negSucc 16059746050021,
    Int.ofNat 9265453350006, Int.negSucc 3277326036859, Int.ofNat 116846697440, Int.ofNat 677411384943, Int.negSucc 471496577485, Int.ofNat 180585750912, Int.negSucc 45078050554, Int.ofNat 7592629852,
    Int.negSucc 345199911, Int.negSucc 383353646, Int.ofNat 127897908, Int.negSucc 106219803, Int.negSucc 69166011, Int.ofNat 419577677, Int.negSucc 325611099, Int.negSucc 237765318,
    Int.ofNat 478128856, Int.negSucc 47627291, Int.negSucc 354271092, Int.ofNat 168070537, Int.ofNat 173307870, Int.negSucc 142663761, Int.negSucc 60603556, Int.ofNat 74982878,
    Int.ofNat 17477125, Int.negSucc 25521679, Int.negSucc 6556373, Int.ofNat 3395707, Int.ofNat 3658303, Int.ofNat 2356272, Int.negSucc 1638222, Int.negSucc 2074835,
    Int.negSucc 22577, Int.ofNat 867353, Int.ofNat 1016219, Int.negSucc 267937, Int.negSucc 1315058, Int.ofNat 238847, Int.ofNat 1081818, Int.negSucc 359933,
    Int.negSucc 618738, Int.ofNat 382515, Int.ofNat 225159, Int.negSucc 290289, Int.negSucc 11359, Int.ofNat 153158, Int.negSucc 59857, Int.negSucc 40697,
    Int.ofNat 48501, Int.negSucc 11018, Int.negSucc 13078, Int.ofNat 12754, Int.negSucc 4074, Int.negSucc 1436, Int.ofNat 2360, Int.negSucc 1359,
    Int.ofNat 395, Int.ofNat 38, Int.negSucc 122, Int.ofNat 86, Int.negSucc 42, Int.ofNat 16, Int.negSucc 5, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 111269519101, Int.ofNat 637693230799, Int.negSucc 2297784323606, Int.ofNat 5487280850840, Int.negSucc 8969470814960, Int.ofNat 10457858884473, Int.negSucc 8715951080892, Int.ofNat 4799533189436,
    Int.negSucc 1026760511593, Int.negSucc 1016320848819, Int.ofNat 1339176876236, Int.negSucc 861487826852, Int.ofNat 366497898606, Int.negSucc 108622763758, Int.ofNat 22503930578, Int.negSucc 2945152591,
    Int.negSucc 23952185, Int.ofNat 49655268, Int.ofNat 83131674, Int.negSucc 98430239, Int.ofNat 141873648, Int.negSucc 97910414, Int.negSucc 108798133, Int.ofNat 235806910,
    Int.negSucc 45663870, Int.negSucc 217096166, Int.ofNat 145234588, Int.ofNat 118819514, Int.negSucc 146667966, Int.negSucc 35448892, Int.ofNat 93423763, Int.ofNat 2915075,
    Int.negSucc 40458642, Int.negSucc 2651273, Int.ofNat 10947709, Int.ofNat 7585595, Int.negSucc 576281, Int.negSucc 7527220, Int.negSucc 1313853, Int.ofNat 4266615,
    Int.ofNat 1141694, Int.negSucc 1212478, Int.negSucc 991798, Int.negSucc 319544, Int.ofNat 1010996, Int.ofNat 567376, Int.negSucc 942926, Int.negSucc 257383,
    Int.ofNat 710243, Int.negSucc 43380, Int.negSucc 413892, Int.ofNat 161210, Int.ofNat 161113, Int.negSucc 146927, Int.negSucc 7641, Int.ofNat 73488,
    Int.negSucc 38802, Int.negSucc 7779, Int.ofNat 20572, Int.negSucc 11228, Int.ofNat 744, Int.ofNat 3136, Int.negSucc 2583, Int.ofNat 1090,
    Int.negSucc 172, Int.negSucc 123, Int.ofNat 130, Int.negSucc 74, Int.ofNat 31, Int.negSucc 11, Int.ofNat 3, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2658102624671, Int.negSucc 5386456640388, Int.ofNat 5242663824492, Int.negSucc 4175439388321, Int.ofNat 1893715406981, Int.ofNat 978270907072, Int.negSucc 3223128349486, Int.ofNat 3949026001529,
    Int.negSucc 3234052680607, Int.ofNat 1906269460909, Int.negSucc 790376413343, Int.ofNat 200966097620, Int.negSucc 10823860994, Int.negSucc 13376195227, Int.ofNat 5827642252, Int.negSucc 1388690039,
    Int.ofNat 127820957, Int.ofNat 99696553, Int.negSucc 29608455, Int.ofNat 21089887, Int.negSucc 10043523, Int.negSucc 77173991, Int.ofNat 90456378, Int.ofNat 34843058,
    Int.negSucc 127284513, Int.ofNat 34953224, Int.ofNat 99924097, Int.negSucc 72586980, Int.negSucc 42105412, Int.ofNat 60868566, Int.ofNat 4360111, Int.negSucc 26944146,
    Int.ofNat 496353, Int.ofNat 2393679, Int.ofNat 7095242, Int.ofNat 5457591, Int.negSucc 10209710, Int.negSucc 4707923, Int.ofNat 7386655, Int.ofNat 2754508,
    Int.negSucc 3290794, Int.negSucc 1844344, Int.ofNat 807802, Int.ofNat 1563042, Int.negSucc 85483, Int.negSucc 1267820, Int.ofNat 172724, Int.ofNat 826249,
    Int.negSucc 305531, Int.negSucc 395390, Int.ofNat 277832, Int.ofNat 103302, Int.negSucc 168853, Int.ofNat 27564, Int.ofNat 61934, Int.negSucc 43669,
    Int.negSucc 880, Int.ofNat 16834, Int.negSucc 10217, Int.ofNat 1021, Int.ofNat 2468, Int.negSucc 1988, Int.ofNat 739, Int.negSucc 42,
    Int.negSucc 130, Int.ofNat 97, Int.negSucc 43, Int.ofNat 13, Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1504716798094, Int.ofNat 2913045525328, Int.negSucc 2229881045506, Int.ofNat 375619070449, Int.ofNat 2384645382459, Int.negSucc 4782426656433, Int.ofNat 5550965764273, Int.negSucc 4503257200243,
    Int.ofNat 2569524481000, Int.negSucc 896995520970, Int.ofNat 24961071231, Int.ofNat 189838001759, Int.negSucc 130635366268, Int.ofNat 49789151058, Int.negSucc 12349858755, Int.ofNat 2045341352,
    Int.negSucc 110142590, Int.negSucc 46580136, Int.negSucc 32507514, Int.ofNat 16265040, Int.negSucc 13517379, Int.ofNat 43382336, Int.negSucc 4985340, Int.negSucc 70288310,
    Int.ofNat 38833483, Int.ofNat 68325324, Int.negSucc 63564334, Int.negSucc 39088566, Int.ofNat 63138698, Int.ofNat 6438763, Int.negSucc 37891248, Int.ofNat 2714561,
    Int.ofNat 10576365, Int.ofNat 6132556, Int.ofNat 2983068, Int.negSucc 13680110, Int.negSucc 5107288, Int.ofNat 12834464, Int.ofNat 3705334, Int.negSucc 7872646,
    Int.negSucc 2678825, Int.ofNat 3737026, Int.ofNat 2189356, Int.negSucc 1770563, Int.negSucc 1640576, Int.ofNat 1112477, Int.ofNat 960713, Int.negSucc 793151,
    Int.negSucc 385646, Int.ofNat 491469, Int.ofNat 53713, Int.negSucc 241614, Int.ofNat 62108, Int.ofNat 81902, Int.negSucc 60030, Int.negSucc 6140,
    Int.ofNat 26074, Int.negSucc 11588, Int.negSucc 2799, Int.ofNat 5648, Int.negSucc 2681, Int.ofNat 44, Int.ofNat 744, Int.negSucc 538,
    Int.ofNat 201, Int.negSucc 21, Int.negSucc 27, Int.ofNat 24, Int.negSucc 12, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 92924194312, Int.negSucc 107523189898, Int.negSucc 281150993894, Int.ofNat 1153289491332, Int.negSucc 2248549749528, Int.ofNat 2923056859299, Int.negSucc 2716087683876, Int.ofNat 1780994603448,
    Int.negSucc 710465943746, Int.ofNat 7585031794, Int.ofNat 227270175018, Int.negSucc 187981525910, Int.ofNat 90059117873, Int.negSucc 28947606165, Int.ofNat 6418710704, Int.negSucc 945854250,
    Int.ofNat 46118136, Int.negSucc 3264677, Int.ofNat 22897099, Int.negSucc 7098273, Int.ofNat 5048716, Int.negSucc 10015900, Int.negSucc 5395529, Int.ofNat 18655473,
    Int.ofNat 8194858, Int.negSucc 24197548, Int.negSucc 10250497, Int.ofNat 32147517, Int.negSucc 2690469, Int.negSucc 27266887, Int.ofNat 11987599, Int.ofNat 11169960,
    Int.negSucc 4864796, Int.ofNat 1109759, Int.negSucc 7339279, Int.negSucc 4331329, Int.ofNat 12456251, Int.ofNat 3247393, Int.negSucc 10453979, Int.negSucc 2152944,
    Int.ofNat 6585557, Int.ofNat 1679579, Int.negSucc 3870504, Int.negSucc 1195170, Int.ofNat 2392925, Int.ofNat 570654, Int.negSucc 1449971, Int.negSucc 69359,
    Int.ofNat 755952, Int.negSucc 160696, Int.negSucc 308471, Int.ofNat 176903, Int.ofNat 75623, Int.negSucc 105860, Int.ofNat 13602, Int.ofNat 36350,
    Int.negSucc 24289, Int.negSucc 241, Int.ofNat 8992, Int.negSucc 5680, Int.ofNat 879, Int.ofNat 1130, Int.negSucc 1067, Int.ofNat 484,
    Int.negSucc 98, Int.negSucc 35, Int.ofNat 46, Int.negSucc 27, Int.ofNat 12, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 366671506993, Int.negSucc 755970816895, Int.ofNat 812034810066, Int.negSucc 848618399757, Int.ofNat 772725099917, Int.negSucc 527474331303, Int.ofNat 174471466821, Int.ofNat 133252982083,
    Int.negSucc 275844741696, Int.ofNat 253905679041, Int.negSucc 156439094955, Int.ofNat 68761453898, Int.negSucc 21550306586, Int.ofNat 4697353106, Int.negSucc 672408998, Int.ofNat 37470836,
    Int.ofNat 651941, Int.ofNat 12614009, Int.negSucc 3304877, Int.ofNat 589257, Int.negSucc 1524637, Int.negSucc 1805761, Int.ofNat 5924120, Int.negSucc 466889,
    Int.negSucc 4387503, Int.negSucc 6945891, Int.ofNat 9906155, Int.ofNat 5398895, Int.negSucc 15184791, Int.ofNat 5053846, Int.ofNat 9831215, Int.negSucc 6795113,
    Int.negSucc 428441, Int.negSucc 1705620, Int.negSucc 4052989, Int.ofNat 9339285, Int.ofNat 3678037, Int.negSucc 10739493, Int.negSucc 2191725, Int.ofNat 8384351,
    Int.ofNat 1187788, Int.negSucc 5625483, Int.negSucc 472502, Int.ofNat 3533966, Int.negSucc 116963, Int.negSucc 1987652, Int.ofNat 441413, Int.ofNat 906511,
    Int.negSucc 460522, Int.negSucc 288851, Int.ofNat 307392, Int.ofNat 20673, Int.negSucc 138587, Int.ofNat 49481, Int.ofNat 32435, Int.negSucc 35631,
    Int.ofNat 7086, Int.ofNat 8701, Int.negSucc 7834, Int.ofNat 2285, Int.ofNat 842, Int.negSucc 1247, Int.ofNat 673, Int.negSucc 185,
    Int.negSucc 15, Int.ofNat 49, Int.negSucc 32, Int.ofNat 15, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 270520431713, Int.ofNat 536292771992, Int.negSucc 468472708038, Int.ofNat 248015823427, Int.ofNat 117942875255, Int.negSucc 484532301308, Int.ofNat 673983566920, Int.negSucc 620468438936,
    Int.ofNat 409538107076, Int.negSucc 187610171616, Int.ofNat 47878743101, Int.ofNat 4609015756, Int.negSucc 10510336174, Int.ofNat 5005311118, Int.negSucc 1380202989, Int.ofNat 250407527,
    Int.negSucc 16843162, Int.negSucc 5082743, Int.negSucc 5045546, Int.ofNat 2855695, Int.negSucc 1059648, Int.ofNat 5619156, Int.negSucc 5182067, Int.negSucc 4812314,
    Int.ofNat 4062835, Int.ofNat 3033792, Int.ofNat 1244657, Int.negSucc 6890681, Int.ofNat 1997238, Int.ofNat 8066858, Int.negSucc 6577987, Int.negSucc 3323313,
    Int.ofNat 3363830, Int.negSucc 1574944, Int.ofNat 3879609, Int.ofNat 2979633, Int.negSucc 8309333, Int.negSucc 2087511, Int.ofNat 8603841, Int.ofNat 755168,
    Int.negSucc 6792231, Int.ofNat 327056, Int.ofNat 4505242, Int.negSucc 961658, Int.negSucc 2445920, Int.ofNat 1075877, Int.ofNat 987922, Int.negSucc 815009,
    Int.negSucc 219261, Int.ofNat 446060, Int.negSucc 57056, Int.negSucc 165231, Int.ofNat 89693, Int.ofNat 25028, Int.negSucc 45983, Int.ofNat 14169,
    Int.ofNat 8385, Int.negSucc 9601, Int.ofNat 3206, Int.ofNat 818, Int.negSucc 1432, Int.ofNat 755, Int.negSucc 176, Int.negSucc 42,
    Int.ofNat 63, Int.negSucc 35, Int.ofNat 13, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc3_p5 : List (List Int) := [
  [
    Int.ofNat 104766834799, Int.negSucc 201286336128, Int.ofNat 137353696616, Int.ofNat 39538857318, Int.negSucc 300940677829, Int.ofNat 519897539952, Int.negSucc 573927807665, Int.ofNat 451137168072,
    Int.negSucc 248954292894, Int.ofNat 81115967130, Int.ofNat 2908864867, Int.negSucc 21318509491, Int.ofNat 13775034441, Int.negSucc 5131188695, Int.ofNat 1257471003, Int.negSucc 207848417,
    Int.ofNat 15133295, Int.ofNat 292941, Int.ofNat 4431231, Int.negSucc 2006880, Int.negSucc 216896, Int.negSucc 2997207, Int.ofNat 436592, Int.ofNat 5589527,
    Int.negSucc 3201379, Int.negSucc 1107296, Int.ofNat 1914776, Int.negSucc 788861, Int.ofNat 1767714, Int.negSucc 2597291, Int.negSucc 2404646, Int.ofNat 4193183,
    Int.negSucc 142114, Int.negSucc 867934, Int.ofNat 2357962, Int.negSucc 3941815, Int.negSucc 2424063, Int.ofNat 6699015, Int.ofNat 951305, Int.negSucc 6716196,
    Int.ofNat 740749, Int.ofNat 4943948, Int.negSucc 1708539, Int.negSucc 2678573, Int.ofNat 1737749, Int.ofNat 942848, Int.negSucc 1200371, Int.negSucc 70625,
    Int.ofNat 589800, Int.negSucc 176077, Int.negSucc 184128, Int.ofNat 145963, Int.ofNat 9789, Int.negSucc 60467, Int.ofNat 25806, Int.ofNat 7987,
    Int.negSucc 13157, Int.ofNat 5057, Int.ofNat 950, Int.negSucc 2047, Int.ofNat 1063, Int.negSucc 187, Int.negSucc 120, Int.ofNat 118,
    Int.negSucc 54, Int.ofNat 14, Int.negSucc 0, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 21209241075, Int.ofNat 37745679173, Int.negSucc 4873319394, Int.negSucc 81705868424, Int.ofNat 202677691670, Int.negSucc 292300920664, Int.ofNat 294474454105, Int.negSucc 213278861319,
    Int.ofNat 104287262984, Int.negSucc 23166412434, Int.negSucc 11744308111, Int.ofNat 15037288102, Int.negSucc 8219194820, Int.ofNat 2847526629, Int.negSucc 668013441, Int.ofNat 105911748,
    Int.negSucc 7954162, Int.negSucc 218983, Int.negSucc 1902759, Int.ofNat 129224, Int.ofNat 616742, Int.ofNat 1164812, Int.ofNat 534048, Int.negSucc 1873628,
    Int.ofNat 606501, Int.ofNat 1733461, Int.negSucc 2114500, Int.negSucc 464586, Int.ofNat 1212584, Int.negSucc 1325072, Int.ofNat 1307478, Int.ofNat 1204622,
    Int.negSucc 2026933, Int.ofNat 961556, Int.negSucc 407011, Int.negSucc 2494005, Int.ofNat 3894130, Int.ofNat 1720770, Int.negSucc 5676375, Int.ofNat 388436,
    Int.ofNat 4903954, Int.negSucc 1962976, Int.negSucc 2741439, Int.ofNat 2189029, Int.ofNat 822584, Int.negSucc 1507172, Int.ofNat 127149, Int.ofNat 692686,
    Int.negSucc 321252, Int.negSucc 175236, Int.ofNat 208710, Int.negSucc 21341, Int.negSucc 72074, Int.ofNat 43312, Int.ofNat 3696, Int.negSucc 17156,
    Int.ofNat 8644, Int.ofNat 249, Int.negSucc 2753, Int.ofNat 1697, Int.negSucc 383, Int.negSucc 164, Int.ofNat 199, Int.negSucc 99,
    Int.ofNat 26, Int.ofNat 0, Int.negSucc 5, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1574837646, Int.ofNat 4909245216, Int.negSucc 17195293802, Int.ofNat 48946953370, Int.negSucc 91541667437, Int.ofNat 119510600981, Int.negSucc 113102715276, Int.ofNat 76722890115,
    Int.negSucc 33324855373, Int.ofNat 3563749876, Int.ofNat 7505915169, Int.negSucc 6995799738, Int.ofNat 3511806033, Int.negSucc 1165233779, Int.ofNat 265633671, Int.negSucc 41324609,
    Int.ofNat 3245474, Int.negSucc 76436, Int.ofNat 885009, Int.ofNat 197328, Int.negSucc 35251, Int.negSucc 158165, Int.negSucc 327110, Int.ofNat 689898,
    Int.negSucc 591784, Int.negSucc 499951, Int.ofNat 19448, Int.ofNat 744517, Int.negSucc 110135, Int.negSucc 529831, Int.ofNat 1448435, Int.negSucc 1098234,
    Int.negSucc 809633, Int.ofNat 1449821, Int.negSucc 1530481, Int.ofNat 1058177, Int.ofNat 2208219, Int.negSucc 3957924, Int.negSucc 411473, Int.ofNat 4466436,
    Int.negSucc 1689442, Int.negSucc 2743533, Int.ofNat 2341483, Int.ofNat 743915, Int.negSucc 1697342, Int.ofNat 296322, Int.ofNat 752003, Int.negSucc 454532,
    Int.negSucc 145667, Int.ofNat 262577, Int.negSucc 61334, Int.negSucc 76068, Int.ofNat 61962, Int.negSucc 4607, Int.negSucc 19578, Int.ofNat 12975,
    Int.negSucc 1482, Int.negSucc 3091, Int.ofNat 2437, Int.negSucc 763, Int.negSucc 116, Int.ofNat 265, Int.negSucc 156, Int.ofNat 51,
    Int.negSucc 4, Int.negSucc 6, Int.ofNat 5, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3148937815, Int.negSucc 6791418746, Int.ofNat 10408508095, Int.negSucc 19744965977, Int.ofNat 31835928229, Int.negSucc 38730933544, Int.ofNat 34787475754, Int.negSucc 22139505224,
    Int.ofNat 8330480486, Int.ofNat 450948937, Int.negSucc 3196607002, Int.ofNat 2525194884, Int.negSucc 1194718489, Int.ofNat 383674975, Int.negSucc 85460932, Int.ofNat 13052341,
    Int.negSucc 613858, Int.negSucc 313504, Int.ofNat 454376, Int.negSucc 738697, Int.ofNat 642386, Int.negSucc 605484, Int.ofNat 286259, Int.negSucc 332107,
    Int.negSucc 190975, Int.ofNat 740322, Int.negSucc 616826, Int.ofNat 725791, Int.negSucc 532564, Int.ofNat 167597, Int.ofNat 406746, Int.negSucc 1501708,
    Int.ofNat 1426660, Int.negSucc 84527, Int.negSucc 983747, Int.ofNat 2016138, Int.negSucc 1899210, Int.negSucc 1239062, Int.ofNat 3607459, Int.negSucc 1007294,
    Int.negSucc 2658542, Int.ofNat 2180688, Int.ofNat 746524, Int.negSucc 1764404, Int.ofNat 392443, Int.ofNat 783512, Int.negSucc 555619, Int.negSucc 112113,
    Int.ofNat 304223, Int.negSucc 101221, Int.negSucc 74597, Int.ofNat 78872, Int.negSucc 14749, Int.negSucc 20326, Int.ofNat 17167, Int.negSucc 3791,
    Int.negSucc 3020, Int.ofNat 3113, Int.negSucc 1230, Int.ofNat 9, Int.ofNat 301, Int.negSucc 212, Int.ofNat 82, Int.negSucc 14,
    Int.negSucc 6, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1422394964, Int.ofNat 2950688167, Int.negSucc 3820417191, Int.ofNat 6096502420, Int.negSucc 8947160553, Int.ofNat 10299709485, Int.negSucc 8810708930, Int.ofNat 5222224906,
    Int.negSucc 1589853848, Int.negSucc 544260991, Int.ofNat 1063800508, Int.negSucc 750219140, Int.ofNat 337951939, Int.negSucc 104765085, Int.ofNat 22185843, Int.negSucc 2438389,
    Int.negSucc 759006, Int.ofNat 827258, Int.negSucc 682773, Int.ofNat 276081, Int.ofNat 1218, Int.negSucc 506160, Int.ofNat 787671, Int.negSucc 857863,
    Int.ofNat 945271, Int.negSucc 583241, Int.ofNat 134826, Int.ofNat 433441, Int.negSucc 1002448, Int.ofNat 1106472, Int.negSucc 922045, Int.ofNat 203211,
    Int.ofNat 1066791, Int.negSucc 1648421, Int.ofNat 1152133, Int.negSucc 75699, Int.negSucc 1697030, Int.ofNat 2438608, Int.negSucc 141010, Int.negSucc 2436860,
    Int.ofNat 1735106, Int.ofNat 823483, Int.negSucc 1697567, Int.ofNat 392342, Int.ofNat 793450, Int.negSucc 610983, Int.negSucc 85999, Int.ofNat 332921,
    Int.negSucc 135341, Int.negSucc 70376, Int.ofNat 93217, Int.negSucc 25212, Int.negSucc 19958, Int.ofNat 20997, Int.negSucc 6347, Int.negSucc 2675,
    Int.ofNat 3705, Int.negSucc 1732, Int.ofNat 184, Int.ofNat 314, Int.negSucc 265, Int.ofNat 116, Int.negSucc 26, Int.negSucc 4,
    Int.ofNat 8, Int.negSucc 5, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 417686289, Int.negSucc 852493721, Int.ofNat 1027418599, Int.negSucc 1498011247, Int.ofNat 2068319087, Int.negSucc 2277137463, Int.ofNat 1854023164, Int.negSucc 1003897388,
    Int.ofNat 201992397, Int.ofNat 227589552, Int.negSucc 292545892, Int.ofNat 188624078, Int.negSucc 81011142, Int.ofNat 24061680, Int.negSucc 4766161, Int.ofNat 437452,
    Int.negSucc 132132, Int.ofNat 361663, Int.negSucc 746256, Int.ofNat 935106, Int.negSucc 1012571, Int.ofNat 940985, Int.negSucc 570303, Int.ofNat 147042,
    Int.ofNat 410362, Int.negSucc 861614, Int.ofNat 1072191, Int.negSucc 1009019, Int.ofNat 531208, Int.ofNat 224277, Int.negSucc 921549, Int.ofNat 1351601,
    Int.negSucc 1113369, Int.ofNat 17736, Int.ofNat 1045332, Int.negSucc 1562891, Int.ofNat 1178056, Int.ofNat 611934, Int.negSucc 2039907, Int.ofNat 1108070,
    Int.ofNat 928506, Int.negSucc 1502131, Int.ofNat 294836, Int.ofNat 783914, Int.negSucc 611066, Int.negSucc 76043, Int.ofNat 347436, Int.negSucc 158507,
    Int.negSucc 65604, Int.ofNat 104146, Int.negSucc 34773, Int.negSucc 18869, Int.ofNat 24325, Int.negSucc 8953, Int.negSucc 2139, Int.ofNat 4217,
    Int.negSucc 2250, Int.ofNat 393, Int.ofNat 310, Int.negSucc 315, Int.ofNat 153, Int.negSucc 41, Int.negSucc 1, Int.ofNat 8,
    Int.negSucc 6, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 87960324, Int.ofNat 177988076, Int.negSucc 208180299, Int.ofNat 292731558, Int.negSucc 391833766, Int.ofNat 416849940, Int.negSucc 321036032, Int.ofNat 151444773,
    Int.negSucc 2305845, Int.negSucc 68433441, Int.ofNat 69143095, Int.negSucc 41671134, Int.ofNat 17584417, Int.negSucc 5723528, Int.ofNat 1830623, Int.negSucc 1093066,
    Int.ofNat 968423, Int.negSucc 904618, Int.ofNat 714992, Int.negSucc 372872, Int.negSucc 1399, Int.ofNat 465055, Int.negSucc 800952, Int.ofNat 1018832,
    Int.negSucc 966126, Int.ofNat 647512, Int.negSucc 113096, Int.negSucc 495930, Int.ofNat 979157, Int.negSucc 1132909, Int.ofNat 769128, Int.negSucc 82090,
    Int.negSucc 810226, Int.ofNat 1297995, Int.negSucc 938646, Int.ofNat 94272, Int.ofNat 1020585, Int.negSucc 1475226, Int.ofNat 446976, Int.ofNat 988498,
    Int.negSucc 1201523, Int.ofNat 127771, Int.ofNat 751775, Int.negSucc 555558, Int.negSucc 86015, Int.ofNat 347442, Int.negSucc 166710, Int.negSucc 62499,
    Int.ofNat 110926, Int.negSucc 42090, Int.negSucc 17514, Int.ofNat 26955, Int.negSucc 11372, Int.negSucc 1488, Int.ofNat 4632, Int.negSucc 2759,
    Int.ofNat 626, Int.ofNat 289, Int.negSucc 363, Int.ofNat 193, Int.negSucc 59, Int.ofNat 2, Int.ofNat 9, Int.negSucc 7,
    Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 11760438, Int.negSucc 23764027, Int.ofNat 28467476, Int.negSucc 42193080, Int.ofNat 57743013, Int.negSucc 60355066, Int.ofNat 42858922, Int.negSucc 14571761,
    Int.negSucc 8556893, Int.ofNat 17488252, Int.negSucc 15088461, Int.ofNat 8804624, Int.negSucc 4002710, Int.ofNat 1600171, Int.negSucc 702500, Int.ofNat 304457,
    Int.ofNat 20902, Int.negSucc 302005, Int.ofNat 619445, Int.negSucc 796423, Int.ofNat 919268, Int.negSucc 816643, Int.ofNat 582804, Int.negSucc 176260,
    Int.negSucc 295834, Int.ofNat 699531, Int.negSucc 951606, Int.ofNat 857625, Int.negSucc 515598, Int.negSucc 111475, Int.ofNat 689354, Int.negSucc 990522,
    Int.ofNat 870564, Int.negSucc 161891, Int.negSucc 583480, Int.ofNat 1012202, Int.negSucc 827246, Int.negSucc 101196, Int.ofNat 942408, Int.negSucc 836362,
    Int.negSucc 61299, Int.ofNat 689415, Int.negSucc 453573, Int.negSucc 112352, Int.ofNat 332973, Int.negSucc 158517, Int.negSucc 62498, Int.ofNat 113213,
    Int.negSucc 46051, Int.negSucc 16424, Int.ofNat 28752, Int.negSucc 13333, Int.negSucc 837, Int.ofNat 4940, Int.negSucc 3222, Int.ofNat 864,
    Int.ofNat 255, Int.negSucc 405, Int.ofNat 233, Int.negSucc 78, Int.ofNat 7, Int.ofNat 9, Int.negSucc 8, Int.ofNat 4,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc3_p6 : List (List Int) := [
  [
    Int.ofNat 73543, Int.negSucc 132422, Int.negSucc 686462, Int.ofNat 2819031, Int.negSucc 5299603, Int.ofNat 5764497, Int.negSucc 3409013, Int.negSucc 363897,
    Int.ofNat 3073342, Int.negSucc 3641914, Int.ofNat 2629042, Int.negSucc 1244080, Int.ofNat 253704, Int.ofNat 319453, Int.negSucc 558065, Int.ofNat 732634,
    Int.negSucc 744384, Int.ofNat 743859, Int.negSucc 574483, Int.ofNat 364828, Int.negSucc 46307, Int.negSucc 289763, Int.ofNat 570486, Int.negSucc 778909,
    Int.ofNat 748719, Int.negSucc 583066, Int.ofNat 172066, Int.ofNat 263375, Int.negSucc 648414, Int.ofNat 821069, Int.negSucc 608371, Int.ofNat 192318,
    Int.ofNat 406840, Int.negSucc 773028, Int.ofNat 684454, Int.negSucc 233169, Int.negSucc 433035, Int.ofNat 772700, Int.negSucc 462293, Int.negSucc 221091,
    Int.ofNat 591261, Int.negSucc 321916, Int.negSucc 145440, Int.ofNat 304160, Int.negSucc 135326, Int.negSucc 65607, Int.ofNat 110926, Int.negSucc 46051,
    Int.negSucc 16010, Int.ofNat 29659, Int.negSucc 14609, Int.negSucc 312, Int.ofNat 5144, Int.negSucc 3604, Int.ofNat 1085, Int.ofNat 212,
    Int.negSucc 440, Int.ofNat 271, Int.negSucc 98, Int.ofNat 13, Int.ofNat 9, Int.negSucc 9, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 303537, Int.ofNat 595158, Int.negSucc 418527, Int.ofNat 54743, Int.ofNat 401757, Int.negSucc 571884, Int.ofNat 424595, Int.negSucc 68393,
    Int.negSucc 82931, Int.ofNat 40184, Int.ofNat 226163, Int.negSucc 395729, Int.ofNat 532924, Int.negSucc 478563, Int.ofNat 411837, Int.negSucc 227575,
    Int.ofNat 48520, Int.ofNat 173378, Int.negSucc 386760, Int.ofNat 533921, Int.negSucc 648848, Int.ofNat 591147, Int.negSucc 484119, Int.ofNat 196477,
    Int.ofNat 94601, Int.negSucc 406002, Int.ofNat 609305, Int.negSucc 599318, Int.ofNat 439563, Int.negSucc 44833, Int.negSucc 316633, Int.ofNat 581240,
    Int.negSucc 577214, Int.ofNat 241686, Int.ofNat 178773, Int.negSucc 520410, Int.ofNat 513939, Int.negSucc 139159, Int.negSucc 312908, Int.ofNat 460317,
    Int.negSucc 182287, Int.negSucc 173063, Int.ofNat 261942, Int.negSucc 101063, Int.negSucc 70410, Int.ofNat 104153, Int.negSucc 42091, Int.negSucc 16424,
    Int.ofNat 29659, Int.negSucc 15051, Int.negSucc 20, Int.ofNat 5258, Int.negSucc 3875, Int.ofNat 1264, Int.ofNat 170, Int.negSucc 466,
    Int.ofNat 305, Int.negSucc 117, Int.ofNat 19, Int.ofNat 9, Int.negSucc 11, Int.ofNat 6, Int.negSucc 2, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 56939, Int.ofNat 157292, Int.negSucc 143246, Int.ofNat 232545, Int.negSucc 249163, Int.ofNat 304659, Int.negSucc 234049, Int.ofNat 204361,
    Int.negSucc 109276, Int.ofNat 85627, Int.negSucc 5679, Int.negSucc 52165, Int.ofNat 161099, Int.negSucc 268769, Int.ofNat 367653, Int.negSucc 467472,
    Int.ofNat 489011, Int.negSucc 513579, Int.ofNat 409002, Int.negSucc 312077, Int.ofNat 93596, Int.ofNat 95278, Int.negSucc 310435, Int.ofNat 455395,
    Int.negSucc 483478, Int.ofNat 426856, Int.negSucc 193407, Int.negSucc 44431, Int.ofNat 321891, Int.negSucc 456818, Int.ofNat 414592, Int.negSucc 219689,
    Int.negSucc 112855, Int.ofNat 349529, Int.negSucc 413780, Int.ofNat 236096, Int.ofNat 85909, Int.negSucc 322304, Int.ofNat 310720, Int.negSucc 56978,
    Int.negSucc 184631, Int.ofNat 208993, Int.negSucc 61440, Int.negSucc 74566, Int.ofNat 93209, Int.negSucc 34771, Int.negSucc 17514, Int.ofNat 28752,
    Int.negSucc 14609, Int.negSucc 20, Int.ofNat 5294, Int.negSucc 4016, Int.ofNat 1380, Int.ofNat 136, Int.negSucc 485, Int.ofNat 332,
    Int.negSucc 134, Int.ofNat 25, Int.ofNat 9, Int.negSucc 12, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 105551, Int.ofNat 223335, Int.negSucc 217911, Int.ofNat 232943, Int.negSucc 237077, Int.ofNat 260354, Int.negSucc 286824, Int.ofNat 316023,
    Int.negSucc 353492, Int.ofNat 366656, Int.negSucc 399955, Int.ofNat 382860, Int.negSucc 396699, Int.ofNat 331802, Int.negSucc 302322, Int.ofNat 180334,
    Int.negSucc 97237, Int.negSucc 58319, Int.ofNat 169934, Int.negSucc 292421, Int.ofNat 366249, Int.negSucc 368621, Int.ofNat 332169, Int.negSucc 179763,
    Int.ofNat 34757, Int.ofNat 172389, Int.negSucc 296210, Int.ofNat 353120, Int.negSucc 295988, Int.ofNat 114314, Int.ofNat 78888, Int.negSucc 269188,
    Int.ofNat 312195, Int.negSucc 213844, Int.ofNat 11979, Int.ofNat 193607, Int.negSucc 261590, Int.ofNat 164675, Int.ofNat 36212, Int.negSucc 174744,
    Int.ofNat 150177, Int.negSucc 22830, Int.negSucc 75629, Int.ofNat 78762, Int.negSucc 25188, Int.negSucc 18873, Int.ofNat 26956, Int.negSucc 13333,
    Int.negSucc 312, Int.ofNat 5258, Int.negSucc 4016, Int.ofNat 1421, Int.ofNat 117, Int.negSucc 496, Int.ofNat 352, Int.negSucc 147,
    Int.ofNat 31, Int.ofNat 8, Int.negSucc 12, Int.ofNat 8, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 143536, Int.negSucc 308553, Int.ofNat 281403, Int.negSucc 297782, Int.ofNat 262566, Int.negSucc 272999, Int.ofNat 226661, Int.negSucc 227173,
    Int.ofNat 164794, Int.negSucc 149113, Int.ofNat 69255, Int.negSucc 34189, Int.negSucc 56226, Int.ofNat 106637, Int.negSucc 188025, Int.ofNat 236710,
    Int.negSucc 276067, Int.ofNat 293545, Int.negSucc 257500, Int.ofNat 217645, Int.negSucc 101990, Int.ofNat 11941, Int.ofNat 127931, Int.negSucc 207058,
    Int.ofNat 266252, Int.negSucc 251703, Int.ofNat 162160, Int.negSucc 46030, Int.negSucc 112861, Int.ofNat 202194, Int.negSucc 237560, Int.ofNat 164778,
    Int.negSucc 24697, Int.negSucc 113856, Int.ofNat 197529, Int.negSucc 162270, Int.ofNat 45016, Int.ofNat 88244, Int.negSucc 144793, Int.ofNat 92059,
    Int.ofNat 9061, Int.negSucc 71887, Int.ofNat 61922, Int.negSucc 14741, Int.negSucc 19959, Int.ofNat 24326, Int.negSucc 11372, Int.negSucc 837,
    Int.ofNat 5144, Int.negSucc 3875, Int.ofNat 1380, Int.ofNat 117, Int.negSucc 499, Int.ofNat 362, Int.negSucc 156, Int.ofNat 35,
    Int.ofNat 7, Int.negSucc 13, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 15482, Int.negSucc 51484, Int.ofNat 39606, Int.negSucc 67491, Int.ofNat 64865, Int.negSucc 97785, Int.ofNat 104201, Int.negSucc 137976,
    Int.ofNat 151515, Int.negSucc 178814, Int.ofNat 194320, Int.negSucc 204188, Int.ofNat 212734, Int.negSucc 192728, Int.ofNat 183525, Int.negSucc 126025,
    Int.ofNat 92819, Int.negSucc 5692, Int.negSucc 43248, Int.ofNat 127827, Int.negSucc 164143, Int.ofNat 196407, Int.negSucc 184343, Int.ofNat 131125,
    Int.negSucc 63905, Int.negSucc 43806, Int.ofNat 112215, Int.negSucc 175569, Int.ofNat 163223, Int.negSucc 108729, Int.ofNat 13877, Int.ofNat 88056,
    Int.negSucc 140030, Int.ofNat 136524, Int.negSucc 61602, Int.negSucc 32808, Int.ofNat 100475, Int.negSucc 102022, Int.ofNat 41483, Int.ofNat 30403,
    Int.negSucc 62949, Int.ofNat 44213, Int.negSucc 4877, Int.negSucc 20257, Int.ofNat 20982, Int.negSucc 8950, Int.negSucc 1489, Int.ofNat 4940,
    Int.negSucc 3604, Int.ofNat 1264, Int.ofNat 136, Int.negSucc 496, Int.ofNat 362, Int.negSucc 159, Int.ofNat 37, Int.ofNat 7,
    Int.negSucc 13, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 74780, Int.ofNat 154690, Int.negSucc 148038, Int.ofNat 152566, Int.negSucc 142126, Int.ofNat 145576, Int.negSucc 128064, Int.ofNat 128695,
    Int.negSucc 100523, Int.ofNat 95817, Int.negSucc 54715, Int.ofNat 42787, Int.ofNat 9432, Int.negSucc 27451, Int.ofNat 81765, Int.negSucc 99192,
    Int.ofNat 138204, Int.negSucc 142640, Int.ofNat 145553, Int.negSucc 124902, Int.ofNat 81519, Int.negSucc 37067, Int.negSucc 34485, Int.ofNat 76874,
    Int.negSucc 127578, Int.ofNat 127766, Int.negSucc 111518, Int.ofNat 56725, Int.ofNat 12572, Int.negSucc 71145, Int.ofNat 111098, Int.negSucc 99444,
    Int.ofNat 56466, Int.ofNat 11576, Int.negSucc 66079, Int.ofNat 83028, Int.negSucc 56747, Int.ofNat 3724, Int.ofNat 39942, Int.negSucc 49860,
    Int.ofNat 27363, Int.ofNat 3181, Int.negSucc 19433, Int.ofNat 17132, Int.negSucc 6339, Int.negSucc 2140, Int.ofNat 4632, Int.negSucc 3222,
    Int.ofNat 1085, Int.ofNat 170, Int.negSucc 485, Int.ofNat 352, Int.negSucc 156, Int.ofNat 37, Int.ofNat 7, Int.negSucc 14,
    Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3562, Int.ofNat 3537, Int.ofNat 3361, Int.ofNat 10853, Int.negSucc 7911, Int.ofNat 25226, Int.negSucc 26282, Int.ofNat 45468,
    Int.negSucc 49957, Int.ofNat 68292, Int.negSucc 74356, Int.ofNat 87076, Int.negSucc 91051, Int.ofNat 91743, Int.negSucc 88672, Int.ofNat 71682,
    Int.negSucc 57825, Int.ofNat 23111, Int.negSucc 443, Int.negSucc 41046, Int.ofNat 61192, Int.negSucc 87412, Int.ofNat 87769, Int.negSucc 77756,
    Int.ofNat 50026, Int.negSucc 6464, Int.negSucc 31119, Int.ofNat 70770, Int.negSucc 79252, Int.ofNat 72351, Int.negSucc 35844, Int.negSucc 8421,
    Int.ofNat 46534, Int.negSucc 64743, Int.ofNat 51013, Int.negSucc 18878, Int.negSucc 18839, Int.ofNat 38938, Int.negSucc 34738, Int.ofNat 12966,
    Int.ofNat 8651, Int.negSucc 17422, Int.ofNat 13059, Int.negSucc 3814, Int.negSucc 2670, Int.ofNat 4216, Int.negSucc 2758, Int.ofNat 864,
    Int.ofNat 212, Int.negSucc 466, Int.ofNat 332, Int.negSucc 147, Int.ofNat 35, Int.ofNat 7, Int.negSucc 14, Int.ofNat 9,
    Int.negSucc 4, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc3_p7 : List (List Int) := [
  [
    Int.ofNat 35916, Int.negSucc 73191, Int.ofNat 71397, Int.negSucc 72820, Int.ofNat 69483, Int.negSucc 70832, Int.ofNat 64317, Int.negSucc 64839,
    Int.ofNat 53253, Int.negSucc 51755, Int.ofNat 33612, Int.negSucc 29001, Int.ofNat 4431, Int.ofNat 3254, Int.negSucc 30920, Int.ofNat 39235,
    Int.negSucc 62469, Int.ofNat 66067, Int.negSucc 74580, Int.ofNat 67246, Int.negSucc 53591, Int.ofNat 33763, Int.negSucc 1860, Int.negSucc 21245,
    Int.ofNat 51894, Int.negSucc 59763, Int.ofNat 64653, Int.negSucc 45372, Int.ofNat 19962, Int.ofNat 11788, Int.negSucc 38475, Int.ofNat 48013,
    Int.negSucc 42749, Int.ofNat 19178, Int.ofNat 6620, Int.negSucc 27010, Int.ofNat 30914, Int.negSucc 20033, Int.ofNat 2184, Int.ofNat 11307,
    Int.negSucc 14437, Int.ofNat 9093, Int.negSucc 1613, Int.negSucc 2987, Int.ofNat 3698, Int.negSucc 2248, Int.ofNat 625, Int.ofNat 255,
    Int.negSucc 440, Int.ofNat 305, Int.negSucc 134, Int.ofNat 31, Int.ofNat 7, Int.negSucc 13, Int.ofNat 9, Int.negSucc 4,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5977, Int.ofNat 9693, Int.negSucc 10358, Int.ofNat 6614, Int.negSucc 5484, Int.ofNat 344, Int.ofNat 2777, Int.negSucc 9054,
    Int.ofNat 14118, Int.negSucc 20785, Int.ofNat 27107, Int.negSucc 32588, Int.ofNat 38470, Int.negSucc 40265, Int.ofNat 42989, Int.negSucc 38303,
    Int.ofNat 35052, Int.negSucc 22566, Int.ofNat 12573, Int.ofNat 4979, Int.negSucc 17930, Int.ofNat 32406, Int.negSucc 39863, Int.ofNat 40935,
    Int.negSucc 35153, Int.ofNat 19336, Int.negSucc 2657, Int.negSucc 18524, Int.ofNat 30575, Int.negSucc 36755, Int.ofNat 29711, Int.negSucc 14655,
    Int.negSucc 3653, Int.ofNat 19376, Int.negSucc 24498, Int.ofNat 20225, Int.negSucc 7809, Int.negSucc 4449, Int.ofNat 11472, Int.negSucc 10890,
    Int.ofNat 5551, Int.ofNat 93, Int.negSucc 3048, Int.ofNat 3103, Int.negSucc 1730, Int.ofNat 392, Int.ofNat 289, Int.negSucc 405,
    Int.ofNat 271, Int.negSucc 117, Int.ofNat 25, Int.ofNat 8, Int.negSucc 13, Int.ofNat 9, Int.negSucc 4, Int.ofNat 2,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 14475, Int.ofNat 29801, Int.negSucc 29018, Int.ofNat 29988, Int.negSucc 28986, Int.ofNat 29877, Int.negSucc 28145, Int.ofNat 28497,
    Int.negSucc 25351, Int.ofNat 24482, Int.negSucc 19236, Int.ofNat 16442, Int.negSucc 8779, Int.ofNat 3774, Int.ofNat 5647, Int.negSucc 12080,
    Int.ofNat 21046, Int.negSucc 26555, Int.ofNat 31346, Int.negSucc 32429, Int.ofNat 29369, Int.negSucc 23474, Int.ofNat 12131, Int.negSucc 925,
    Int.negSucc 13023, Int.ofNat 22230, Int.negSucc 28687, Int.ofNat 27467, Int.negSucc 20466, Int.ofNat 8804, Int.ofNat 4709, Int.negSucc 14801,
    Int.ofNat 19784, Int.negSucc 17060, Int.ofNat 9327, Int.ofNat 356, Int.negSucc 7528, Int.ofNat 9769, Int.negSucc 7317, Int.ofNat 2674,
    Int.ofNat 1230, Int.negSucc 2862, Int.ofNat 2472, Int.negSucc 1239, Int.ofNat 186, Int.ofNat 309, Int.negSucc 363, Int.ofNat 233,
    Int.negSucc 98, Int.ofNat 19, Int.ofNat 9, Int.negSucc 12, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 3680, Int.negSucc 7578, Int.ofNat 6620, Int.negSucc 6168, Int.ofNat 4337, Int.negSucc 3234, Int.ofNat 392, Int.ofNat 1328,
    Int.negSucc 5203, Int.ofNat 7372, Int.negSucc 11991, Int.ofNat 14125, Int.negSucc 18677, Int.ofNat 19860, Int.negSucc 22929, Int.ofNat 21914,
    Int.negSucc 21805, Int.ofNat 17576, Int.negSucc 13249, Int.ofNat 6088, Int.ofNat 1478, Int.negSucc 8998, Int.ofNat 16100, Int.negSucc 19541,
    Int.ofNat 21295, Int.negSucc 17356, Int.ofNat 11875, Int.negSucc 2588, Int.negSucc 5559, Int.ofNat 12437, Int.negSucc 15154, Int.ofNat 13279,
    Int.negSucc 8169, Int.ofNat 943, Int.ofNat 4693, Int.negSucc 7830, Int.ofNat 7129, Int.negSucc 4177, Int.ofNat 592, Int.ofNat 1812,
    Int.negSucc 2480, Int.ofNat 1849, Int.negSucc 807, Int.ofNat 20, Int.ofNat 312, Int.negSucc 315, Int.ofNat 193, Int.negSucc 78,
    Int.ofNat 13, Int.ofNat 9, Int.negSucc 12, Int.ofNat 8, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 6377, Int.negSucc 12603, Int.ofNat 13060, Int.negSucc 13128, Int.ofNat 13883, Int.negSucc 13988, Int.ofNat 14915, Int.negSucc 14765,
    Int.ofNat 15593, Int.negSucc 14787, Int.ofNat 15087, Int.negSucc 13176, Int.ofNat 12445, Int.negSucc 9111, Int.ofNat 6991, Int.negSucc 2369,
    Int.negSucc 965, Int.ofNat 5930, Int.negSucc 9419, Int.ofNat 12893, Int.negSucc 14688, Int.ofNat 14623, Int.negSucc 13076, Int.ofNat 8771,
    Int.negSucc 4139, Int.negSucc 2232, Int.ofNat 6878, Int.negSucc 10814, Int.ofNat 11485, Int.negSucc 9869, Int.ofNat 5906, Int.negSucc 888,
    Int.negSucc 3345, Int.ofNat 6086, Int.negSucc 6136, Int.ofNat 4466, Int.negSucc 1683, Int.negSucc 661, Int.ofNat 1942, Int.negSucc 1978,
    Int.ofNat 1280, Int.negSucc 455, Int.negSucc 97, Int.ofNat 296, Int.negSucc 264, Int.ofNat 153, Int.negSucc 59, Int.ofNat 7,
    Int.ofNat 9, Int.negSucc 11, Int.ofNat 7, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 3349, Int.ofNat 6728, Int.negSucc 6502, Int.ofNat 6293, Int.negSucc 5863, Int.ofNat 5327, Int.negSucc 4648, Int.ofNat 3673,
    Int.negSucc 2693, Int.ofNat 1198, Int.ofNat 83, Int.negSucc 2055, Int.ofNat 3500, Int.negSucc 5666, Int.ofNat 6912, Int.negSucc 8678,
    Int.ofNat 9140, Int.negSucc 9690, Int.ofNat 8757, Int.negSucc 7441, Int.ofNat 4945, Int.negSucc 1908, Int.negSucc 1347, Int.ofNat 4708,
    Int.negSucc 6937, Int.ofNat 8461, Int.negSucc 7970, Int.ofNat 6423, Int.negSucc 3397, Int.ofNat 125, Int.ofNat 2836, Int.negSucc 4711,
    Int.ofNat 4972, Int.negSucc 3970, Int.ofNat 2007, Int.negSucc 93, Int.negSucc 1286, Int.ofNat 1733, Int.negSucc 1449, Int.ofNat 799,
    Int.negSucc 191, Int.negSucc 166, Int.ofNat 266, Int.negSucc 212, Int.ofNat 117, Int.negSucc 41, Int.ofNat 2, Int.ofNat 9,
    Int.negSucc 9, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2158, Int.ofNat 4194, Int.negSucc 4553, Int.ofNat 4651, Int.negSucc 5234, Int.ofNat 5502, Int.negSucc 6248, Int.ofNat 6589,
    Int.negSucc 7369, Int.ofNat 7620, Int.negSucc 8213, Int.ofNat 8143, Int.negSucc 8245, Int.ofNat 7592, Int.negSucc 6901, Int.ofNat 5492,
    Int.negSucc 3879, Int.ofNat 1813, Int.ofNat 449, Int.negSucc 2632, Int.ofNat 4754, Int.negSucc 6129, Int.ofNat 7041, Int.negSucc 6760,
    Int.ofNat 5803, Int.negSucc 3853, Int.ofNat 1550, Int.ofNat 840, Int.negSucc 2820, Int.ofNat 3913, Int.negSucc 4093, Int.ofNat 3265,
    Int.negSucc 1913, Int.ofNat 396, Int.ofNat 778, Int.negSucc 1370, Int.ofNat 1364, Int.negSucc 953, Int.ofNat 428, Int.negSucc 13,
    Int.negSucc 194, Int.ofNat 226, Int.negSucc 164, Int.ofNat 84, Int.negSucc 27, Int.negSucc 1, Int.ofNat 9, Int.negSucc 8,
    Int.ofNat 5, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2986, Int.negSucc 5915, Int.ofNat 6034, Int.negSucc 6006, Int.ofNat 6175, Int.negSucc 6102, Int.ofNat 6265, Int.negSucc 6034,
    Int.ofNat 6085, Int.negSucc 5556, Int.ofNat 5359, Int.negSucc 4407, Int.ofNat 3835, Int.negSucc 2428, Int.ofNat 1452, Int.ofNat 250,
    Int.negSucc 1458, Int.ofNat 3032, Int.negSucc 4055, Int.ofNat 4888, Int.negSucc 5186, Int.ofNat 4786, Int.negSucc 4050, Int.ofNat 2493,
    Int.negSucc 1039, Int.negSucc 804, Int.ofNat 2032, Int.negSucc 2958, Int.ofNat 3080, Int.negSucc 2583, Int.ofNat 1681, Int.negSucc 520,
    Int.negSucc 381, Int.ofNat 1007, Int.negSucc 1127, Int.ofNat 933, Int.negSucc 543, Int.ofNat 167, Int.ofNat 88, Int.negSucc 191,
    Int.ofNat 181, Int.negSucc 120, Int.ofNat 57, Int.negSucc 15, Int.negSucc 3, Int.ofNat 8, Int.negSucc 7, Int.ofNat 4,
    Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LL_bxc3_p8 : List (List Int) := [
  [
    Int.negSucc 995, Int.ofNat 2010, Int.negSucc 1939, Int.ofNat 1892, Int.negSucc 1768, Int.ofNat 1631, Int.negSucc 1440, Int.ofNat 1181,
    Int.negSucc 911, Int.ofNat 506, Int.negSucc 158, Int.negSucc 381, Int.ofNat 772, Int.negSucc 1373, Int.ofNat 1713, Int.negSucc 2219,
    Int.ofNat 2360, Int.negSucc 2558, Int.ofNat 2353, Int.negSucc 2074, Int.ofNat 1487, Int.negSucc 762, Int.negSucc 14, Int.ofNat 855,
    Int.negSucc 1414, Int.ofNat 1864, Int.negSucc 1836, Int.ofNat 1605, Int.negSucc 1028, Int.ofNat 376, Int.ofNat 237, Int.negSucc 691,
    Int.ofNat 843, Int.negSucc 785, Int.ofNat 528, Int.negSucc 245, Int.ofNat 1, Int.ofNat 131, Int.negSucc 167, Int.ofNat 136,
    Int.negSucc 83, Int.ofNat 36, Int.negSucc 7, Int.negSucc 5, Int.ofNat 7, Int.negSucc 6, Int.ofNat 3, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 509, Int.ofNat 984, Int.negSucc 1079, Int.ofNat 1099, Int.negSucc 1253, Int.ofNat 1314, Int.negSucc 1513, Int.ofNat 1592,
    Int.negSucc 1804, Int.ofNat 1861, Int.negSucc 2034, Int.ofNat 2013, Int.negSucc 2074, Int.ofNat 1916, Int.negSucc 1789, Int.ofNat 1456,
    Int.negSucc 1107, Int.ofNat 624, Int.negSucc 109, Int.negSucc 403, Int.ofNat 912, Int.negSucc 1252, Int.ofNat 1522, Int.negSucc 1511,
    Int.ofNat 1389, Int.negSucc 1023, Int.ofNat 595, Int.negSucc 112, Int.negSucc 307, Int.ofNat 580, Int.negSucc 706, Int.ofNat 640,
    Int.negSucc 480, Int.ofNat 255, Int.negSucc 58, Int.negSucc 77, Int.ofNat 135, Int.negSucc 132, Int.ofNat 96, Int.negSucc 53,
    Int.ofNat 20, Int.negSucc 1, Int.negSucc 5, Int.ofNat 6, Int.negSucc 5, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 735, Int.negSucc 1453, Int.ofNat 1499, Int.negSucc 1500, Int.ofNat 1572, Int.negSucc 1572, Int.ofNat 1657, Int.negSucc 1626,
    Int.ofNat 1697, Int.negSucc 1596, Int.ofNat 1613, Int.negSucc 1405, Int.ofNat 1326, Int.negSucc 992, Int.ofNat 791, Int.negSucc 357,
    Int.ofNat 58, Int.ofNat 381, Int.negSucc 691, Int.ofNat 988, Int.negSucc 1173, Int.ofNat 1189, Int.negSucc 1141, Int.ofNat 856,
    Int.negSucc 598, Int.ofNat 178, Int.ofNat 115, Int.negSucc 403, Int.ofNat 527, Int.negSucc 531, Int.ofNat 445, Int.negSucc 267,
    Int.ofNat 118, Int.ofNat 24, Int.negSucc 89, Int.ofNat 113, Int.negSucc 94, Int.ofNat 63, Int.negSucc 31, Int.ofNat 9,
    Int.ofNat 1, Int.negSucc 5, Int.ofNat 5, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 380, Int.ofNat 758, Int.negSucc 762, Int.ofNat 758, Int.negSucc 765, Int.ofNat 749, Int.negSucc 753, Int.ofNat 709,
    Int.negSucc 699, Int.ofNat 612, Int.negSucc 575, Int.ofNat 433, Int.negSucc 361, Int.ofNat 167, Int.negSucc 62, Int.negSucc 153,
    Int.ofNat 265, Int.negSucc 445, Int.ofNat 520, Int.negSucc 591, Int.ofNat 580, Int.negSucc 499, Int.ofNat 393, Int.negSucc 196,
    Int.ofNat 49, Int.ofNat 148, Int.negSucc 238, Int.ofNat 313, Int.negSucc 290, Int.ofNat 224, Int.negSucc 133, Int.ofNat 28,
    Int.ofNat 33, Int.negSucc 77, Int.ofNat 75, Int.negSucc 62, Int.ofNat 36, Int.negSucc 16, Int.ofNat 2, Int.ofNat 3,
    Int.negSucc 5, Int.ofNat 4, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 62, Int.negSucc 128, Int.ofNat 118, Int.negSucc 115, Int.ofNat 100, Int.negSucc 88, Int.ofNat 66, Int.negSucc 44,
    Int.ofNat 16, Int.ofNat 16, Int.negSucc 48, Int.ofNat 89, Int.negSucc 120, Int.ofNat 163, Int.negSucc 183, Int.ofNat 214,
    Int.negSucc 211, Int.ofNat 215, Int.negSucc 183, Int.ofNat 150, Int.negSucc 91, Int.ofNat 30, Int.ofNat 32, Int.negSucc 94,
    Int.ofNat 129, Int.negSucc 155, Int.ofNat 142, Int.negSucc 119, Int.ofNat 71, Int.negSucc 25, Int.negSucc 16, Int.ofNat 45,
    Int.negSucc 52, Int.ofNat 49, Int.negSucc 34, Int.ofNat 19, Int.negSucc 6, Int.negSucc 0, Int.ofNat 4, Int.negSucc 4,
    Int.ofNat 3, Int.negSucc 2, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 62, Int.negSucc 121, Int.ofNat 130, Int.negSucc 132, Int.ofNat 147, Int.negSucc 151, Int.ofNat 171, Int.negSucc 175,
    Int.ofNat 196, Int.negSucc 196, Int.ofNat 212, Int.negSucc 203, Int.ofNat 208, Int.negSucc 184, Int.ofNat 171, Int.negSucc 131,
    Int.ofNat 97, Int.negSucc 46, Int.negSucc 0, Int.ofNat 47, Int.negSucc 91, Int.ofNat 118, Int.negSucc 139, Int.ofNat 131,
    Int.negSucc 120, Int.ofNat 84, Int.negSucc 50, Int.ofNat 11, Int.ofNat 19, Int.negSucc 38, Int.ofNat 47, Int.negSucc 41,
    Int.ofNat 33, Int.negSucc 19, Int.ofNat 9, Int.negSucc 1, Int.negSucc 2, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 68, Int.ofNat 136, Int.negSucc 141, Int.ofNat 141, Int.negSucc 150, Int.ofNat 151, Int.negSucc 162, Int.ofNat 160,
    Int.negSucc 170, Int.ofNat 162, Int.negSucc 168, Int.ofNat 149, Int.negSucc 146, Int.ofNat 114, Int.negSucc 99, Int.ofNat 56,
    Int.negSucc 30, Int.negSucc 14, Int.ofNat 44, Int.negSucc 77, Int.ofNat 99, Int.negSucc 105, Int.ofNat 108, Int.negSucc 86,
    Int.ofNat 68, Int.negSucc 32, Int.ofNat 8, Int.ofNat 18, Int.negSucc 31, Int.ofNat 36, Int.negSucc 33, Int.ofNat 23,
    Int.negSucc 14, Int.ofNat 4, Int.negSucc 0, Int.negSucc 2, Int.ofNat 2, Int.negSucc 2, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 41, Int.negSucc 83, Int.ofNat 85, Int.negSucc 85, Int.ofNat 89, Int.negSucc 89, Int.ofNat 93, Int.negSucc 91,
    Int.ofNat 95, Int.negSucc 89, Int.ofNat 90, Int.negSucc 77, Int.ofNat 74, Int.negSucc 54, Int.ofNat 44, Int.negSucc 19,
    Int.ofNat 4, Int.ofNat 19, Int.negSucc 34, Int.ofNat 50, Int.negSucc 59, Int.ofNat 59, Int.negSucc 57, Int.ofNat 42,
    Int.negSucc 30, Int.ofNat 9, Int.ofNat 2, Int.negSucc 16, Int.ofNat 20, Int.negSucc 20, Int.ofNat 17, Int.negSucc 9,
    Int.ofNat 5, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LL_bxc3_p9 : List (List Int) := [
  [
    Int.negSucc 19, Int.ofNat 38, Int.negSucc 39, Int.ofNat 39, Int.negSucc 40, Int.ofNat 40, Int.negSucc 42, Int.ofNat 40,
    Int.negSucc 42, Int.ofNat 38, Int.negSucc 39, Int.ofNat 32, Int.negSucc 30, Int.ofNat 21, Int.negSucc 16, Int.ofNat 5,
    Int.ofNat 0, Int.negSucc 11, Int.ofNat 17, Int.negSucc 24, Int.ofNat 27, Int.negSucc 26, Int.ofNat 24, Int.negSucc 16,
    Int.ofNat 11, Int.negSucc 1, Int.negSucc 2, Int.ofNat 8, Int.negSucc 9, Int.ofNat 8, Int.negSucc 6, Int.ofNat 3,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 7, Int.negSucc 14, Int.ofNat 15, Int.negSucc 15, Int.ofNat 15, Int.negSucc 15, Int.ofNat 15, Int.negSucc 15,
    Int.ofNat 15, Int.negSucc 14, Int.ofNat 14, Int.negSucc 11, Int.ofNat 10, Int.negSucc 7, Int.ofNat 5, Int.negSucc 1,
    Int.negSucc 1, Int.ofNat 5, Int.negSucc 7, Int.ofNat 9, Int.negSucc 10, Int.ofNat 9, Int.negSucc 8, Int.ofNat 5,
    Int.negSucc 3, Int.ofNat 0, Int.ofNat 1, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2, Int.ofNat 4, Int.negSucc 4, Int.ofNat 4, Int.negSucc 5, Int.ofNat 5, Int.negSucc 5, Int.ofNat 4,
    Int.negSucc 5, Int.ofNat 4, Int.negSucc 4, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 2, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LL_bxc3_M : List (List Int) := st_LL_bxc3_p0 ++ st_LL_bxc3_p1 ++ st_LL_bxc3_p2 ++ st_LL_bxc3_p3 ++ st_LL_bxc3_p4 ++ st_LL_bxc3_p5 ++ st_LL_bxc3_p6 ++ st_LL_bxc3_p7 ++ st_LL_bxc3_p8 ++ st_LL_bxc3_p9
def st_LL_bxc3 : List (List Int) × Nat := (st_LL_bxc3_M, 376692136945)
private def bx_LL_3_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 27016070193328995015, Int.negSucc 56549198767199644375, Int.ofNat 57771841880202149020, Int.negSucc 46687917171742430522, Int.ofNat 21780225530241135838, Int.ofNat 5471965918123603010, Int.negSucc 21164238288881305849, Int.ofNat 20973369615716063865,
    Int.negSucc 11469664452921623234, Int.ofNat 2059122866417466967, Int.ofNat 2472811167164448731, Int.negSucc 2809475479401801311, Int.ofNat 1610767123335008154, Int.negSucc 609392653789989598, Int.ofNat 159441608822700345, Int.negSucc 29045934349465640,
    Int.ofNat 3290250094930040, Int.ofNat 159764629260818, Int.negSucc 89983721029380, Int.negSucc 15239151835153, Int.negSucc 89464598314449, Int.negSucc 22865305420388, Int.ofNat 222451840919333, Int.negSucc 107623276872441,
    Int.negSucc 174573052799900, Int.ofNat 162099173169259, Int.ofNat 79931302705331, Int.negSucc 129000291226294, Int.negSucc 23967177562754, Int.ofNat 75446559246053, Int.ofNat 5466338068457, Int.negSucc 36008841356368,
    Int.negSucc 2460871129318, Int.ofNat 14210542795208, Int.ofNat 2287516252665, Int.negSucc 4227981984129, Int.negSucc 1643742496023, Int.ofNat 512223089344, Int.ofNat 764041623896, Int.ofNat 440004037446,
    Int.negSucc 150656000535, Int.negSucc 454062393831, Int.negSucc 113612301154, Int.ofNat 284539725346, Int.ofNat 165901193025, Int.negSucc 152594968273, Int.negSucc 140789102338, Int.ofNat 85885761709,
    Int.ofNat 99871561757, Int.negSucc 58339841897, Int.negSucc 64308803285, Int.ofNat 48018382682, Int.ofNat 35732164976, Int.negSucc 42436993501, Int.negSucc 7234626513, Int.ofNat 25946829886,
    Int.negSucc 12311894340, Int.negSucc 1221680384, Int.ofNat 10664427365, Int.negSucc 7221577737, Int.negSucc 575599543, Int.ofNat 779088522, Int.negSucc 1808530916, Int.ofNat 1000662234,
    Int.ofNat 16023788, Int.ofNat 212414084, Int.ofNat 176299701, Int.ofNat 29198889, Int.ofNat 44839176, Int.ofNat 4370451, Int.ofNat 5688096, Int.ofNat 592304,
    Int.ofNat 444303, Int.ofNat 53633, Int.ofNat 22729, Int.ofNat 2704, Int.ofNat 721, Int.ofNat 6, Int.ofNat 6, Int.negSucc 11
],
  [
    Int.negSucc 56549198767199644375, Int.ofNat 116040507906231271379, Int.negSucc 113789463878102261597, Int.ofNat 87682188925210764203, Int.negSucc 37050882157151792348, Int.negSucc 15351873638882015372, Int.ofNat 43727429102993289887, Int.negSucc 41305393092837450693,
    Int.ofNat 21762553568572250289, Int.negSucc 3331643804710710364, Int.negSucc 5199562209377490558, Int.ofNat 5584034257575860238, Int.negSucc 3130250986067694598, Int.ofNat 1162320864210946690, Int.negSucc 297688953906149864, Int.ofNat 52707361528957140,
    Int.negSucc 5622189798025168, Int.negSucc 427029673757433, Int.ofNat 175834011717704, Int.ofNat 30789919054914, Int.ofNat 178331807086097, Int.ofNat 53373430274534, Int.negSucc 447152347210519, Int.ofNat 206527056566701,
    Int.ofNat 355121294839842, Int.negSucc 319481377394167, Int.negSucc 165104524354184, Int.ofNat 256185153022548, Int.ofNat 51416869923411, Int.negSucc 150070130467543, Int.negSucc 13158624234468, Int.ofNat 71699313882329,
    Int.ofNat 5978502762951, Int.negSucc 28591647917559, Int.negSucc 4698876030845, Int.ofNat 8889525249162, Int.ofNat 3023481451152, Int.negSucc 1432085695582, Int.negSucc 1275290438172, Int.negSucc 625050085207,
    Int.ofNat 161174602042, Int.ofNat 781446477237, Int.ofNat 292675284699, Int.negSucc 505681302905, Int.negSucc 364569295052, Int.ofNat 263247476176, Int.ofNat 298787572575, Int.negSucc 136829014882,
    Int.negSucc 205799219649, Int.ofNat 87142286887, Int.ofNat 124915876332, Int.negSucc 74030070590, Int.negSucc 59786354474, Int.ofNat 73789636212, Int.negSucc 773436327, Int.negSucc 54039158725,
    Int.ofNat 34756237227, Int.ofNat 12821081194, Int.negSucc 19152270565, Int.ofNat 10108173677, Int.negSucc 4303572849, Int.negSucc 4956372956, Int.ofNat 2807920442, Int.negSucc 1307526932,
    Int.ofNat 1012486626, Int.ofNat 419805711, Int.ofNat 157678562, Int.ofNat 198174661, Int.ofNat 22092688, Int.ofNat 33912654, Int.ofNat 3314132, Int.ofNat 3321071,
    Int.ofNat 374867, Int.ofNat 208919, Int.ofNat 26069, Int.ofNat 8551, Int.ofNat 775, Int.ofNat 186, Int.negSucc 46, Int.negSucc 2
],
  [
    Int.ofNat 57771841880202149020, Int.negSucc 113789463878102261597, Int.ofNat 101364524269894044453, Int.negSucc 67796307103168037961, Int.ofNat 17801935419459076782, Int.ofNat 27099594088276222468, Int.negSucc 46654063153421850919, Int.ofNat 38808899869371979216,
    Int.negSucc 18192610244827403927, Int.ofNat 1122455090840518285, Int.ofNat 5837190140557554522, Int.negSucc 5430831756684530262, Int.ofNat 2853058130556273513, Int.negSucc 1000895920490629602, Int.ofNat 239625110310972865, Int.negSucc 38620751091722967,
    Int.ofNat 3259600739690420, Int.ofNat 660589482624158, Int.negSucc 154533020235852, Int.negSucc 30346840756181, Int.negSucc 177800021067917, Int.negSucc 75515570569186, Int.ofNat 451865210306493, Int.negSucc 180365091047041,
    Int.negSucc 371063123681503, Int.ofNat 303389313570757, Int.ofNat 182003625811306, Int.negSucc 249981271553419, Int.negSucc 62443472393011, Int.ofNat 148666377314249, Int.ofNat 18324990948576, Int.negSucc 71400356035400,
    Int.negSucc 8055834814883, Int.ofNat 28097528657271, Int.ofNat 5677419951411, Int.negSucc 8235325183058, Int.negSucc 3574196407179, Int.ofNat 908263154652, Int.ofNat 1549321027013, Int.ofNat 916840511820,
    Int.negSucc 266149587009, Int.negSucc 904917453940, Int.negSucc 257870501835, Int.ofNat 553794693025, Int.ofNat 349278040120, Int.negSucc 290448672822, Int.negSucc 290275519699, Int.ofNat 161035634222,
    Int.ofNat 204409192301, Int.negSucc 109930396121, Int.negSucc 131841053719, Int.ofNat 92415152996, Int.ofNat 74307016621, Int.negSucc 83760535717, Int.negSucc 16836452933, Int.ofNat 52539653837,
    Int.negSucc 23429855824, Int.negSucc 3389124063, Int.ofNat 21282080463, Int.negSucc 14191482633, Int.negSucc 1402274864, Int.ofNat 1674758901, Int.negSucc 3558209477, Int.ofNat 1972825520,
    Int.ofNat 59037149, Int.ofNat 411677275, Int.ofNat 349241357, Int.ofNat 56374108, Int.ofNat 87262735, Int.ofNat 8468749, Int.ofNat 10939170, Int.ofNat 1143210,
    Int.ofNat 845383, Int.ofNat 102489, Int.ofNat 42751, Int.ofNat 5071, Int.ofNat 1333, Int.ofNat 2, Int.ofNat 11, Int.negSucc 22
],
  [
    Int.negSucc 46687917171742430522, Int.ofNat 87682188925210764203, Int.negSucc 67796307103168037961, Int.ofNat 31973796358254119089, Int.ofNat 10397068438570337866, Int.negSucc 41134273068034386453, Int.ofNat 47630531030025208803, Int.negSucc 33173549404667608695,
    Int.ofNat 12340942373939385056, Int.ofNat 2008311836485947069, Int.negSucc 6510219578882500267, Int.ofNat 5041464801211990963, Int.negSucc 2391928346702044488, Int.ofNat 760254245711669667, Int.negSucc 160221072563448916, Int.ofNat 21191960252786148,
    Int.negSucc 712022226231777, Int.negSucc 828692469042877, Int.ofNat 99063309119888, Int.ofNat 28340761072591, Int.ofNat 173814934104797, Int.ofNat 113341547548287, Int.negSucc 456684121799415, Int.ofNat 134968071002527,
    Int.ofNat 395434161891325, Int.negSucc 275236037434742, Int.negSucc 207671492440659, Int.ofNat 238077960562969, Int.ofNat 79891701985388, Int.negSucc 144499891616399, Int.negSucc 27829739791112, Int.ofNat 69997325123396,
    Int.ofNat 12197120556243, Int.negSucc 27759329446875, Int.negSucc 6836102727335, Int.ofNat 8360861457242, Int.ofNat 3531458581025, Int.negSucc 1155138807247, Int.negSucc 1274838998321, Int.negSucc 718151142336,
    Int.ofNat 70086703754, Int.ofNat 781850335051, Int.ofNat 362137767888, Int.negSucc 477441835837, Int.negSucc 402943993500, Int.ofNat 234822873518, Int.ofNat 318417325056, Int.negSucc 115778601605,
    Int.negSucc 217089470913, Int.ofNat 73417787049, Int.ofNat 133009698297, Int.negSucc 65945832538, Int.negSucc 66562342501, Int.ofNat 70350260003, Int.ofNat 4274718841, Int.negSucc 54278918830,
    Int.ofNat 32758780874, Int.ofNat 14389921064, Int.negSucc 19524765689, Int.ofNat 9339212479, Int.negSucc 3774698132, Int.negSucc 5027059337, Int.ofNat 2817535494, Int.negSucc 1192693706,
    Int.ofNat 963700744, Int.ofNat 428735072, Int.ofNat 146911799, Int.ofNat 190354404, Int.ofNat 20683707, Int.ofNat 31700377, Int.ofNat 3104831, Int.ofNat 3036739,
    Int.ofNat 345959, Int.ofNat 186930, Int.ofNat 23436, Int.ofNat 7447, Int.ofNat 642, Int.ofNat 151, Int.negSucc 47, Int.negSucc 2
],
  [
    Int.ofNat 21780225530241135838, Int.negSucc 37050882157151792348, Int.ofNat 17801935419459076782, Int.ofNat 10397068438570337866, Int.negSucc 37029116650257302374, Int.ofNat 49439671643149145030, Int.negSucc 42673701321738462041, Int.ofNat 23684790445335197610,
    Int.negSucc 4999412279394820515, Int.negSucc 5161265560100110155, Int.ofNat 6747136029975367691, Int.negSucc 4307661420635315049, Int.ofNat 1782755491681193189, Int.negSucc 485886549535569085, Int.ofNat 81254620569783539, Int.negSucc 6718941024279539,
    Int.negSucc 869271645652521, Int.ofNat 803722224156805, Int.negSucc 11694148549941, Int.negSucc 18543952600669, Int.negSucc 165049903096563, Int.negSucc 165586864269788, Int.ofNat 454814281686616, Int.negSucc 69219227956945,
    Int.negSucc 422338637236162, Int.ofNat 231016635050919, Int.ofNat 241232164041811, Int.negSucc 218029805506080, Int.negSucc 103433956555087, Int.ofNat 137522779889093, Int.ofNat 39774712622556, Int.negSucc 67526788905011,
    Int.negSucc 17220521180846, Int.ofNat 26367235631491, Int.ofNat 8864495619421, Int.negSucc 7346677070913, Int.negSucc 4367196429219, Int.ofNat 518563350921, Int.ofNat 1583820053190, Int.ofNat 1020296335057,
    Int.negSucc 153649476205, Int.negSucc 883547863881, Int.negSucc 347819942612, Int.ofNat 500416895718, Int.ofNat 397841543031, Int.negSucc 242357918252, Int.negSucc 313140833294, Int.ofNat 126854349373,
    Int.ofNat 216233966592, Int.negSucc 88495753108, Int.negSucc 140202870895, Int.ofNat 80675621184, Int.ofNat 82170252729, Int.negSucc 79750890736, Int.negSucc 23760296202, Int.ofNat 54093329948,
    Int.negSucc 19751167973, Int.negSucc 6140889671, Int.ofNat 21020836916, Int.negSucc 13390631740, Int.negSucc 2120588455, Int.ofNat 1998967113, Int.negSucc 3372675657, Int.ofNat 1884547675,
    Int.ofNat 135041623, Int.ofNat 373979323, Int.ofNat 338405872, Int.ofNat 50722104, Int.ofNat 80263293, Int.ofNat 7704450, Int.ofNat 9710729, Int.ofNat 1026638,
    Int.ofNat 726641, Int.ofNat 89235, Int.ofNat 35475, Int.ofNat 4159, Int.ofNat 1045, Int.negSucc 23, Int.ofNat 5, Int.negSucc 20
],
  [
    Int.ofNat 5471965918123603010, Int.negSucc 15351873638882015372, Int.ofNat 27099594088276222468, Int.negSucc 41134273068034386453, Int.ofNat 49439671643149145030, Int.negSucc 45649940805219314186, Int.ofNat 30460610231482577190, Int.negSucc 11645384237614099252,
    Int.negSucc 2082085628778268827, Int.ofNat 7228999973983808494, Int.negSucc 6168777923096582225, Int.ofNat 3236235514559563872, Int.negSucc 1118003389668795834, Int.ofNat 236715516138928236, Int.negSucc 23316041560223331, Int.negSucc 707744337996801,
    Int.ofNat 1168643585877308, Int.negSucc 626909528548152, Int.negSucc 83662507937327, Int.negSucc 3944660937223, Int.ofNat 144406351770973, Int.ofNat 231410916078417, Int.negSucc 439162733378898, Int.negSucc 17580262723172,
    Int.ofNat 445473472392636, Int.negSucc 169064709230266, Int.negSucc 276755560218659, Int.ofNat 187016313067132, Int.ofNat 130684928470413, Int.negSucc 124746971729828, Int.negSucc 55169682296992, Int.ofNat 62643101406828,
    Int.ofNat 23933873623305, Int.negSucc 24597509228660, Int.negSucc 10802445398207, Int.ofNat 6848668080254, Int.ofNat 4405374183451, Int.negSucc 511785674014, Int.negSucc 1222024999991, Int.negSucc 896353145351,
    Int.negSucc 120297716139, Int.ofNat 762906874913, Int.ofNat 493943935469, Int.negSucc 408077976707, Int.negSucc 470468976588, Int.ofNat 171624440066, Int.ofNat 350522739632, Int.negSucc 70725427146,
    Int.negSucc 235035312787, Int.ofNat 44320902356, Int.ofNat 146543408240, Int.negSucc 48504803234, Int.negSucc 78902843418, Int.ofNat 62355501593, Int.ofNat 14189105559, Int.negSucc 53987345868,
    Int.ofNat 28456336615, Int.ofNat 17251114390, Int.negSucc 20024747900, Int.ofNat 7770302285, Int.negSucc 2748724875, Int.negSucc 5109163416, Int.ofNat 2810153595, Int.negSucc 969981498,
    Int.ofNat 869290222, Int.ofNat 441249795, Int.ofNat 127320452, Int.ofNat 174942907, Int.ofNat 18153256, Int.ofNat 27610373, Int.ofNat 2723241, Int.ofNat 2530594,
    Int.ofNat 293881, Int.ofNat 149057, Int.ofNat 18837, Int.ofNat 5611, Int.ofNat 422, Int.ofNat 97, Int.negSucc 46, Int.negSucc 3
],
  [
    Int.negSucc 21164238288881305849, Int.ofNat 43727429102993289887, Int.negSucc 46654063153421850919, Int.ofNat 47630531030025208803, Int.negSucc 42673701321738462041, Int.ofNat 30460610231482577190, Int.negSucc 14336570848734116262, Int.ofNat 440007688006021884,
    Int.ofNat 6797077852853871826, Int.negSucc 7431650168054728710, Int.ofNat 4750753800263245379, Int.negSucc 2011854814531775780, Int.ofNat 532955492339261674, Int.negSucc 64852954109195046, Int.negSucc 3539401029118259, Int.ofNat 1442620691087340,
    Int.negSucc 844010767699818, Int.ofNat 435396902446618, Int.ofNat 161351648008650, Int.ofNat 41474168375199, Int.negSucc 106211008842653, Int.negSucc 304531884543567, Int.ofNat 398225377413528, Int.ofNat 123092990689040,
    Int.negSucc 453897896925139, Int.ofNat 86570828528660, Int.ofNat 309709283714388, Int.negSucc 142577863156251, Int.negSucc 159105971697401, Int.ofNat 105478881480920, Int.ofNat 71006391478665, Int.negSucc 54768150853350,
    Int.negSucc 30851866592641, Int.ofNat 21104156991868, Int.ofNat 13488933458968, Int.negSucc 5174131416390, Int.negSucc 5389481672868, Int.negSucc 241895998192, Int.ofNat 1533219070120, Int.ofNat 1161543422730,
    Int.ofNat 53758026327, Int.negSucc 808640345392, Int.negSucc 487222901139, Int.ofNat 388275859433, Int.ofNat 463716817664, Int.negSucc 151136616449, Int.negSucc 339483210165, Int.ofNat 64560939541,
    Int.ofNat 228217959249, Int.negSucc 49559148921, Int.negSucc 149485441454, Int.ofNat 58573047492, Int.ofNat 92829897424, Int.negSucc 70968631398, Int.negSucc 34532782078, Int.ofNat 55390350953,
    Int.negSucc 13390591164, Int.negSucc 10393616383, Int.ofNat 20203525528, Int.negSucc 11926561992, Int.negSucc 3193877263, Int.ofNat 2454612889, Int.negSucc 3038870663, Int.ofNat 1730510899,
    Int.ofNat 245294068, Int.ofNat 316904726, Int.ofNat 318231108, Int.ofNat 42575298, Int.ofNat 69430018, Int.ofNat 6586333, Int.ofNat 7919316, Int.ofNat 855557,
    Int.ofNat 561256, Int.ofNat 70396, Int.ofNat 25783, Int.ofNat 2932, Int.ofNat 682, Int.negSucc 54, Int.negSucc 1, Int.negSucc 17
],
  [
    Int.ofNat 20973369615716063865, Int.negSucc 41305393092837450693, Int.ofNat 38808899869371979216, Int.negSucc 33173549404667608695, Int.ofNat 23684790445335197610, Int.negSucc 11645384237614099252, Int.ofNat 440007688006021884, Int.ofNat 6469171792318461966,
    Int.negSucc 7985829020823831773, Int.ofNat 5864783938923390863, Int.negSucc 2916900710982810467, Int.ofNat 935618255691936396, Int.negSucc 144502459457505466, Int.negSucc 10897511569554809, Int.ofNat 5096347639897691, Int.ofNat 370411766570574,
    Int.ofNat 790934665137037, Int.negSucc 272075734768692, Int.negSucc 214970085961134, Int.negSucc 88438131521845, Int.ofNat 40604535895343, Int.ofNat 375535597865897, Int.negSucc 322537767406368, Int.negSucc 239873290811520,
    Int.ofNat 436342931852541, Int.ofNat 14201014123220, Int.negSucc 329636027530562, Int.ofNat 82835145197846, Int.ofNat 183839945178378, Int.negSucc 77137517279607, Int.negSucc 87219088763846, Int.ofNat 42928599844639,
    Int.ofNat 38159931344284, Int.negSucc 16535545582913, Int.negSucc 15439790411429, Int.ofNat 3612368343368, Int.ofNat 5227413419817, Int.ofNat 610814446470, Int.negSucc 1000429301951, Int.negSucc 1123962536704,
    Int.negSucc 415825281357, Int.ofNat 683738934308, Int.ofNat 664931964730, Int.negSucc 275388713618, Int.negSucc 544025223299, Int.ofNat 64531103022, Int.ofNat 378657203457, Int.ofNat 1747062565,
    Int.negSucc 249300323844, Int.negSucc 1928493647, Int.ofNat 159519271810, Int.negSucc 19997116307, Int.negSucc 93849960213, Int.ofNat 47937085045, Int.ofNat 28228992487, Int.negSucc 51680925041,
    Int.ofNat 21408054400, Int.ofNat 20787337199, Int.negSucc 20183328480, Int.ofNat 5390905391, Int.negSucc 1310607386, Int.negSucc 5093916865, Int.ofNat 2740079209, Int.negSucc 657203904,
    Int.ofNat 736764643, Int.ofNat 447982444, Int.ofNat 102381414, Int.ofNat 152662212, Int.ofNat 14977759, Int.ofNat 22261616, Int.ofNat 2232032, Int.ofNat 1908786,
    Int.ofNat 228451, Int.ofNat 105046, Int.ofNat 13367, Int.ofNat 3603, Int.ofNat 186, Int.ofNat 44, Int.negSucc 44, Int.negSucc 3
]
]

private def bx_LL_3_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 11469664452921623234, Int.ofNat 21762553568572250289, Int.negSucc 18192610244827403927, Int.ofNat 12340942373939385056, Int.negSucc 4999412279394820515, Int.negSucc 2082085628778268827, Int.ofNat 6797077852853871826, Int.negSucc 7985829020823831773,
    Int.ofNat 6268238481133184611, Int.negSucc 3489150371511712139, Int.ofNat 1300337822001227252, Int.negSucc 247601381742945325, Int.negSucc 19178705229941529, Int.ofNat 15700249712483577, Int.ofNat 2094560638944432, Int.negSucc 566572030467631,
    Int.negSucc 1125099049535748, Int.ofNat 21200828465018, Int.ofNat 232766271493535, Int.ofNat 135633239585480, Int.ofNat 56179796443056, Int.negSucc 425579318977471, Int.ofNat 202413458288895, Int.ofNat 354056681767839,
    Int.negSucc 379792891319173, Int.negSucc 127903280098609, Int.ofNat 328187703619095, Int.negSucc 9454462824304, Int.negSucc 199099137316764, Int.ofNat 40050838805210, Int.ofNat 99021818807656, Int.negSucc 26456759216030,
    Int.negSucc 43859648404918, Int.ofNat 9734519043686, Int.ofNat 17637033384967, Int.negSucc 1040690650141, Int.negSucc 5973117152820, Int.negSucc 1420136513121, Int.ofNat 1213654889008, Int.ofNat 1266472349503,
    Int.ofNat 370105783755, Int.negSucc 624120815572, Int.negSucc 647077509127, Int.ofNat 191468875335, Int.ofNat 517794970312, Int.negSucc 7608238954, Int.negSucc 349037303278, Int.negSucc 28964649630,
    Int.ofNat 227681940635, Int.ofNat 8843650457, Int.negSucc 152015048626, Int.ofNat 23796878391, Int.ofNat 101974886068, Int.negSucc 54844996136, Int.negSucc 47446227830, Int.ofNat 54522231561,
    Int.negSucc 4332058384, Int.negSucc 15501330070, Int.ofNat 18345335482, Int.negSucc 9687425591, Int.negSucc 4417106527, Int.ofNat 2919445777, Int.negSucc 2537951458, Int.ofNat 1507920392,
    Int.ofNat 366173825, Int.ofNat 248586532, Int.ofNat 286909265, Int.ofNat 33443573, Int.ofNat 56006427, Int.ofNat 5293288, Int.ofNat 5884033, Int.ofNat 658020,
    Int.ofNat 385893, Int.ofNat 49772, Int.ofNat 16187, Int.ofNat 1701, Int.ofNat 354, Int.negSucc 75, Int.negSucc 5, Int.negSucc 14
],
  [
    Int.ofNat 2059122866417466967, Int.negSucc 3331643804710710364, Int.ofNat 1122455090840518285, Int.ofNat 2008311836485947069, Int.negSucc 5161265560100110155, Int.ofNat 7228999973983808494, Int.negSucc 7431650168054728710, Int.ofNat 5864783938923390863,
    Int.negSucc 3489150371511712139, Int.ofNat 1448872241917206545, Int.negSucc 323661519167797016, Int.negSucc 24030127748913626, Int.ofNat 31031961512780468, Int.ofNat 2193728965144243, Int.negSucc 4198979070360142, Int.negSucc 1346740067285521,
    Int.ofNat 1084821094603362, Int.ofNat 366919710421558, Int.negSucc 164111236574261, Int.negSucc 162790331543099, Int.negSucc 183880487529837, Int.ofNat 431243659521455, Int.negSucc 39033767135346, Int.negSucc 442379847196936,
    Int.ofNat 275689611230391, Int.ofNat 240754804503466, Int.negSucc 293190237600007, Int.negSucc 73397992857223, Int.ofNat 197984317072525, Int.ofNat 5102746478853, Int.negSucc 104954448236177, Int.ofNat 6055963144620,
    Int.ofNat 47207750909213, Int.negSucc 1627259088395, Int.negSucc 17975133868800, Int.negSucc 1784237493840, Int.ofNat 5143092116933, Int.ofNat 2164711104163, Int.negSucc 434827436135, Int.negSucc 1296998250602,
    Int.negSucc 793943914373, Int.ofNat 485264145453, Int.ofNat 820282382046, Int.negSucc 58668252327, Int.negSucc 580221062261, Int.negSucc 89572412282, Int.ofNat 374943045078, Int.ofNat 99912040253,
    Int.negSucc 242998940496, Int.negSucc 63919838833, Int.ofNat 161911788279, Int.ofNat 19844442076, Int.negSucc 105948710140, Int.ofNat 25382954645, Int.ofNat 44431544738, Int.negSucc 45409773122,
    Int.ofNat 11404688453, Int.ofNat 23970129321, Int.negSucc 19381410621, Int.ofNat 2304472576, Int.ofNat 370308795, Int.negSucc 4847470299, Int.ofNat 2557946901, Int.negSucc 288426090,
    Int.ofNat 579347910, Int.ofNat 438226806, Int.ofNat 76303479, Int.ofNat 125091724, Int.ofNat 11665961, Int.ofNat 16450324, Int.ofNat 1702287, Int.ofNat 1289277,
    Int.ofNat 160867, Int.ofNat 64530, Int.ofNat 8170, Int.ofNat 1914, Int.negSucc 0, Int.ofNat 7, Int.negSucc 37, Int.negSucc 2
],
  [
    Int.ofNat 2472811167164448731, Int.negSucc 5199562209377490558, Int.ofNat 5837190140557554522, Int.negSucc 6510219578882500267, Int.ofNat 6747136029975367691, Int.negSucc 6168777923096582225, Int.ofNat 4750753800263245379, Int.negSucc 2916900710982810467,
    Int.ofNat 1300337822001227252, Int.negSucc 323661519167797016, Int.negSucc 25274310698280901, Int.ofNat 42602375177527161, Int.ofNat 489187305601873, Int.negSucc 8690401460459922, Int.negSucc 181455167617559, Int.ofNat 2603708068510471,
    Int.negSucc 161165424575515, Int.negSucc 639998640981959, Int.negSucc 32088749488793, Int.ofNat 126268857553891, Int.ofNat 323495092422106, Int.negSucc 363502153094118, Int.negSucc 154977976277719, Int.ofNat 477209308084867,
    Int.negSucc 123617396931522, Int.negSucc 332700025677552, Int.ofNat 219442504532702, Int.ofNat 154270388733206, Int.negSucc 173866756815883, Int.negSucc 53964640083697, Int.ofNat 99307783807386, Int.ofNat 17719363116502,
    Int.negSucc 46020554657954, Int.negSucc 8042631350317, Int.ofNat 17595480277643, Int.ofNat 4903996031904, Int.negSucc 4985880003320, Int.negSucc 2776927755759, Int.ofNat 393776357617, Int.ofNat 1183599316064,
    Int.ofNat 771114822867, Int.negSucc 269778457822, Int.negSucc 763634451508, Int.negSucc 101659752543, Int.ofNat 511473664867, Int.ofNat 183424582513, Int.negSucc 311964258217, Int.negSucc 147293966017,
    Int.ofNat 196963463306, Int.ofNat 83215008804, Int.negSucc 136937478063, Int.negSucc 23472621330, Int.ofNat 102933474782, Int.negSucc 29308726439, Int.negSucc 59245015792, Int.ofNat 49117836896,
    Int.ofNat 6818283079, Int.negSucc 20362293082, Int.ofNat 14983423228, Int.negSucc 6674451443, Int.negSucc 5489897958, Int.ofNat 3242212055, Int.negSucc 1876154718, Int.ofNat 1225263393,
    Int.ofNat 468359389, Int.ofNat 178934226, Int.ofNat 244209026, Int.ofNat 24760921, Int.ofNat 41627418, Int.ofNat 3993679, Int.ofNat 3934755, Int.ofNat 462629,
    Int.ofNat 232799, Int.ofNat 30946, Int.ofNat 8571, Int.ofNat 721, Int.ofNat 128, Int.negSucc 79, Int.negSucc 6, Int.negSucc 10
],
  [
    Int.negSucc 2809475479401801311, Int.ofNat 5584034257575860238, Int.negSucc 5430831756684530262, Int.ofNat 5041464801211990963, Int.negSucc 4307661420635315049, Int.ofNat 3236235514559563872, Int.negSucc 2011854814531775780, Int.ofNat 935618255691936396,
    Int.negSucc 247601381742945325, Int.negSucc 24030127748913626, Int.ofNat 42602375177527161, Int.negSucc 608765927202012, Int.negSucc 11712019018875435, Int.ofNat 1677850139590833, Int.ofNat 3868242021761567, Int.negSucc 1333213571924159,
    Int.negSucc 942495598829406, Int.ofNat 442847166354924, Int.ofNat 261592929278988, Int.ofNat 24359058936321, Int.negSucc 428765992853842, Int.ofNat 203399341092966, Int.ofNat 343107806127828, Int.negSucc 428744812698589,
    Int.negSucc 61772611170616, Int.ofNat 377978765089156, Int.negSucc 105893924365099, Int.negSucc 219068089652995, Int.ofNat 123614663923631, Int.ofNat 99300863935153, Int.negSucc 81059780502777, Int.negSucc 40824146037747,
    Int.ofNat 39157127638332, Int.ofNat 17650327255724, Int.negSucc 14167302285794, Int.negSucc 8236054716972, Int.ofNat 3009502175915, Int.ofNat 3618672282795, Int.ofNat 607416530134, Int.negSucc 1200244797973,
    Int.negSucc 1157288357844, Int.ofNat 110935054142, Int.ofNat 860310645207, Int.ofNat 237868518922, Int.negSucc 515429167930, Int.negSucc 272558617411, Int.ofNat 303047708441, Int.ofNat 208194534194,
    Int.negSucc 194976237408, Int.negSucc 132062888092, Int.ofNat 140574262252, Int.ofNat 66877962241, Int.negSucc 107071038046, Int.negSucc 5216760556, Int.ofNat 58954982393, Int.negSucc 33398264236,
    Int.negSucc 1002477614, Int.ofNat 25402610049, Int.negSucc 17021437925, Int.negSucc 1165581862, Int.ofNat 2023086045, Int.negSucc 4255053374, Int.ofNat 2232632601, Int.ofNat 83719005,
    Int.ofNat 415858978, Int.ofNat 403742135, Int.ofNat 52943888, Int.ofNat 94855663, Int.ofNat 8611955, Int.ofNat 10987619, Int.ofNat 1197851, Int.ofNat 767875,
    Int.ofNat 100911, Int.ofNat 33814, Int.ofNat 4086, Int.ofNat 788, Int.negSucc 105, Int.negSucc 10, Int.negSucc 28, Int.negSucc 1
],
  [
    Int.ofNat 1610767123335008154, Int.negSucc 3130250986067694598, Int.ofNat 2853058130556273513, Int.negSucc 2391928346702044488, Int.ofNat 1782755491681193189, Int.negSucc 1118003389668795834, Int.ofNat 532955492339261674, Int.negSucc 144502459457505466,
    Int.negSucc 19178705229941529, Int.ofNat 31031961512780468, Int.ofNat 489187305601873, Int.negSucc 11712019018875435, Int.ofNat 2585252033495315, Int.ofNat 4492896343156002, Int.negSucc 2547290940950767, Int.negSucc 924166186589576,
    Int.ofNat 1059876332991354, Int.ofNat 139117465441120, Int.negSucc 287831481800162, Int.negSucc 273412623680905, Int.ofNat 421967247608261, Int.ofNat 40812693991518, Int.negSucc 471050053173497, Int.ofNat 283570847637785,
    Int.ofNat 246130909554527, Int.negSucc 352113403483125, Int.negSucc 33154241704361, Int.ofNat 247773887665652, Int.negSucc 48793239334824, Int.negSucc 131599774176473, Int.ofNat 47928613483989, Int.ofNat 60376975682703,
    Int.negSucc 25919954463323, Int.negSucc 25817441325026, Int.ofNat 9220474345300, Int.ofNat 10302420291299, Int.negSucc 1363602308946, Int.negSucc 3491061326127, Int.negSucc 1001173323658, Int.ofNat 685862039967,
    Int.ofNat 1131689282199, Int.ofNat 271528591777, Int.negSucc 730389972637, Int.negSucc 453593193113, Int.ofNat 383866880783, Int.ofNat 383496707849, Int.negSucc 197001548050, Int.negSucc 263852761855,
    Int.ofNat 118987804032, Int.ofNat 158542671993, Int.negSucc 93170490989, Int.negSucc 76886313551, Int.ofNat 87682668036, Int.ofNat 5149504217, Int.negSucc 64985692467, Int.ofNat 37126344894,
    Int.ofNat 18368454814, Int.negSucc 23453671388, Int.ofNat 9944628210, Int.negSucc 3123777482, Int.negSucc 6056301069, Int.ofNat 3279999139, Int.negSucc 1106372521, Int.ofNat 908048951,
    Int.ofNat 523363364, Int.ofNat 117517826, Int.ofNat 192727948, Int.ofNat 17482544, Int.ofNat 28060529, Int.ofNat 2811720, Int.ofNat 2328796, Int.ofNat 292681,
    Int.ofNat 120651, Int.ofNat 16356, Int.ofNat 3662, Int.ofNat 106, Int.ofNat 13, Int.negSucc 68, Int.negSucc 5, Int.negSucc 6
],
  [
    Int.negSucc 609392653789989598, Int.ofNat 1162320864210946690, Int.negSucc 1000895920490629602, Int.ofNat 760254245711669667, Int.negSucc 485886549535569085, Int.ofNat 236715516138928236, Int.negSucc 64852954109195046, Int.negSucc 10897511569554809,
    Int.ofNat 15700249712483577, Int.ofNat 2193728965144243, Int.negSucc 8690401460459922, Int.ofNat 1677850139590833, Int.ofNat 4492896343156002, Int.negSucc 3059881836820936, Int.negSucc 774954432306072, Int.ofNat 1552520247229538,
    Int.negSucc 145032859806384, Int.negSucc 508475997027322, Int.negSucc 13427130135694, Int.ofNat 472652993299536, Int.negSucc 240230802250388, Int.negSucc 306896259353752, Int.ofNat 475521344480337, Int.negSucc 54563440840489,
    Int.negSucc 379614736731071, Int.ofNat 243921892484889, Int.ofNat 170977133088182, Int.negSucc 226018755266534, Int.negSucc 38974048294422, Int.ofNat 139323699584318, Int.negSucc 4269080559107, Int.negSucc 69410688468965,
    Int.ofNat 6834221260433, Int.ofNat 30428665004315, Int.negSucc 1419115832973, Int.negSucc 11864880998428, Int.negSucc 1588325029893, Int.ofNat 3736216818564, Int.ofNat 1926444961532, Int.negSucc 543979380786,
    Int.negSucc 1281588392301, Int.negSucc 434063752151, Int.ofNat 653132992381, Int.ofNat 548823919877, Int.negSucc 287131922213, Int.negSucc 427456865100, Int.ofNat 134173933736, Int.ofNat 288872666640,
    Int.negSucc 89377378946, Int.negSucc 184020021567, Int.ofNat 84071305721, Int.ofNat 109431646718, Int.negSucc 88139695484, Int.negSucc 39783181803, Int.ofNat 66060946988, Int.negSucc 15211904829,
    Int.negSucc 13983909674, Int.ofNat 23629172869, Int.negSucc 12815252979, Int.negSucc 4420008156, Int.ofNat 3303841369, Int.negSucc 3281296939, Int.ofNat 1773545468, Int.ofNat 394144888,
    Int.ofNat 267634392, Int.ofNat 342701751, Int.ofNat 34755654, Int.ofNat 65362991, Int.ofNat 6022986, Int.ofNat 6512535, Int.ofNat 766016, Int.ofNat 394667,
    Int.ofNat 54857, Int.ofNat 14583, Int.ofNat 1451, Int.ofNat 204, Int.negSucc 133, Int.negSucc 13, Int.negSucc 19, Int.negSucc 1
],
  [
    Int.ofNat 159441608822700345, Int.negSucc 297688953906149864, Int.ofNat 239625110310972865, Int.negSucc 160221072563448916, Int.ofNat 81254620569783539, Int.negSucc 23316041560223331, Int.negSucc 3539401029118259, Int.ofNat 5096347639897691,
    Int.ofNat 2094560638944432, Int.negSucc 4198979070360142, Int.negSucc 181455167617559, Int.ofNat 3868242021761567, Int.negSucc 2547290940950767, Int.negSucc 774954432306072, Int.ofNat 1735653851381815, Int.negSucc 378234157089847,
    Int.negSucc 614683115467345, Int.ofNat 239757141071647, Int.ofNat 420761677880347, Int.negSucc 428594083548853, Int.negSucc 84739766616376, Int.ofNat 483897356253396, Int.negSucc 321944296779296, Int.negSucc 199766937394750,
    Int.ofNat 407810465105774, Int.negSucc 65805631177113, Int.negSucc 268124565580074, Int.ofNat 146686281814769, Int.ofNat 120830043274500, Int.negSucc 116042374846848, Int.negSucc 42522954672433, Int.ofNat 65033199026381,
    Int.ofNat 14639782885197, Int.negSucc 29068755937580, Int.negSucc 6950587361630, Int.ofNat 10239571161014, Int.ofNat 4270127458300, Int.negSucc 2256142139950, Int.negSucc 2465450970804, Int.negSucc 383482411310,
    Int.ofNat 1167411861506, Int.ofNat 884976835701, Int.negSucc 426162836057, Int.negSucc 737859330084, Int.ofNat 95420285221, Int.ofNat 505207288456, Int.ofNat 5439406572, Int.negSucc 325686103660,
    Int.negSucc 9087299023, Int.ofNat 204559669966, Int.negSucc 16873057235, Int.negSucc 120783235427, Int.ofNat 50378960905, Int.ofNat 42972303314, Int.negSucc 59070385047, Int.ofNat 18206651501,
    Int.ofNat 27385133566, Int.negSucc 23187135650, Int.ofNat 3657742808, Int.ofNat 427887373, Int.negSucc 5809580305, Int.ofNat 2953870504, Int.negSucc 335715364, Int.ofNat 597305396,
    Int.ofNat 512913977, Int.ofNat 70942079, Int.ofNat 138100616, Int.ofNat 11907549, Int.ofNat 16809707, Int.ofNat 1821276, Int.ofNat 1192620, Int.ofNat 162468,
    Int.ofNat 52025, Int.ofNat 6845, Int.ofNat 1136, Int.negSucc 168, Int.negSucc 24, Int.negSucc 49, Int.negSucc 3, Int.negSucc 3
],
  [
    Int.negSucc 29045934349465640, Int.ofNat 52707361528957140, Int.negSucc 38620751091722967, Int.ofNat 21191960252786148, Int.negSucc 6718941024279539, Int.negSucc 707744337996801, Int.ofNat 1442620691087340, Int.ofNat 370411766570574,
    Int.negSucc 566572030467631, Int.negSucc 1346740067285521, Int.ofNat 2603708068510471, Int.negSucc 1333213571924159, Int.negSucc 924166186589576, Int.ofNat 1552520247229538, Int.negSucc 378234157089847, Int.negSucc 641127588496345,
    Int.ofNat 395709526084923, Int.ofNat 344243244553129, Int.negSucc 533255860396084, Int.ofNat 100178244723002, Int.ofNat 398513205611186, Int.negSucc 465032612795699, Int.ofNat 40462248522425, Int.ofNat 389635109872162,
    Int.negSucc 301470641437449, Int.negSucc 134601724699185, Int.ofNat 285395855468426, Int.negSucc 24338587712311, Int.negSucc 170338376625231, Int.ofNat 60463631609936, Int.ofNat 80232853915067, Int.negSucc 43595258604229,
    Int.negSucc 34335384036299, Int.ofNat 21269113990509, Int.ofNat 14766665913506, Int.negSucc 7376595070456, Int.negSucc 6447769091379, Int.ofNat 1187619575118, Int.ofNat 2616372229979, Int.ofNat 760125225683,
    Int.negSucc 837627655847, Int.negSucc 978211209856, Int.ofNat 112187603786, Int.ofNat 718641680293, Int.ofNat 108389274595, Int.negSucc 455450916236, Int.negSucc 118706663864, Int.ofNat 284545562846,
    Int.ofNat 65277638361, Int.negSucc 186244523913, Int.negSucc 7024707788, Int.ofNat 127892985031, Int.negSucc 44051665823, Int.negSucc 68694329790, Int.ofNat 59640222444, Int.ofNat 6794954454,
    Int.negSucc 24332356463, Int.ofNat 17801392683, Int.negSucc 7115075007, Int.negSucc 6666491607, Int.ofNat 3893237433, Int.negSucc 2025000067, Int.ofNat 1241417863, Int.ofNat 582729187,
    Int.ofNat 152492417, Int.ofNat 261972719, Int.ofNat 22233178, Int.ofNat 40018622, Int.ofNat 3946400, Int.ofNat 3343851, Int.ofNat 434254, Int.ofNat 169761,
    Int.ofNat 24597, Int.ofNat 4823, Int.ofNat 124, Int.negSucc 11, Int.negSucc 111, Int.negSucc 9, Int.negSucc 11, Int.negSucc 0
]
]

private def bx_LL_3_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 3290250094930040, Int.negSucc 5622189798025168, Int.ofNat 3259600739690420, Int.negSucc 712022226231777, Int.negSucc 869271645652521, Int.ofNat 1168643585877308, Int.negSucc 844010767699818, Int.ofNat 790934665137037,
    Int.negSucc 1125099049535748, Int.ofNat 1084821094603362, Int.negSucc 161165424575515, Int.negSucc 942495598829406, Int.ofNat 1059876332991354, Int.negSucc 145032859806384, Int.negSucc 614683115467345, Int.ofNat 395709526084923,
    Int.ofNat 309102040516537, Int.negSucc 579918199941006, Int.ofNat 217374178021907, Int.ofNat 307013073825308, Int.negSucc 508647909755403, Int.ofNat 228146672618567, Int.ofNat 260783695948790, Int.negSucc 422766648238147,
    Int.ofNat 80162443498681, Int.ofNat 286314266966412, Int.negSucc 204511217318415, Int.negSucc 106499402681707, Int.ofNat 166259803625704, Int.ofNat 13563434053305, Int.negSucc 94552399779516, Int.ofNat 9596954856365,
    Int.ofNat 45044957538980, Int.negSucc 6749642324032, Int.negSucc 19588400182645, Int.ofNat 1147670444634, Int.ofNat 7838550227290, Int.ofNat 1418509747086, Int.negSucc 2634198740318, Int.negSucc 1711943905859,
    Int.ofNat 515535698178, Int.ofNat 1232470223372, Int.ofNat 179856053281, Int.negSucc 739184328639, Int.negSucc 304838554504, Int.ofNat 429508642303, Int.ofNat 246742606273, Int.negSucc 266967709333,
    Int.negSucc 156209201136, Int.ofNat 182426298696, Int.ofNat 77368195448, Int.negSucc 131673517202, Int.negSucc 6328918369, Int.ofNat 72319064145, Int.negSucc 38101139424, Int.negSucc 4694960927,
    Int.ofNat 30333286663, Int.negSucc 18656272109, Int.negSucc 2670158301, Int.ofNat 3226610875, Int.negSucc 4649207420, Int.ofNat 2301783724, Int.ofNat 295186874, Int.ofNat 338037432,
    Int.ofNat 437736680, Int.ofNat 40882254, Int.ofNat 87656503, Int.ofNat 7813494, Int.ofNat 8719684, Int.ofNat 1057766, Int.ofNat 512458, Int.ofNat 75921,
    Int.ofNat 17663, Int.ofNat 1816, Int.ofNat 156, Int.negSucc 215, Int.negSucc 23, Int.negSucc 29, Int.negSucc 1, Int.negSucc 1
],
  [
    Int.ofNat 159764629260818, Int.negSucc 427029673757433, Int.ofNat 660589482624158, Int.negSucc 828692469042877, Int.ofNat 803722224156805, Int.negSucc 626909528548152, Int.ofNat 435396902446618, Int.negSucc 272075734768692,
    Int.ofNat 21200828465018, Int.ofNat 366919710421558, Int.negSucc 639998640981959, Int.ofNat 442847166354924, Int.ofNat 139117465441120, Int.negSucc 508475997027322, Int.ofNat 239757141071647, Int.ofNat 344243244553129,
    Int.negSucc 579918199941006, Int.ofNat 257911138675831, Int.ofNat 255127494062862, Int.negSucc 511208776563154, Int.ofNat 335420084645794, Int.ofNat 121200991550353, Int.negSucc 432929257555185, Int.ofNat 263985542950347,
    Int.ofNat 171249968698923, Int.negSucc 316792867622128, Int.ofNat 43664366454198, Int.ofNat 195377572847167, Int.negSucc 101731041348081, Int.negSucc 83432756475702, Int.ofNat 78117398343365, Int.ofNat 28454990334349,
    Int.negSucc 42508682626498, Int.negSucc 10068271571491, Int.ofNat 18483048392879, Int.ofNat 5161439402657, Int.negSucc 6327396068067, Int.negSucc 3341136735198, Int.ofNat 1298286481370, Int.ofNat 2052323969682,
    Int.ofNat 340137995844, Int.negSucc 1109208144450, Int.negSucc 638918892217, Int.ofNat 538290198326, Int.ofNat 533368536756, Int.negSucc 259333170182, Int.negSucc 360959307912, Int.ofNat 147370479472,
    Int.ofNat 215075641037, Int.negSucc 109974353599, Int.negSucc 107536648876, Int.ofNat 101635066971, Int.ofNat 18715282283, Int.negSucc 78285943694, Int.ofNat 36821252052, Int.ofNat 26703151134,
    Int.negSucc 28321302515, Int.ofNat 8537267781, Int.negSucc 1078417632, Int.negSucc 7203182893, Int.ofNat 3646616859, Int.negSucc 728109760, Int.ofNat 734644626, Int.ofNat 618932312,
    Int.ofNat 78203622, Int.ofNat 175799137, Int.ofNat 14216509, Int.ofNat 21168038, Int.ofNat 2356817, Int.ofNat 1440726, Int.ofNat 209833, Int.ofNat 58258,
    Int.ofNat 8129, Int.ofNat 986, Int.negSucc 315, Int.negSucc 50, Int.negSucc 72, Int.negSucc 5, Int.negSucc 5, Int.negSucc 0
],
  [
    Int.negSucc 89983721029380, Int.ofNat 175834011717704, Int.negSucc 154533020235852, Int.ofNat 99063309119888, Int.negSucc 11694148549941, Int.negSucc 83662507937327, Int.ofNat 161351648008650, Int.negSucc 214970085961134,
    Int.ofNat 232766271493535, Int.negSucc 164111236574261, Int.negSucc 32088749488793, Int.ofNat 261592929278988, Int.negSucc 287831481800162, Int.negSucc 13427130135694, Int.ofNat 420761677880347, Int.negSucc 533255860396084,
    Int.ofNat 217374178021907, Int.ofNat 255127494062862, Int.negSucc 509016853037133, Int.ofNat 378853812767931, Int.ofNat 28900393141077, Int.negSucc 393850413925082, Int.ofNat 371117212939695, Int.ofNat 23800605949671,
    Int.negSucc 331222263990155, Int.ofNat 199556057439999, Int.ofNat 130369455296123, Int.negSucc 198044659446106, Int.negSucc 3017896320323, Int.ofNat 118991829734498, Int.negSucc 31149343253819, Int.negSucc 56552831481947,
    Int.ofNat 24579474651503, Int.ofNat 24670340322313, Int.negSucc 11973544695570, Int.negSucc 10903116864968, Int.ofNat 3823444828858, Int.ofNat 4922201729260, Int.negSucc 221334740766, Int.negSucc 2129598373908,
    Int.negSucc 828115450327, Int.ofNat 826519806370, Int.ofNat 846700620596, Int.negSucc 275721856719, Int.negSucc 613011219610, Int.ofNat 91651456539, Int.ofNat 397046128971, Int.negSucc 58614642691,
    Int.negSucc 247352162849, Int.ofNat 70499585869, Int.ofNat 149315398442, Int.negSucc 89589540149, Int.negSucc 65149248779, Int.ofNat 78126639353, Int.negSucc 5049016978, Int.negSucc 24829932339,
    Int.ofNat 24818643502, Int.negSucc 10531201179, Int.negSucc 7283738671, Int.ofNat 4588061492, Int.negSucc 2814603365, Int.ofNat 1490250479, Int.ofNat 664537120, Int.ofNat 160902558,
    Int.ofNat 320029430, Int.ofNat 24147163, Int.ofNat 47827281, Int.ofNat 4804319, Int.ofNat 3787856, Int.ofNat 528799, Int.ofNat 176715, Int.ofNat 27626,
    Int.ofNat 4140, Int.negSucc 149, Int.negSucc 82, Int.negSucc 160, Int.negSucc 13, Int.negSucc 15, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 15239151835153, Int.ofNat 30789919054914, Int.negSucc 30346840756181, Int.ofNat 28340761072591, Int.negSucc 18543952600669, Int.negSucc 3944660937223, Int.ofNat 41474168375199, Int.negSucc 88438131521845,
    Int.ofNat 135633239585480, Int.negSucc 162790331543099, Int.ofNat 126268857553891, Int.ofNat 24359058936321, Int.negSucc 273412623680905, Int.ofNat 472652993299536, Int.negSucc 428594083548853, Int.ofNat 100178244723002,
    Int.ofNat 307013073825308, Int.negSucc 511208776563154, Int.ofNat 378853812767931, Int.negSucc 1602964394322, Int.negSucc 360013719377918, Int.ofNat 414529694234882, Int.negSucc 91214786748567, Int.negSucc 285671438994752,
    Int.ofNat 303066557316669, Int.ofNat 15553170263992, Int.negSucc 231597668313105, Int.ofNat 106452671769535, Int.ofNat 102078130268021, Int.negSucc 100893654572354, Int.negSucc 27209398386501, Int.ofNat 60813658795505,
    Int.ofNat 3179351513398, Int.negSucc 30006282124440, Int.negSucc 349958353328, Int.ofNat 13285605443792, Int.ofNat 1585263229046, Int.negSucc 5308867336637, Int.negSucc 2042039883289, Int.ofNat 1772271334500,
    Int.ofNat 1670391176970, Int.negSucc 373923040142, Int.negSucc 1111308176399, Int.negSucc 72751967341, Int.ofNat 683657619452, Int.ofNat 144689769250, Int.negSucc 419759085872, Int.negSucc 99420355692,
    Int.ofNat 263493476748, Int.ofNat 35740260752, Int.negSucc 165168734242, Int.ofNat 25941662069, Int.ofNat 76770882881, Int.negSucc 57874544214, Int.ofNat 2502394821, Int.ofNat 36478021836,
    Int.negSucc 23725281785, Int.negSucc 1600326589, Int.ofNat 3613767334, Int.negSucc 5839717885, Int.ofNat 2717273555, Int.ofNat 298521858, Int.ofNat 348704907, Int.ofNat 520501543,
    Int.ofNat 39741167, Int.ofNat 100420080, Int.ofNat 8941188, Int.ofNat 9336551, Int.ofNat 1225062, Int.ofNat 498690, Int.ofNat 80960, Int.ofNat 14506,
    Int.ofNat 1185, Int.negSucc 54, Int.negSucc 317, Int.negSucc 33, Int.negSucc 38, Int.negSucc 2, Int.negSucc 2, Int.negSucc 0
],
  [
    Int.negSucc 89464598314449, Int.ofNat 178331807086097, Int.negSucc 177800021067917, Int.ofNat 173814934104797, Int.negSucc 165049903096563, Int.ofNat 144406351770973, Int.negSucc 106211008842653, Int.ofNat 40604535895343,
    Int.ofNat 56179796443056, Int.negSucc 183880487529837, Int.ofNat 323495092422106, Int.negSucc 428765992853842, Int.ofNat 421967247608261, Int.negSucc 240230802250388, Int.negSucc 84739766616376, Int.ofNat 398513205611186,
    Int.negSucc 508647909755403, Int.ofNat 335420084645794, Int.ofNat 28900393141077, Int.negSucc 360013719377918, Int.ofNat 424226418838822, Int.negSucc 150651379641384, Int.negSucc 233601947576808, Int.ofNat 349511281481824,
    Int.negSucc 92752781660314, Int.negSucc 206788754038629, Int.ofNat 196796014088635, Int.ofNat 36764235851724, Int.negSucc 143717189195178, Int.ofNat 34286207512569, Int.ofNat 71265288545824, Int.negSucc 37927468640073,
    Int.negSucc 29344865269714, Int.ofNat 22638313429349, Int.ofNat 12218980710206, Int.negSucc 9852568005964, Int.negSucc 5990304694146, Int.ofNat 3059532563466, Int.ofNat 3319234594802, Int.negSucc 320978113782,
    Int.negSucc 1847557778282, Int.negSucc 462560381776, Int.ofNat 982944677339, Int.ofNat 517402564703, Int.negSucc 519115924263, Int.negSucc 374235596820, Int.ofNat 296218033886, Int.ofNat 217593840069,
    Int.negSucc 193851085506, Int.negSucc 95716373494, Int.ofNat 145591930942, Int.ofNat 544827014, Int.negSucc 95774401075, Int.ofNat 51502087030, Int.ofNat 28149108113, Int.negSucc 33890402439,
    Int.ofNat 11899203857, Int.negSucc 1418184806, Int.negSucc 8672504785, Int.ofNat 4299360105, Int.negSucc 870827447, Int.ofNat 752499588, Int.ofNat 732563153, Int.ofNat 67723018,
    Int.ofNat 195317746, Int.ofNat 15144093, Int.ofNat 21606265, Int.ofNat 2616164, Int.ofNat 1318453, Int.ofNat 213756, Int.ofNat 45294, Int.ofNat 6278,
    Int.ofNat 298, Int.negSucc 541, Int.negSucc 76, Int.negSucc 89, Int.negSucc 5, Int.negSucc 6, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 22865305420388, Int.ofNat 53373430274534, Int.negSucc 75515570569186, Int.ofNat 113341547548287, Int.negSucc 165586864269788, Int.ofNat 231410916078417, Int.negSucc 304531884543567, Int.ofNat 375535597865897,
    Int.negSucc 425579318977471, Int.ofNat 431243659521455, Int.negSucc 363502153094118, Int.ofNat 203399341092966, Int.ofNat 40812693991518, Int.negSucc 306896259353752, Int.ofNat 483897356253396, Int.negSucc 465032612795699,
    Int.ofNat 228146672618567, Int.ofNat 121200991550353, Int.negSucc 393850413925082, Int.ofNat 414529694234882, Int.negSucc 150651379641384, Int.negSucc 211973511875241, Int.ofNat 363478541545258, Int.negSucc 163193903415193,
    Int.negSucc 160516805617041, Int.ofNat 247192206863153, Int.negSucc 44249214551294, Int.negSucc 145779330662919, Int.ofNat 100308110025768, Int.ofNat 47370123180060, Int.negSucc 75351849154929, Int.negSucc 4096117859681,
    Int.ofNat 41032965306787, Int.negSucc 4816072439639, Int.negSucc 19462241550572, Int.ofNat 2880299498448, Int.ofNat 8758652434286, Int.negSucc 276683937205, Int.negSucc 3821256029209, Int.negSucc 877365779902,
    Int.ofNat 1599600042973, Int.ofNat 1006809865039, Int.negSucc 644659154265, Int.negSucc 771384805296, Int.ofNat 278367546033, Int.ofNat 507060417317, Int.negSucc 162441939398, Int.negSucc 307960406498,
    Int.ofNat 132947554429, Int.ofNat 174288430731, Int.negSucc 126664254039, Int.negSucc 68711801467, Int.ofNat 96369829040, Int.negSucc 11110955841, Int.negSucc 29124453130, Int.ofNat 30568965743,
    Int.negSucc 12128061201, Int.negSucc 8818469973, Int.ofNat 5585334546, Int.negSucc 3195081499, Int.ofNat 1534986717, Int.ofNat 824223694, Int.ofNat 127809239, Int.ofNat 349947446,
    Int.ofNat 23310253, Int.ofNat 46970394, Int.ofNat 5144846, Int.ofNat 3280488, Int.ofNat 518472, Int.ofNat 129658, Int.ofNat 21680, Int.ofNat 1831,
    Int.negSucc 708, Int.negSucc 157, Int.negSucc 195, Int.negSucc 14, Int.negSucc 16, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 222451840919333, Int.negSucc 447152347210519, Int.ofNat 451865210306493, Int.negSucc 456684121799415, Int.ofNat 454814281686616, Int.negSucc 439162733378898, Int.ofNat 398225377413528, Int.negSucc 322537767406368,
    Int.ofNat 202413458288895, Int.negSucc 39033767135346, Int.negSucc 154977976277719, Int.ofNat 343107806127828, Int.negSucc 471050053173497, Int.ofNat 475521344480337, Int.negSucc 321944296779296, Int.ofNat 40462248522425,
    Int.ofNat 260783695948790, Int.negSucc 432929257555185, Int.ofNat 371117212939695, Int.negSucc 91214786748567, Int.negSucc 233601947576808, Int.ofNat 363478541545258, Int.negSucc 187039594046762, Int.negSucc 128919252883754,
    Int.ofNat 266335064833238, Int.negSucc 109123977543401, Int.negSucc 120604073913191, Int.ofNat 149197710522773, Int.ofNat 1144901187057, Int.negSucc 92915831894143, Int.ofNat 35238919818005, Int.ofNat 40913857285606,
    Int.negSucc 29817335462812, Int.negSucc 15858636388970, Int.ofNat 16972622201378, Int.ofNat 7079968384950, Int.negSucc 7831878364944, Int.negSucc 4080415483382, Int.ofNat 2987278839628, Int.ofNat 2597944386624,
    Int.negSucc 858365564688, Int.negSucc 1612058994996, Int.ofNat 93847342171, Int.ofNat 968183046245, Int.ofNat 91051113801, Int.negSucc 579946690021, Int.negSucc 75856690029, Int.ofNat 349576379865,
    Int.ofNat 17132780781, Int.negSucc 206978577124, Int.ofNat 43531833419, Int.ofNat 92382390635, Int.negSucc 72512521111, Int.ofNat 1777937490, Int.ofNat 44357966507, Int.negSucc 27400870976,
    Int.negSucc 2871084536, Int.ofNat 5107803100, Int.negSucc 6636450338, Int.ofNat 2857710878, Int.ofNat 535929370, Int.ofNat 268061440, Int.ofNat 571921198, Int.ofNat 32890022,
    Int.ofNat 95903401, Int.ofNat 9275269, Int.ofNat 7704931, Int.ofNat 1166106, Int.ofNat 345403, Int.ofNat 62559, Int.ofNat 6946, Int.negSucc 343,
    Int.negSucc 281, Int.negSucc 393, Int.negSucc 36, Int.negSucc 39, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 107623276872441, Int.ofNat 206527056566701, Int.negSucc 180365091047041, Int.ofNat 134968071002527, Int.negSucc 69219227956945, Int.negSucc 17580262723172, Int.ofNat 123092990689040, Int.negSucc 239873290811520,
    Int.ofNat 354056681767839, Int.negSucc 442379847196936, Int.ofNat 477209308084867, Int.negSucc 428744812698589, Int.ofNat 283570847637785, Int.negSucc 54563440840489, Int.negSucc 199766937394750, Int.ofNat 389635109872162,
    Int.negSucc 422766648238147, Int.ofNat 263985542950347, Int.ofNat 23800605949671, Int.negSucc 285671438994752, Int.ofNat 349511281481824, Int.negSucc 163193903415193, Int.negSucc 128919252883754, Int.ofNat 270468813774372,
    Int.negSucc 142371136555052, Int.negSucc 93314235233705, Int.ofNat 174330675350853, Int.negSucc 46576462062716, Int.negSucc 89923959016094, Int.ofNat 73234551106986, Int.ofNat 22789922910219, Int.negSucc 50265073220261,
    Int.ofNat 2001875905516, Int.ofNat 26377232669820, Int.negSucc 4619614932152, Int.negSucc 12711100857526, Int.ofNat 1938417848082, Int.ofNat 6156328454702, Int.ofNat 45162842899, Int.negSucc 3046703649003,
    Int.negSucc 715901816917, Int.ofNat 1517753376037, Int.ofNat 706896200670, Int.negSucc 772815433764, Int.negSucc 495697322100, Int.ofNat 425461046555, Int.ofNat 282112572286, Int.negSucc 264433420161,
    Int.negSucc 122140134190, Int.ofNat 186141066609, Int.ofNat 5054571775, Int.negSucc 118770150480, Int.ofNat 58037175787, Int.ofNat 37401322038, Int.negSucc 41012115839, Int.ofNat 11677345326,
    Int.ofNat 643203613, Int.negSucc 10271769054, Int.ofNat 4731851289, Int.negSucc 520634828, Int.ofNat 585448589, Int.ofNat 837204353, Int.ofNat 44361316, Int.ofNat 183719009,
    Int.ofNat 15192681, Int.ofNat 17118604, Int.ofNat 2441792, Int.ofNat 863926, Int.ofNat 161442, Int.ofNat 21744, Int.ofNat 1910, Int.negSucc 408,
    Int.negSucc 723, Int.negSucc 83, Int.negSucc 90, Int.negSucc 4, Int.negSucc 5, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def bx_LL_3_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 174573052799900, Int.ofNat 355121294839842, Int.negSucc 371063123681503, Int.ofNat 395434161891325, Int.negSucc 422338637236162, Int.ofNat 445473472392636, Int.negSucc 453897896925139, Int.ofNat 436342931852541,
    Int.negSucc 379792891319173, Int.ofNat 275689611230391, Int.negSucc 123617396931522, Int.negSucc 61772611170616, Int.ofNat 246130909554527, Int.negSucc 379614736731071, Int.ofNat 407810465105774, Int.negSucc 301470641437449,
    Int.ofNat 80162443498681, Int.ofNat 171249968698923, Int.negSucc 331222263990155, Int.ofNat 303066557316669, Int.negSucc 92752781660314, Int.negSucc 160516805617041, Int.ofNat 266335064833238, Int.negSucc 142371136555052,
    Int.negSucc 82290357132836, Int.ofNat 182241689410031, Int.negSucc 79259120723470, Int.negSucc 75908089123145, Int.ofNat 99561090576456, Int.negSucc 3522063469824, Int.negSucc 59444125499552, Int.ofNat 25490467572439,
    Int.ofNat 25269321895684, Int.negSucc 20473614851587, Int.negSucc 9469485773003, Int.ofNat 11389532783391, Int.ofNat 4222312584534, Int.negSucc 5257303729847, Int.negSucc 2582977433667, Int.ofNat 2149111382116,
    Int.ofNat 1766197224710, Int.negSucc 813904009520, Int.negSucc 1160511767958, Int.ofNat 324935348019, Int.ofNat 717422910332, Int.negSucc 182399410668, Int.negSucc 420803923387, Int.ofNat 151750587334,
    Int.ofNat 233033055692, Int.negSucc 147274939629, Int.negSucc 96727326442, Int.ofNat 116276506170, Int.negSucc 3436677497, Int.negSucc 41205717366, Int.ofNat 33401457908, Int.negSucc 9981373750,
    Int.negSucc 11885899371, Int.ofNat 6757608303, Int.negSucc 2769621248, Int.ofNat 1241316605, Int.ofNat 1056434390, Int.ofNat 64044928, Int.ofNat 329499215, Int.ofNat 22241156,
    Int.ofNat 36031380, Int.ofNat 4763415, Int.ofNat 2040422, Int.ofNat 383299, Int.ofNat 60547, Int.ofNat 9382, Int.negSucc 332, Int.negSucc 1197,
    Int.negSucc 178, Int.negSucc 194, Int.negSucc 12, Int.negSucc 13, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 162099173169259, Int.negSucc 319481377394167, Int.ofNat 303389313570757, Int.negSucc 275236037434742, Int.ofNat 231016635050919, Int.negSucc 169064709230266, Int.ofNat 86570828528660, Int.ofNat 14201014123220,
    Int.negSucc 127903280098609, Int.ofNat 240754804503466, Int.negSucc 332700025677552, Int.ofNat 377978765089156, Int.negSucc 352113403483125, Int.ofNat 243921892484889, Int.negSucc 65805631177113, Int.negSucc 134601724699185,
    Int.ofNat 286314266966412, Int.negSucc 316792867622128, Int.ofNat 199556057439999, Int.ofNat 15553170263992, Int.negSucc 206788754038629, Int.ofNat 247192206863153, Int.negSucc 109123977543401, Int.negSucc 93314235233705,
    Int.ofNat 182241689410031, Int.negSucc 90404248280714, Int.negSucc 63961427910540, Int.ofNat 112374836870552, Int.negSucc 27878794170391, Int.negSucc 58355972542123, Int.ofNat 45999947744031, Int.ofNat 15319531214760,
    Int.negSucc 32471185912504, Int.ofNat 1112645274411, Int.ofNat 17872018692538, Int.negSucc 3322439126643, Int.negSucc 9159473160743, Int.ofNat 1742086280733, Int.ofNat 4722898703087, Int.negSucc 370288474617,
    Int.negSucc 2493711051900, Int.negSucc 195442131865, Int.ofNat 1357661547835, Int.ofNat 275334154118, Int.negSucc 772425372293, Int.negSucc 181593264762, Int.ofNat 456451701679, Int.ofNat 69440781922,
    Int.negSucc 271652897672, Int.ofNat 24625777401, Int.ofNat 131559265759, Int.negSucc 74868668623, Int.negSucc 14646927383, Int.ofNat 54082741844, Int.negSucc 27134629787, Int.negSucc 8084410577,
    Int.ofNat 7817053065, Int.negSucc 6433336160, Int.ofNat 2449247828, Int.ofNat 1035726787, Int.ofNat 114539918, Int.ofNat 551197071, Int.ofNat 28179211, Int.ofNat 71921739,
    Int.ofNat 8638529, Int.ofNat 4568096, Int.ofNat 849022, Int.ofNat 154717, Int.ofNat 29471, Int.ofNat 569, Int.negSucc 1716, Int.negSucc 356,
    Int.negSucc 389, Int.negSucc 28, Int.negSucc 31, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 79931302705331, Int.negSucc 165104524354184, Int.ofNat 182003625811306, Int.negSucc 207671492440659, Int.ofNat 241232164041811, Int.negSucc 276755560218659, Int.ofNat 309709283714388, Int.negSucc 329636027530562,
    Int.ofNat 328187703619095, Int.negSucc 293190237600007, Int.ofNat 219442504532702, Int.negSucc 105893924365099, Int.negSucc 33154241704361, Int.ofNat 170977133088182, Int.negSucc 268124565580074, Int.ofNat 285395855468426,
    Int.negSucc 204511217318415, Int.ofNat 43664366454198, Int.ofNat 130369455296123, Int.negSucc 231597668313105, Int.ofNat 196796014088635, Int.negSucc 44249214551294, Int.negSucc 120604073913191, Int.ofNat 174330675350853,
    Int.negSucc 79259120723470, Int.negSucc 63961427910540, Int.ofNat 115720768845054, Int.negSucc 42498243067451, Int.negSucc 52877132113432, Int.ofNat 60166507146056, Int.ofNat 1952127631184, Int.negSucc 37792704731218,
    Int.ofNat 14170192254786, Int.ofNat 17665176515868, Int.negSucc 12730577244366, Int.negSucc 7918675683238, Int.ofNat 7739344117434, Int.ofNat 4122677259227, Int.negSucc 3972697667450, Int.negSucc 2476920512105,
    Int.ofNat 1875476188930, Int.ofNat 1534493917147, Int.negSucc 880287788205, Int.negSucc 913487279962, Int.ofNat 457805058695, Int.ofNat 500310074871, Int.negSucc 284372376276, Int.negSucc 235539093172,
    Int.ofNat 209691907504, Int.ofNat 58445551917, Int.negSucc 146474549454, Int.ofNat 44606803649, Int.ofNat 58559192920, Int.negSucc 47096143028, Int.ofNat 4620368823, Int.ofNat 5905754819,
    Int.negSucc 11148812577, Int.ofNat 4403307760, Int.ofNat 449802436, Int.ofNat 252033593, Int.ofNat 854547008, Int.ofNat 28651195, Int.ofNat 136243033, Int.ofNat 14486917,
    Int.ofNat 9721364, Int.ofNat 1767451, Int.ofNat 368687, Int.ofNat 77497, Int.ofNat 3875, Int.negSucc 1917, Int.negSucc 662, Int.negSucc 730,
    Int.negSucc 64, Int.negSucc 71, Int.negSucc 2, Int.negSucc 3, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 129000291226294, Int.ofNat 256185153022548, Int.negSucc 249981271553419, Int.ofNat 238077960562969, Int.negSucc 218029805506080, Int.ofNat 187016313067132, Int.negSucc 142577863156251, Int.ofNat 82835145197846,
    Int.negSucc 9454462824304, Int.negSucc 73397992857223, Int.ofNat 154270388733206, Int.negSucc 219068089652995, Int.ofNat 247773887665652, Int.negSucc 226018755266534, Int.ofNat 146686281814769, Int.negSucc 24338587712311,
    Int.negSucc 106499402681707, Int.ofNat 195377572847167, Int.negSucc 198044659446106, Int.ofNat 106452671769535, Int.ofNat 36764235851724, Int.negSucc 145779330662919, Int.ofNat 149197710522773, Int.negSucc 46576462062716,
    Int.negSucc 75908089123145, Int.ofNat 112374836870552, Int.negSucc 42498243067451, Int.negSucc 49978697385769, Int.ofNat 67452759599295, Int.negSucc 9198705184880, Int.negSucc 38898035882940, Int.ofNat 25566940253910,
    Int.ofNat 12588342600753, Int.negSucc 20081900391588, Int.negSucc 1692103577366, Int.ofNat 11883788170695, Int.negSucc 462940480073, Int.negSucc 6487997135673, Int.ofNat 207384438491, Int.ofNat 3528494096303,
    Int.ofNat 113708327114, Int.negSucc 1942999775903, Int.negSucc 157755383709, Int.ofNat 1084413549919, Int.ofNat 63000337381, Int.negSucc 610406893857, Int.ofNat 40536954523, Int.ofNat 342752938907,
    Int.negSucc 112411214916, Int.negSucc 164360505883, Int.ofNat 124363116660, Int.ofNat 29658337292, Int.negSucc 60498400722, Int.ofNat 27622186627, Int.negSucc 1615197490, Int.negSucc 15538932694,
    Int.ofNat 7119488359, Int.negSucc 1142739838, Int.ofNat 588331822, Int.ofNat 1214088802, Int.ofNat 17740879, Int.ofNat 245034721, Int.ofNat 22239352, Int.ofNat 19706447,
    Int.ofNat 3471246, Int.ofNat 827026, Int.ofNat 183283, Int.ofNat 13148, Int.negSucc 893, Int.negSucc 1140, Int.negSucc 1275, Int.negSucc 137,
    Int.negSucc 151, Int.negSucc 6, Int.negSucc 7, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23967177562754, Int.ofNat 51416869923411, Int.negSucc 62443472393011, Int.ofNat 79891701985388, Int.negSucc 103433956555087, Int.ofNat 130684928470413, Int.negSucc 159105971697401, Int.ofNat 183839945178378,
    Int.negSucc 199099137316764, Int.ofNat 197984317072525, Int.negSucc 173866756815883, Int.ofNat 123614663923631, Int.negSucc 48793239334824, Int.negSucc 38974048294422, Int.ofNat 120830043274500, Int.negSucc 170338376625231,
    Int.ofNat 166259803625704, Int.negSucc 101731041348081, Int.negSucc 3017896320323, Int.ofNat 102078130268021, Int.negSucc 143717189195178, Int.ofNat 100308110025768, Int.ofNat 1144901187057, Int.negSucc 89923959016094,
    Int.ofNat 99561090576456, Int.negSucc 27878794170391, Int.negSucc 52877132113432, Int.ofNat 67452759599295, Int.negSucc 13553568205433, Int.negSucc 38849750716714, Int.ofNat 33241208526096, Int.ofNat 7050270077160,
    Int.negSucc 24346017039853, Int.ofNat 5981175097406, Int.ofNat 12653940143329, Int.negSucc 6970464151040, Int.negSucc 6039494862341, Int.ofNat 4611833280882, Int.ofNat 3144282944743, Int.negSucc 2541773204597,
    Int.negSucc 1817782174809, Int.ofNat 1355725131971, Int.ofNat 1065906492680, Int.negSucc 774873222533, Int.negSucc 582198395439, Int.ofNat 486832045157, Int.ofNat 275091003824, Int.negSucc 323402935190,
    Int.negSucc 75559405190, Int.ofNat 188913040745, Int.negSucc 41704374139, Int.negSucc 53261058494, Int.ofNat 57501960844, Int.negSucc 17099039495, Int.negSucc 16960190837, Int.ofNat 10193691509,
    Int.negSucc 4207791022, Int.ofNat 1309602032, Int.ofNat 1546946803, Int.negSucc 9084295, Int.ofNat 418472672, Int.ofNat 30642323, Int.ofNat 38116204, Int.ofNat 6443443,
    Int.ofNat 1756608, Int.ofNat 401682, Int.ofNat 35738, Int.ofNat 3276, Int.negSucc 1798, Int.negSucc 2067, Int.negSucc 275, Int.negSucc 302,
    Int.negSucc 15, Int.negSucc 18, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 75446559246053, Int.negSucc 150070130467543, Int.ofNat 148666377314249, Int.negSucc 144499891616399, Int.ofNat 137522779889093, Int.negSucc 124746971729828, Int.ofNat 105478881480920, Int.negSucc 77137517279607,
    Int.ofNat 40050838805210, Int.ofNat 5102746478853, Int.negSucc 53964640083697, Int.ofNat 99300863935153, Int.negSucc 131599774176473, Int.ofNat 139323699584318, Int.negSucc 116042374846848, Int.ofNat 60463631609936,
    Int.ofNat 13563434053305, Int.negSucc 83432756475702, Int.ofNat 118991829734498, Int.negSucc 100893654572354, Int.ofNat 34286207512569, Int.ofNat 47370123180060, Int.negSucc 92915831894143, Int.ofNat 73234551106986,
    Int.negSucc 3522063469824, Int.negSucc 58355972542123, Int.ofNat 60166507146056, Int.negSucc 9198705184880, Int.negSucc 38849750716714, Int.ofNat 35982458555906, Int.ofNat 3941983524676, Int.negSucc 26447327999205,
    Int.ofNat 11652884493468, Int.ofNat 11312002672929, Int.negSucc 12358159429029, Int.negSucc 3070959833841, Int.ofNat 8545513078088, Int.ofNat 461888772390, Int.negSucc 5063694024494, Int.negSucc 34014194657,
    Int.ofNat 2841957162712, Int.ofNat 26348582382, Int.negSucc 1578154286712, Int.ofNat 11228971608, Int.ofNat 865903689548, Int.negSucc 76982378759, Int.negSucc 452649555253, Int.ofNat 133854822898,
    Int.ofNat 186439771046, Int.negSucc 145014773854, Int.negSucc 11254378913, Int.ofNat 84124560421, Int.negSucc 41026544338, Int.negSucc 11716308600, Int.ofNat 12536588956, Int.negSucc 9046801879,
    Int.ofNat 2677443620, Int.ofNat 1684148918, Int.negSucc 48275370, Int.ofNat 678541757, Int.ofNat 36279968, Int.ofNat 70444866, Int.ofNat 11310826, Int.ofNat 3546627,
    Int.ofNat 827976, Int.ofNat 85728, Int.ofNat 14262, Int.negSucc 2537, Int.negSucc 3093, Int.negSucc 522, Int.negSucc 569, Int.negSucc 34,
    Int.negSucc 41, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5466338068457, Int.negSucc 13158624234468, Int.ofNat 18324990948576, Int.negSucc 27829739791112, Int.ofNat 39774712622556, Int.negSucc 55169682296992, Int.ofNat 71006391478665, Int.negSucc 87219088763846,
    Int.ofNat 99021818807656, Int.negSucc 104954448236177, Int.ofNat 99307783807386, Int.negSucc 81059780502777, Int.ofNat 47928613483989, Int.negSucc 4269080559107, Int.negSucc 42522954672433, Int.ofNat 80232853915067,
    Int.negSucc 94552399779516, Int.ofNat 78117398343365, Int.negSucc 31149343253819, Int.negSucc 27209398386501, Int.ofNat 71265288545824, Int.negSucc 75351849154929, Int.ofNat 35238919818005, Int.ofNat 22789922910219,
    Int.negSucc 59444125499552, Int.ofNat 45999947744031, Int.ofNat 1952127631184, Int.negSucc 38898035882940, Int.ofNat 33241208526096, Int.ofNat 3941983524676, Int.negSucc 27107585143844, Int.ofNat 14263693564095,
    Int.ofNat 9873376381769, Int.negSucc 15119439258728, Int.ofNat 386119181671, Int.ofNat 10349721640571, Int.negSucc 3193589040654, Int.negSucc 6054842556276, Int.ofNat 2765830680417, Int.ofNat 3336787934607,
    Int.negSucc 1774019161455, Int.negSucc 1770695161524, Int.ofNat 1055466761431, Int.ofNat 873444947502, Int.negSucc 640337694546, Int.negSucc 362902268159, Int.ofNat 408010109217, Int.ofNat 70928776781,
    Int.negSucc 244043119895, Int.ofNat 71910380564, Int.ofNat 91196439740, Int.negSucc 70190329030, Int.ofNat 4052245428, Int.ofNat 12209090043, Int.negSucc 15526566857, Int.ofNat 4995233060,
    Int.ofNat 1349308497, Int.negSucc 77167278, Int.ofNat 1044143223, Int.ofNat 32476803, Int.ofNat 124559175, Int.ofNat 18771747, Int.ofNat 6825091, Int.ofNat 1618004,
    Int.ofNat 188388, Int.ofNat 38640, Int.negSucc 3045, Int.negSucc 4235, Int.negSucc 938, Int.negSucc 1006, Int.negSucc 73, Int.negSucc 87,
    Int.negSucc 2, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 36008841356368, Int.ofNat 71699313882329, Int.negSucc 71400356035400, Int.ofNat 69997325123396, Int.negSucc 67526788905011, Int.ofNat 62643101406828, Int.negSucc 54768150853350, Int.ofNat 42928599844639,
    Int.negSucc 26456759216030, Int.ofNat 6055963144620, Int.ofNat 17719363116502, Int.negSucc 40824146037747, Int.ofNat 60376975682703, Int.negSucc 69410688468965, Int.ofNat 65033199026381, Int.negSucc 43595258604229,
    Int.ofNat 9596954856365, Int.ofNat 28454990334349, Int.negSucc 56552831481947, Int.ofNat 60813658795505, Int.negSucc 37927468640073, Int.negSucc 4096117859681, Int.ofNat 40913857285606, Int.negSucc 50265073220261,
    Int.ofNat 25490467572439, Int.ofNat 15319531214760, Int.negSucc 37792704731218, Int.ofNat 25566940253910, Int.ofNat 7050270077160, Int.negSucc 26447327999205, Int.ofNat 14263693564095, Int.ofNat 9340699283646,
    Int.negSucc 15893802527928, Int.ofNat 2687223400113, Int.ofNat 10114629599764, Int.negSucc 6139281167263, Int.negSucc 5124957085951, Int.ofNat 5293850708394, Int.ofNat 2350751099888, Int.negSucc 3526206380712,
    Int.negSucc 988655159386, Int.ofNat 2096704135714, Int.ofNat 310517219735, Int.negSucc 1171890416283, Int.ofNat 22939678869, Int.ofNat 621916157082, Int.negSucc 169716265074, Int.negSucc 282349365897,
    Int.ofNat 187053273410, Int.ofNat 60233936126, Int.negSucc 96514804670, Int.ofNat 32863269649, Int.ofNat 6511582050, Int.negSucc 22798655177, Int.ofNat 8528890632, Int.ofNat 158221041,
    Int.negSucc 39913703, Int.ofNat 1523535615, Int.ofNat 8437085, Int.ofNat 210956648, Int.ofNat 29427440, Int.ofNat 12542858, Int.ofNat 3010628, Int.ofNat 386292,
    Int.ofNat 87649, Int.negSucc 2626, Int.negSucc 5226, Int.negSucc 1594, Int.negSucc 1669, Int.negSucc 146, Int.negSucc 175, Int.negSucc 4,
    Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 2460871129318, Int.ofNat 5978502762951, Int.negSucc 8055834814883, Int.ofNat 12197120556243, Int.negSucc 17220521180846, Int.ofNat 23933873623305, Int.negSucc 30851866592641, Int.ofNat 38159931344284,
    Int.negSucc 43859648404918, Int.ofNat 47207750909213, Int.negSucc 46020554657954, Int.ofNat 39157127638332, Int.negSucc 25919954463323, Int.ofNat 6834221260433, Int.ofNat 14639782885197, Int.negSucc 34335384036299,
    Int.ofNat 45044957538980, Int.negSucc 42508682626498, Int.ofNat 24579474651503, Int.ofNat 3179351513398, Int.negSucc 29344865269714, Int.ofNat 41032965306787, Int.negSucc 29817335462812, Int.ofNat 2001875905516,
    Int.ofNat 25269321895684, Int.negSucc 32471185912504, Int.ofNat 14170192254786, Int.ofNat 12588342600753, Int.negSucc 24346017039853, Int.ofNat 11652884493468, Int.ofNat 9873376381769, Int.negSucc 15893802527928,
    Int.ofNat 3427821619596, Int.ofNat 9312724255165, Int.negSucc 7661576159172, Int.negSucc 3148197995348, Int.ofNat 6651607852273, Int.ofNat 208588626453, Int.negSucc 4429479050170, Int.ofNat 682388087491,
    Int.ofNat 2583736488775, Int.negSucc 788394094383, Int.negSucc 1357067312661, Int.ofNat 666121604087, Int.ofNat 623480573052, Int.negSucc 495620807321, Int.negSucc 201386221486, Int.ofNat 306244855356,
    Int.negSucc 22791404005, Int.negSucc 107489832099, Int.ofNat 74226626524, Int.negSucc 7566446905, Int.negSucc 29130825141, Int.ofNat 13389025251, Int.negSucc 2347619398, Int.ofNat 165543343,
    Int.ofNat 2105107637, Int.negSucc 50871235, Int.ofNat 342592395, Int.ofNat 43505633, Int.ofNat 22045384, Int.ofNat 5346809, Int.ofNat 746808, Int.ofNat 179713,
    Int.ofNat 6, Int.negSucc 5653, Int.negSucc 2561, Int.negSucc 2589, Int.negSucc 278, Int.negSucc 335, Int.negSucc 10, Int.negSucc 13,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 14210542795208, Int.negSucc 28591647917559, Int.ofNat 28097528657271, Int.negSucc 27759329446875, Int.ofNat 26367235631491, Int.negSucc 24597509228660, Int.ofNat 21104156991868, Int.negSucc 16535545582913,
    Int.ofNat 9734519043686, Int.negSucc 1627259088395, Int.negSucc 8042631350317, Int.ofNat 17650327255724, Int.negSucc 25817441325026, Int.ofNat 30428665004315, Int.negSucc 29068755937580, Int.ofNat 21269113990509,
    Int.negSucc 6749642324032, Int.negSucc 10068271571491, Int.ofNat 24670340322313, Int.negSucc 30006282124440, Int.ofNat 22638313429349, Int.negSucc 4816072439639, Int.negSucc 15858636388970, Int.ofNat 26377232669820,
    Int.negSucc 20473614851587, Int.ofNat 1112645274411, Int.ofNat 17665176515868, Int.negSucc 20081900391588, Int.ofNat 5981175097406, Int.ofNat 11312002672929, Int.negSucc 15119439258728, Int.ofNat 2687223400113,
    Int.ofNat 9312724255165, Int.negSucc 8066132021722, Int.negSucc 1613297224248, Int.ofNat 6947058500344, Int.negSucc 2141146755460, Int.negSucc 4289792018043, Int.ofNat 2749740119709, Int.ofNat 2228226882012,
    Int.negSucc 2165280904886, Int.negSucc 979045172724, Int.ofNat 1418719656665, Int.ofNat 302005684713, Int.negSucc 821963893063, Int.ofNat 35344214299, Int.ofNat 388103326353, Int.negSucc 160752894420,
    Int.negSucc 88769851559, Int.ofNat 123592649942, Int.negSucc 32563838146, Int.negSucc 31988464729, Int.ofNat 19407257223, Int.negSucc 6627663030, Int.ofNat 692753205, Int.ofNat 2748898589,
    Int.negSucc 163579177, Int.ofNat 534053374, Int.ofNat 60507082, Int.ofNat 37100641, Int.ofNat 9076067, Int.ofNat 1369835, Int.ofNat 343739, Int.ofNat 6964,
    Int.negSucc 5033, Int.negSucc 3890, Int.negSucc 3740, Int.negSucc 504, Int.negSucc 608, Int.negSucc 21, Int.negSucc 28, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2287516252665, Int.negSucc 4698876030845, Int.ofNat 5677419951411, Int.negSucc 6836102727335, Int.ofNat 8864495619421, Int.negSucc 10802445398207, Int.ofNat 13488933458968, Int.negSucc 15439790411429,
    Int.ofNat 17637033384967, Int.negSucc 17975133868800, Int.ofNat 17595480277643, Int.negSucc 14167302285794, Int.ofNat 9220474345300, Int.negSucc 1419115832973, Int.negSucc 6950587361630, Int.ofNat 14766665913506,
    Int.negSucc 19588400182645, Int.ofNat 18483048392879, Int.negSucc 11973544695570, Int.negSucc 349958353328, Int.ofNat 12218980710206, Int.negSucc 19462241550572, Int.ofNat 16972622201378, Int.negSucc 4619614932152,
    Int.negSucc 9469485773003, Int.ofNat 17872018692538, Int.negSucc 12730577244366, Int.negSucc 1692103577366, Int.ofNat 12653940143329, Int.negSucc 12358159429029, Int.ofNat 386119181671, Int.ofNat 10114629599764,
    Int.negSucc 7661576159172, Int.negSucc 1613297224248, Int.ofNat 6910049935774, Int.negSucc 3645884696205, Int.negSucc 3648838456248, Int.ofNat 4570730974578, Int.ofNat 1230905784088, Int.negSucc 3476475856397,
    Int.negSucc 62262956382, Int.ofNat 2096289284427, Int.negSucc 350527353245, Int.negSucc 1053472748030, Int.ofNat 423484470242, Int.ofNat 391761820251, Int.negSucc 342064582089, Int.negSucc 28580992965,
    Int.ofNat 172696157744, Int.negSucc 69636802657, Int.negSucc 28456909158, Int.ofNat 26061908922, Int.negSucc 13036470217, Int.ofNat 1736598221, Int.ofNat 3382501591, Int.negSucc 348256085,
    Int.ofNat 799930992, Int.ofNat 78862914, Int.ofNat 59843427, Int.ofNat 14739134, Int.ofNat 2393440, Int.ofNat 622763, Int.ofNat 21409, Int.negSucc 2977,
    Int.negSucc 5590, Int.negSucc 4997, Int.negSucc 868, Int.negSucc 1046, Int.negSucc 44, Int.negSucc 57, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4227981984129, Int.ofNat 8889525249162, Int.negSucc 8235325183058, Int.ofNat 8360861457242, Int.negSucc 7346677070913, Int.ofNat 6848668080254, Int.negSucc 5174131416390, Int.ofNat 3612368343368,
    Int.negSucc 1040690650141, Int.negSucc 1784237493840, Int.ofNat 4903996031904, Int.negSucc 8236054716972, Int.ofNat 10302420291299, Int.negSucc 11864880998428, Int.ofNat 10239571161014, Int.negSucc 7376595070456,
    Int.ofNat 1147670444634, Int.ofNat 5161439402657, Int.negSucc 10903116864968, Int.ofNat 13285605443792, Int.negSucc 9852568005964, Int.ofNat 2880299498448, Int.ofNat 7079968384950, Int.negSucc 12711100857526,
    Int.ofNat 11389532783391, Int.negSucc 3322439126643, Int.negSucc 7918675683238, Int.ofNat 11883788170695, Int.negSucc 6970464151040, Int.negSucc 3070959833841, Int.ofNat 10349721640571, Int.negSucc 6139281167263,
    Int.negSucc 3148197995348, Int.ofNat 6947058500344, Int.negSucc 3645884696205, Int.negSucc 3310147366192, Int.ofNat 5618990266946, Int.ofNat 194297283887, Int.negSucc 4450392308005, Int.ofNat 1100849005704,
    Int.ofNat 2571569464814, Int.negSucc 1218093696952, Int.negSucc 1131087702942, Int.ofNat 914015033518, Int.ofNat 294808273336, Int.negSucc 543070625240, Int.ofNat 77415160062, Int.ofNat 211627215246,
    Int.negSucc 117851050091, Int.negSucc 15982947500, Int.ofNat 32511285727, Int.negSucc 21708172101, Int.ofNat 3502246380, Int.ofNat 3905262280, Int.negSucc 619932839, Int.ofNat 1152400401,
    Int.ofNat 95743073, Int.ofNat 92597633, Int.ofNat 22917280, Int.ofNat 3993870, Int.ofNat 1076791, Int.ofNat 47719, Int.ofNat 591, Int.negSucc 7607,
    Int.negSucc 6106, Int.negSucc 1420, Int.negSucc 1705, Int.negSucc 86, Int.negSucc 113, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1643742496023, Int.ofNat 3023481451152, Int.negSucc 3574196407179, Int.ofNat 3531458581025, Int.negSucc 4367196429219, Int.ofNat 4405374183451, Int.negSucc 5389481672868, Int.ofNat 5227413419817,
    Int.negSucc 5973117152820, Int.ofNat 5143092116933, Int.negSucc 4985880003320, Int.ofNat 3009502175915, Int.negSucc 1363602308946, Int.negSucc 1588325029893, Int.ofNat 4270127458300, Int.negSucc 6447769091379,
    Int.ofNat 7838550227290, Int.negSucc 6327396068067, Int.ofNat 3823444828858, Int.ofNat 1585263229046, Int.negSucc 5990304694146, Int.ofNat 8758652434286, Int.negSucc 7831878364944, Int.ofNat 1938417848082,
    Int.ofNat 4222312584534, Int.negSucc 9159473160743, Int.ofNat 7739344117434, Int.negSucc 462940480073, Int.negSucc 6039494862341, Int.ofNat 8545513078088, Int.negSucc 3193589040654, Int.negSucc 5124957085951,
    Int.ofNat 6651607852273, Int.negSucc 2141146755460, Int.negSucc 3648838456248, Int.ofNat 5618990266946, Int.negSucc 241739490892, Int.negSucc 4954360650376, Int.ofNat 2065887633130, Int.ofNat 2825284708953,
    Int.negSucc 2091337821207, Int.negSucc 1064515614877, Int.ofNat 1426229922146, Int.ofNat 107140255917, Int.negSucc 735560940133, Int.ofNat 222678287705, Int.ofNat 232162035671, Int.negSucc 173992000527,
    Int.ofNat 6730414074, Int.ofNat 37764865784, Int.negSucc 32464566379, Int.ofNat 6153744664, Int.ofNat 4203341386, Int.negSucc 985595603, Int.ofNat 1598239262, Int.ofNat 107174040,
    Int.ofNat 137554263, Int.ofNat 34145322, Int.ofNat 6375638, Int.ofNat 1782911, Int.ofNat 91519, Int.ofNat 5271, Int.negSucc 9823, Int.negSucc 6698,
    Int.negSucc 2206, Int.negSucc 2627, Int.negSucc 160, Int.negSucc 215, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 512223089344, Int.negSucc 1432085695582, Int.ofNat 908263154652, Int.negSucc 1155138807247, Int.ofNat 518563350921, Int.negSucc 511785674014, Int.negSucc 241895998192, Int.ofNat 610814446470,
    Int.negSucc 1420136513121, Int.ofNat 2164711104163, Int.negSucc 2776927755759, Int.ofNat 3618672282795, Int.negSucc 3491061326127, Int.ofNat 3736216818564, Int.negSucc 2256142139950, Int.ofNat 1187619575118,
    Int.ofNat 1418509747086, Int.negSucc 3341136735198, Int.ofNat 4922201729260, Int.negSucc 5308867336637, Int.ofNat 3059532563466, Int.negSucc 276683937205, Int.negSucc 4080415483382, Int.ofNat 6156328454702,
    Int.negSucc 5257303729847, Int.ofNat 1742086280733, Int.ofNat 4122677259227, Int.negSucc 6487997135673, Int.ofNat 4611833280882, Int.ofNat 461888772390, Int.negSucc 6054842556276, Int.ofNat 5293850708394,
    Int.ofNat 208588626453, Int.negSucc 4289792018043, Int.ofNat 4570730974578, Int.ofNat 194297283887, Int.negSucc 4954360650376, Int.ofNat 2439556107261, Int.ofNat 2919798032412, Int.negSucc 2736589875222,
    Int.negSucc 929250826634, Int.ofNat 1870502370382, Int.negSucc 126811242261, Int.negSucc 895856386065, Int.ofNat 389339390253, Int.ofNat 231107755404, Int.negSucc 233022456815, Int.ofNat 38956185937,
    Int.ofNat 40966599642, Int.negSucc 44779259670, Int.ofNat 9751278521, Int.ofNat 4175056908, Int.negSucc 1440373805, Int.ofNat 2135758951, Int.ofNat 108580256, Int.ofNat 196315674,
    Int.ofNat 48796040, Int.ofNat 9747976, Int.ofNat 2830266, Int.ofNat 159492, Int.ofNat 10206, Int.negSucc 12089, Int.negSucc 6359, Int.negSucc 3254,
    Int.negSucc 3816, Int.negSucc 287, Int.negSucc 389, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 764041623896, Int.negSucc 1275290438172, Int.ofNat 1549321027013, Int.negSucc 1274838998321, Int.ofNat 1583820053190, Int.negSucc 1222024999991, Int.ofNat 1533219070120, Int.negSucc 1000429301951,
    Int.ofNat 1213654889008, Int.negSucc 434827436135, Int.ofNat 393776357617, Int.ofNat 607416530134, Int.negSucc 1001173323658, Int.ofNat 1926444961532, Int.negSucc 2465450970804, Int.ofNat 2616372229979,
    Int.negSucc 2634198740318, Int.ofNat 1298286481370, Int.negSucc 221334740766, Int.negSucc 2042039883289, Int.ofNat 3319234594802, Int.negSucc 3821256029209, Int.ofNat 2987278839628, Int.ofNat 45162842899,
    Int.negSucc 2582977433667, Int.ofNat 4722898703087, Int.negSucc 3972697667450, Int.ofNat 207384438491, Int.ofNat 3144282944743, Int.negSucc 5063694024494, Int.ofNat 2765830680417, Int.ofNat 2350751099888,
    Int.negSucc 4429479050170, Int.ofNat 2749740119709, Int.ofNat 1230905784088, Int.negSucc 4450392308005, Int.ofNat 2065887633130, Int.ofNat 2919798032412, Int.negSucc 2974043981393, Int.negSucc 826377029115,
    Int.ofNat 2170222505977, Int.negSucc 340362819224, Int.negSucc 1010800410914, Int.ofNat 551269869941, Int.ofNat 212113451556, Int.negSucc 289041453217, Int.ofNat 77605338492, Int.ofNat 41701512003,
    Int.negSucc 57815658582, Int.ofNat 14194113101, Int.ofNat 3761627889, Int.negSucc 1965689376, Int.ofNat 2752302454, Int.ofNat 95749684, Int.ofNat 269361461, Int.ofNat 66955567,
    Int.ofNat 14286319, Int.ofNat 4307890, Int.ofNat 258847, Int.ofNat 14399, Int.negSucc 14289, Int.negSucc 4776, Int.negSucc 4551, Int.negSucc 5205,
    Int.negSucc 491, Int.negSucc 676, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 440004037446, Int.negSucc 625050085207, Int.ofNat 916840511820, Int.negSucc 718151142336, Int.ofNat 1020296335057, Int.negSucc 896353145351, Int.ofNat 1161543422730, Int.negSucc 1123962536704,
    Int.ofNat 1266472349503, Int.negSucc 1296998250602, Int.ofNat 1183599316064, Int.negSucc 1200244797973, Int.ofNat 685862039967, Int.negSucc 543979380786, Int.negSucc 383482411310, Int.ofNat 760125225683,
    Int.negSucc 1711943905859, Int.ofNat 2052323969682, Int.negSucc 2129598373908, Int.ofNat 1772271334500, Int.negSucc 320978113782, Int.negSucc 877365779902, Int.ofNat 2597944386624, Int.negSucc 3046703649003,
    Int.ofNat 2149111382116, Int.negSucc 370288474617, Int.negSucc 2476920512105, Int.ofNat 3528494096303, Int.negSucc 2541773204597, Int.negSucc 34014194657, Int.ofNat 3336787934607, Int.negSucc 3526206380712,
    Int.ofNat 682388087491, Int.ofNat 2228226882012, Int.negSucc 3476475856397, Int.ofNat 1100849005704, Int.ofNat 2825284708953, Int.negSucc 2736589875222, Int.negSucc 826377029115, Int.ofNat 2275772343241,
    Int.negSucc 467537327237, Int.negSucc 1077762772102, Int.ofNat 679904047936, Int.ofNat 184858190072, Int.negSucc 336384025202, Int.ofNat 117523126594, Int.ofNat 40199992714, Int.negSucc 70533130845,
    Int.ofNat 19189908845, Int.ofNat 2974554328, Int.negSucc 2530171361, Int.ofNat 3423010506, Int.ofNat 66062431, Int.ofNat 355537107, Int.ofNat 88317730, Int.ofNat 20081940,
    Int.ofNat 6285116, Int.ofNat 396328, Int.ofNat 17289, Int.negSucc 16425, Int.negSucc 1938, Int.negSucc 6022, Int.negSucc 6622, Int.negSucc 805,
    Int.negSucc 1127, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 150656000535, Int.ofNat 161174602042, Int.negSucc 266149587009, Int.ofNat 70086703754, Int.negSucc 153649476205, Int.negSucc 120297716139, Int.ofNat 53758026327, Int.negSucc 415825281357,
    Int.ofNat 370105783755, Int.negSucc 793943914373, Int.ofNat 771114822867, Int.negSucc 1157288357844, Int.ofNat 1131689282199, Int.negSucc 1281588392301, Int.ofNat 1167411861506, Int.negSucc 837627655847,
    Int.ofNat 515535698178, Int.ofNat 340137995844, Int.negSucc 828115450327, Int.ofNat 1670391176970, Int.negSucc 1847557778282, Int.ofNat 1599600042973, Int.negSucc 858365564688, Int.negSucc 715901816917,
    Int.ofNat 1766197224710, Int.negSucc 2493711051900, Int.ofNat 1875476188930, Int.ofNat 113708327114, Int.negSucc 1817782174809, Int.ofNat 2841957162712, Int.negSucc 1774019161455, Int.negSucc 988655159386,
    Int.ofNat 2583736488775, Int.negSucc 2165280904886, Int.negSucc 62262956382, Int.ofNat 2571569464814, Int.negSucc 2091337821207, Int.negSucc 929250826634, Int.ofNat 2170222505977, Int.negSucc 467537327237,
    Int.negSucc 1099474231482, Int.ofNat 751105805941, Int.ofNat 161633339676, Int.negSucc 370479777788, Int.ofNat 152430099837, Int.ofNat 37331362310, Int.negSucc 81833662380, Int.ofNat 24267612621,
    Int.ofNat 1909335621, Int.negSucc 3093297675, Int.ofNat 4111423708, Int.ofNat 19665877, Int.ofNat 451697405, Int.ofNat 112126224, Int.ofNat 27088285, Int.ofNat 8786987,
    Int.ofNat 576696, Int.ofNat 19377, Int.negSucc 18694, Int.ofNat 1689, Int.negSucc 7527, Int.negSucc 7771, Int.negSucc 1269, Int.negSucc 1804,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 454062393831, Int.ofNat 781446477237, Int.negSucc 904917453940, Int.ofNat 781850335051, Int.negSucc 883547863881, Int.ofNat 762906874913, Int.negSucc 808640345392, Int.ofNat 683738934308,
    Int.negSucc 624120815572, Int.ofNat 485264145453, Int.negSucc 269778457822, Int.ofNat 110935054142, Int.ofNat 271528591777, Int.negSucc 434063752151, Int.ofNat 884976835701, Int.negSucc 978211209856,
    Int.ofNat 1232470223372, Int.negSucc 1109208144450, Int.ofNat 826519806370, Int.negSucc 373923040142, Int.negSucc 462560381776, Int.ofNat 1006809865039, Int.negSucc 1612058994996, Int.ofNat 1517753376037,
    Int.negSucc 813904009520, Int.negSucc 195442131865, Int.ofNat 1534493917147, Int.negSucc 1942999775903, Int.ofNat 1355725131971, Int.ofNat 26348582382, Int.negSucc 1770695161524, Int.ofNat 2096704135714,
    Int.negSucc 788394094383, Int.negSucc 979045172724, Int.ofNat 2096289284427, Int.negSucc 1218093696952, Int.negSucc 1064515614877, Int.ofNat 1870502370382, Int.negSucc 340362819224, Int.negSucc 1077762772102,
    Int.ofNat 751105805941, Int.ofNat 152586077808, Int.negSucc 388272698472, Int.ofNat 176297036734, Int.ofNat 34353374887, Int.negSucc 90711328711, Int.ofNat 28840210377, Int.ofNat 737505751,
    Int.negSucc 3610849735, Int.ofNat 4772177256, Int.negSucc 39800519, Int.ofNat 552636935, Int.ofNat 137185775, Int.ofNat 35077394, Int.ofNat 11770146, Int.ofNat 800784,
    Int.ofNat 22538, Int.negSucc 21490, Int.ofNat 5091, Int.negSucc 8854, Int.negSucc 8245, Int.negSucc 1919, Int.negSucc 2772, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 113612301154, Int.ofNat 292675284699, Int.negSucc 257870501835, Int.ofNat 362137767888, Int.negSucc 347819942612, Int.ofNat 493943935469, Int.negSucc 487222901139, Int.ofNat 664931964730,
    Int.negSucc 647077509127, Int.ofNat 820282382046, Int.negSucc 763634451508, Int.ofNat 860310645207, Int.negSucc 730389972637, Int.ofNat 653132992381, Int.negSucc 426162836057, Int.ofNat 112187603786,
    Int.ofNat 179856053281, Int.negSucc 638918892217, Int.ofNat 846700620596, Int.negSucc 1111308176399, Int.ofNat 982944677339, Int.negSucc 644659154265, Int.ofNat 93847342171, Int.ofNat 706896200670,
    Int.negSucc 1160511767958, Int.ofNat 1357661547835, Int.negSucc 880287788205, Int.negSucc 157755383709, Int.ofNat 1065906492680, Int.negSucc 1578154286712, Int.ofNat 1055466761431, Int.ofNat 310517219735,
    Int.negSucc 1357067312661, Int.ofNat 1418719656665, Int.negSucc 350527353245, Int.negSucc 1131087702942, Int.ofNat 1426229922146, Int.negSucc 126811242261, Int.negSucc 1010800410914, Int.ofNat 679904047936,
    Int.ofNat 161633339676, Int.negSucc 388272698472, Int.ofNat 184779751960, Int.ofNat 32489268903, Int.negSucc 96373149781, Int.ofNat 32308256867, Int.negSucc 324918620, Int.negSucc 4040758966,
    Int.ofNat 5355617531, Int.negSucc 105276902, Int.ofNat 651400645, Int.ofNat 161948977, Int.ofNat 43621613, Int.ofNat 15106587, Int.ofNat 1063452, Int.ofNat 29678,
    Int.negSucc 25326, Int.ofNat 6828, Int.negSucc 9762, Int.negSucc 7578, Int.negSucc 2787, Int.negSucc 4092, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 284539725346, Int.negSucc 505681302905, Int.ofNat 553794693025, Int.negSucc 477441835837, Int.ofNat 500416895718, Int.negSucc 408077976707, Int.ofNat 388275859433, Int.negSucc 275388713618,
    Int.ofNat 191468875335, Int.negSucc 58668252327, Int.negSucc 101659752543, Int.ofNat 237868518922, Int.negSucc 453593193113, Int.ofNat 548823919877, Int.negSucc 737859330084, Int.ofNat 718641680293,
    Int.negSucc 739184328639, Int.ofNat 538290198326, Int.negSucc 275721856719, Int.negSucc 72751967341, Int.ofNat 517402564703, Int.negSucc 771384805296, Int.ofNat 968183046245, Int.negSucc 772815433764,
    Int.ofNat 324935348019, Int.ofNat 275334154118, Int.negSucc 913487279962, Int.ofNat 1084413549919, Int.negSucc 774873222533, Int.ofNat 11228971608, Int.ofNat 873444947502, Int.negSucc 1171890416283,
    Int.ofNat 666121604087, Int.ofNat 302005684713, Int.negSucc 1053472748030, Int.ofNat 914015033518, Int.ofNat 107140255917, Int.negSucc 895856386065, Int.ofNat 551269869941, Int.ofNat 184858190072,
    Int.negSucc 370479777788, Int.ofNat 176297036734, Int.ofNat 32489268903, Int.negSucc 98317425432, Int.ofNat 34180590671, Int.negSucc 1066312960, Int.negSucc 4348021470, Int.ofNat 5813729547,
    Int.negSucc 167302930, Int.ofNat 739991353, Int.ofNat 184669219, Int.ofNat 52113026, Int.ofNat 18582306, Int.ofNat 1352059, Int.ofNat 43662, Int.negSucc 30645,
    Int.ofNat 5400, Int.negSucc 10022, Int.negSucc 5341, Int.negSucc 3890, Int.negSucc 5805, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 165901193025, Int.negSucc 364569295052, Int.ofNat 349278040120, Int.negSucc 402943993500, Int.ofNat 397841543031, Int.negSucc 470468976588, Int.ofNat 463716817664, Int.negSucc 544025223299,
    Int.ofNat 517794970312, Int.negSucc 580221062261, Int.ofNat 511473664867, Int.negSucc 515429167930, Int.ofNat 383866880783, Int.negSucc 287131922213, Int.ofNat 95420285221, Int.ofNat 108389274595,
    Int.negSucc 304838554504, Int.ofNat 533368536756, Int.negSucc 613011219610, Int.ofNat 683657619452, Int.negSucc 519115924263, Int.ofNat 278367546033, Int.ofNat 91051113801, Int.negSucc 495697322100,
    Int.ofNat 717422910332, Int.negSucc 772425372293, Int.ofNat 457805058695, Int.ofNat 63000337381, Int.negSucc 582198395439, Int.ofNat 865903689548, Int.negSucc 640337694546, Int.ofNat 22939678869,
    Int.ofNat 623480573052, Int.negSucc 821963893063, Int.ofNat 423484470242, Int.ofNat 294808273336, Int.negSucc 735560940133, Int.ofNat 389339390253, Int.ofNat 212113451556, Int.negSucc 336384025202,
    Int.ofNat 152430099837, Int.ofNat 34353374887, Int.negSucc 96373149781, Int.ofNat 34180590671, Int.negSucc 1332289865, Int.negSucc 4507972512, Int.ofNat 6106425462, Int.negSucc 215846258,
    Int.ofNat 810393733, Int.ofNat 203596616, Int.ofNat 59825283, Int.ofNat 21914913, Int.ofNat 1646197, Int.ofNat 65800, Int.negSucc 37590, Int.negSucc 235,
    Int.negSucc 9489, Int.negSucc 1274, Int.negSucc 5216, Int.negSucc 7916, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 152594968273, Int.ofNat 263247476176, Int.negSucc 290448672822, Int.ofNat 234822873518, Int.negSucc 242357918252, Int.ofNat 171624440066, Int.negSucc 151136616449, Int.ofNat 64531103022,
    Int.negSucc 7608238954, Int.negSucc 89572412282, Int.ofNat 183424582513, Int.negSucc 272558617411, Int.ofNat 383496707849, Int.negSucc 427456865100, Int.ofNat 505207288456, Int.negSucc 455450916236,
    Int.ofNat 429508642303, Int.negSucc 259333170182, Int.ofNat 91651456539, Int.ofNat 144689769250, Int.negSucc 374235596820, Int.ofNat 507060417317, Int.negSucc 579946690021, Int.ofNat 425461046555,
    Int.negSucc 182399410668, Int.negSucc 181593264762, Int.ofNat 500310074871, Int.negSucc 610406893857, Int.ofNat 486832045157, Int.negSucc 76982378759, Int.negSucc 362902268159, Int.ofNat 621916157082,
    Int.negSucc 495620807321, Int.ofNat 35344214299, Int.ofNat 391761820251, Int.negSucc 543070625240, Int.ofNat 222678287705, Int.ofNat 231107755404, Int.negSucc 289041453217, Int.ofNat 117523126594,
    Int.ofNat 37331362310, Int.negSucc 90711328711, Int.ofNat 32308256867, Int.negSucc 1066312960, Int.negSucc 4507972512, Int.ofNat 6207097583, Int.negSucc 242509401, Int.ofNat 855742396,
    Int.ofNat 217186372, Int.ofNat 66011521, Int.ofNat 24789320, Int.ofNat 1919305, Int.ofNat 94595, Int.negSucc 45803, Int.negSucc 10144, Int.negSucc 8165,
    Int.ofNat 4583, Int.negSucc 6723, Int.negSucc 10379, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 140789102338, Int.ofNat 298787572575, Int.negSucc 290275519699, Int.ofNat 318417325056, Int.negSucc 313140833294, Int.ofNat 350522739632, Int.negSucc 339483210165, Int.ofNat 378657203457,
    Int.negSucc 349037303278, Int.ofNat 374943045078, Int.negSucc 311964258217, Int.ofNat 303047708441, Int.negSucc 197001548050, Int.ofNat 134173933736, Int.ofNat 5439406572, Int.negSucc 118706663864,
    Int.ofNat 246742606273, Int.negSucc 360959307912, Int.ofNat 397046128971, Int.negSucc 419759085872, Int.ofNat 296218033886, Int.negSucc 162441939398, Int.negSucc 75856690029, Int.ofNat 282112572286,
    Int.negSucc 420803923387, Int.ofNat 456451701679, Int.negSucc 284372376276, Int.ofNat 40536954523, Int.ofNat 275091003824, Int.negSucc 452649555253, Int.ofNat 408010109217, Int.negSucc 169716265074,
    Int.negSucc 201386221486, Int.ofNat 388103326353, Int.negSucc 342064582089, Int.ofNat 77415160062, Int.ofNat 232162035671, Int.negSucc 233022456815, Int.ofNat 77605338492, Int.ofNat 40199992714,
    Int.negSucc 81833662380, Int.ofNat 28840210377, Int.negSucc 324918620, Int.negSucc 4348021470, Int.ofNat 6106425462, Int.negSucc 242509401, Int.ofNat 871404084, Int.ofNat 224287993,
    Int.ofNat 70021038, Int.ofNat 26905446, Int.ofNat 2142289, Int.ofNat 125450, Int.negSucc 54376, Int.negSucc 23129, Int.negSucc 6225, Int.ofNat 11814,
    Int.negSucc 8330, Int.negSucc 13087, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 85885761709, Int.negSucc 136829014882, Int.ofNat 161035634222, Int.negSucc 115778601605, Int.ofNat 126854349373, Int.negSucc 70725427146, Int.ofNat 64560939541, Int.ofNat 1747062565,
    Int.negSucc 28964649630, Int.ofNat 99912040253, Int.negSucc 147293966017, Int.ofNat 208194534194, Int.negSucc 263852761855, Int.ofNat 288872666640, Int.negSucc 325686103660, Int.ofNat 284545562846,
    Int.negSucc 266967709333, Int.ofNat 147370479472, Int.negSucc 58614642691, Int.negSucc 99420355692, Int.ofNat 217593840069, Int.negSucc 307960406498, Int.ofNat 349576379865, Int.negSucc 264433420161,
    Int.ofNat 151750587334, Int.ofNat 69440781922, Int.negSucc 235539093172, Int.ofNat 342752938907, Int.negSucc 323402935190, Int.ofNat 133854822898, Int.ofNat 70928776781, Int.negSucc 282349365897,
    Int.ofNat 306244855356, Int.negSucc 160752894420, Int.negSucc 28580992965, Int.ofNat 211627215246, Int.negSucc 173992000527, Int.ofNat 38956185937, Int.ofNat 41701512003, Int.negSucc 70533130845,
    Int.ofNat 24267612621, Int.ofNat 737505751, Int.negSucc 4040758966, Int.ofNat 5813729547, Int.negSucc 215846258, Int.ofNat 855742396, Int.ofNat 224287993, Int.ofNat 71410053,
    Int.ofNat 28028099, Int.ofNat 2288614, Int.ofNat 151723, Int.negSucc 62001, Int.negSucc 36840, Int.negSucc 4011, Int.ofNat 19623, Int.negSucc 9926,
    Int.negSucc 15872, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 99871561757, Int.negSucc 205799219649, Int.ofNat 204409192301, Int.negSucc 217089470913, Int.ofNat 216233966592, Int.negSucc 235035312787, Int.ofNat 228217959249, Int.negSucc 249300323844,
    Int.ofNat 227681940635, Int.negSucc 242998940496, Int.ofNat 196963463306, Int.negSucc 194976237408, Int.ofNat 118987804032, Int.negSucc 89377378946, Int.negSucc 9087299023, Int.ofNat 65277638361,
    Int.negSucc 156209201136, Int.ofNat 215075641037, Int.negSucc 247352162849, Int.ofNat 263493476748, Int.negSucc 193851085506, Int.ofNat 132947554429, Int.ofNat 17132780781, Int.negSucc 122140134190,
    Int.ofNat 233033055692, Int.negSucc 271652897672, Int.ofNat 209691907504, Int.negSucc 112411214916, Int.negSucc 75559405190, Int.ofNat 186439771046, Int.negSucc 244043119895, Int.ofNat 187053273410,
    Int.negSucc 22791404005, Int.negSucc 88769851559, Int.ofNat 172696157744, Int.negSucc 117851050091, Int.ofNat 6730414074, Int.ofNat 40966599642, Int.negSucc 57815658582, Int.ofNat 19189908845,
    Int.ofNat 1909335621, Int.negSucc 3610849735, Int.ofNat 5355617531, Int.negSucc 167302930, Int.ofNat 810393733, Int.ofNat 217186372, Int.ofNat 70021038, Int.ofNat 28028099,
    Int.ofNat 2339629, Int.ofNat 166882, Int.negSucc 67289, Int.negSucc 48324, Int.negSucc 1963, Int.ofNat 26941, Int.negSucc 11373, Int.negSucc 18517,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 58339841897, Int.ofNat 87142286887, Int.negSucc 109930396121, Int.ofNat 73417787049, Int.negSucc 88495753108, Int.ofNat 44320902356, Int.negSucc 49559148921, Int.negSucc 1928493647,
    Int.ofNat 8843650457, Int.negSucc 63919838833, Int.ofNat 83215008804, Int.negSucc 132062888092, Int.ofNat 158542671993, Int.negSucc 184020021567, Int.ofNat 204559669966, Int.negSucc 186244523913,
    Int.ofNat 182426298696, Int.negSucc 109974353599, Int.ofNat 70499585869, Int.ofNat 35740260752, Int.negSucc 95716373494, Int.ofNat 174288430731, Int.negSucc 206978577124, Int.ofNat 186141066609,
    Int.negSucc 147274939629, Int.ofNat 24625777401, Int.ofNat 58445551917, Int.negSucc 164360505883, Int.ofNat 188913040745, Int.negSucc 145014773854, Int.ofNat 71910380564, Int.ofNat 60233936126,
    Int.negSucc 107489832099, Int.ofNat 123592649942, Int.negSucc 69636802657, Int.negSucc 15982947500, Int.ofNat 37764865784, Int.negSucc 44779259670, Int.ofNat 14194113101, Int.ofNat 2974554328,
    Int.negSucc 3093297675, Int.ofNat 4772177256, Int.negSucc 105276902, Int.ofNat 739991353, Int.ofNat 203596616, Int.ofNat 66011521, Int.ofNat 26905446, Int.ofNat 2288614,
    Int.ofNat 166882, Int.negSucc 69183, Int.negSucc 54875, Int.negSucc 518, Int.ofNat 32636, Int.negSucc 12534, Int.negSucc 20785, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 64308803285, Int.ofNat 124915876332, Int.negSucc 131841053719, Int.ofNat 133009698297, Int.negSucc 140202870895, Int.ofNat 146543408240, Int.negSucc 149485441454, Int.ofNat 159519271810,
    Int.negSucc 152015048626, Int.ofNat 161911788279, Int.negSucc 136937478063, Int.ofNat 140574262252, Int.negSucc 93170490989, Int.ofNat 84071305721, Int.negSucc 16873057235, Int.negSucc 7024707788,
    Int.ofNat 77368195448, Int.negSucc 107536648876, Int.ofNat 149315398442, Int.negSucc 165168734242, Int.ofNat 145591930942, Int.negSucc 126664254039, Int.ofNat 43531833419, Int.ofNat 5054571775,
    Int.negSucc 96727326442, Int.ofNat 131559265759, Int.negSucc 146474549454, Int.ofNat 124363116660, Int.negSucc 41704374139, Int.negSucc 11254378913, Int.ofNat 91196439740, Int.negSucc 96514804670,
    Int.ofNat 74226626524, Int.negSucc 32563838146, Int.negSucc 28456909158, Int.ofNat 32511285727, Int.negSucc 32464566379, Int.ofNat 9751278521, Int.ofNat 3761627889, Int.negSucc 2530171361,
    Int.ofNat 4111423708, Int.negSucc 39800519, Int.ofNat 651400645, Int.ofNat 184669219, Int.ofNat 59825283, Int.ofNat 24789320, Int.ofNat 2142289, Int.ofNat 151723,
    Int.negSucc 67289, Int.negSucc 54875, Int.ofNat 3, Int.ofNat 35755, Int.negSucc 13286, Int.negSucc 22448, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 48018382682, Int.negSucc 74030070590, Int.ofNat 92415152996, Int.negSucc 65945832538, Int.ofNat 80675621184, Int.negSucc 48504803234, Int.ofNat 58573047492, Int.negSucc 19997116307,
    Int.ofNat 23796878391, Int.ofNat 19844442076, Int.negSucc 23472621330, Int.ofNat 66877962241, Int.negSucc 76886313551, Int.ofNat 109431646718, Int.negSucc 120783235427, Int.ofNat 127892985031,
    Int.negSucc 131673517202, Int.ofNat 101635066971, Int.negSucc 89589540149, Int.ofNat 25941662069, Int.ofNat 544827014, Int.negSucc 68711801467, Int.ofNat 92382390635, Int.negSucc 118770150480,
    Int.ofNat 116276506170, Int.negSucc 74868668623, Int.ofNat 44606803649, Int.ofNat 29658337292, Int.negSucc 53261058494, Int.ofNat 84124560421, Int.negSucc 70190329030, Int.ofNat 32863269649,
    Int.negSucc 7566446905, Int.negSucc 31988464729, Int.ofNat 26061908922, Int.negSucc 21708172101, Int.ofNat 6153744664, Int.ofNat 4175056908, Int.negSucc 1965689376, Int.ofNat 3423010506,
    Int.ofNat 19665877, Int.ofNat 552636935, Int.ofNat 161948977, Int.ofNat 52113026, Int.ofNat 21914913, Int.ofNat 1919305, Int.ofNat 125450, Int.negSucc 62001,
    Int.negSucc 48324, Int.negSucc 518, Int.ofNat 35755, Int.negSucc 13546, Int.negSucc 23328, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 35732164976, Int.negSucc 59786354474, Int.ofNat 74307016621, Int.negSucc 66562342501, Int.ofNat 82170252729, Int.negSucc 78902843418, Int.ofNat 92829897424, Int.negSucc 93849960213,
    Int.ofNat 101974886068, Int.negSucc 105948710140, Int.ofNat 102933474782, Int.negSucc 107071038046, Int.ofNat 87682668036, Int.negSucc 88139695484, Int.ofNat 50378960905, Int.negSucc 44051665823,
    Int.negSucc 6328918369, Int.ofNat 18715282283, Int.negSucc 65149248779, Int.ofNat 76770882881, Int.negSucc 95774401075, Int.ofNat 96369829040, Int.negSucc 72512521111, Int.ofNat 58037175787,
    Int.negSucc 3436677497, Int.negSucc 14646927383, Int.ofNat 58559192920, Int.negSucc 60498400722, Int.ofNat 57501960844, Int.negSucc 41026544338, Int.ofNat 4052245428, Int.ofNat 6511582050,
    Int.negSucc 29130825141, Int.ofNat 19407257223, Int.negSucc 13036470217, Int.ofNat 3502246380, Int.ofNat 4203341386, Int.negSucc 1440373805, Int.ofNat 2752302454, Int.ofNat 66062431,
    Int.ofNat 451697405, Int.ofNat 137185775, Int.ofNat 43621613, Int.ofNat 18582306, Int.ofNat 1646197, Int.ofNat 94595, Int.negSucc 54376, Int.negSucc 36840,
    Int.negSucc 1963, Int.ofNat 32636, Int.negSucc 13286, Int.negSucc 23328, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 42436993501, Int.ofNat 73789636212, Int.negSucc 83760535717, Int.ofNat 70350260003, Int.negSucc 79750890736, Int.ofNat 62355501593, Int.negSucc 70968631398, Int.ofNat 47937085045,
    Int.negSucc 54844996136, Int.ofNat 25382954645, Int.negSucc 29308726439, Int.negSucc 5216760556, Int.ofNat 5149504217, Int.negSucc 39783181803, Int.ofNat 42972303314, Int.negSucc 68694329790,
    Int.ofNat 72319064145, Int.negSucc 78285943694, Int.ofNat 78126639353, Int.negSucc 57874544214, Int.ofNat 51502087030, Int.negSucc 11110955841, Int.ofNat 1777937490, Int.ofNat 37401322038,
    Int.negSucc 41205717366, Int.ofNat 54082741844, Int.negSucc 47096143028, Int.ofNat 27622186627, Int.negSucc 17099039495, Int.negSucc 11716308600, Int.ofNat 12209090043, Int.negSucc 22798655177,
    Int.ofNat 13389025251, Int.negSucc 6627663030, Int.ofNat 1736598221, Int.ofNat 3905262280, Int.negSucc 985595603, Int.ofNat 2135758951, Int.ofNat 95749684, Int.ofNat 355537107,
    Int.ofNat 112126224, Int.ofNat 35077394, Int.ofNat 15106587, Int.ofNat 1352059, Int.ofNat 65800, Int.negSucc 45803, Int.negSucc 23129, Int.negSucc 4011,
    Int.ofNat 26941, Int.negSucc 12534, Int.negSucc 22448, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7234626513, Int.negSucc 773436327, Int.negSucc 16836452933, Int.ofNat 4274718841, Int.negSucc 23760296202, Int.ofNat 14189105559, Int.negSucc 34532782078, Int.ofNat 28228992487,
    Int.negSucc 47446227830, Int.ofNat 44431544738, Int.negSucc 59245015792, Int.ofNat 58954982393, Int.negSucc 64985692467, Int.ofNat 66060946988, Int.negSucc 59070385047, Int.ofNat 59640222444,
    Int.negSucc 38101139424, Int.ofNat 36821252052, Int.negSucc 5049016978, Int.ofNat 2502394821, Int.ofNat 28149108113, Int.negSucc 29124453130, Int.ofNat 44357966507, Int.negSucc 41012115839,
    Int.ofNat 33401457908, Int.negSucc 27134629787, Int.ofNat 4620368823, Int.negSucc 1615197490, Int.negSucc 16960190837, Int.ofNat 12536588956, Int.negSucc 15526566857, Int.ofNat 8528890632,
    Int.negSucc 2347619398, Int.ofNat 692753205, Int.ofNat 3382501591, Int.negSucc 619932839, Int.ofNat 1598239262, Int.ofNat 108580256, Int.ofNat 269361461, Int.ofNat 88317730,
    Int.ofNat 27088285, Int.ofNat 11770146, Int.ofNat 1063452, Int.ofNat 43662, Int.negSucc 37590, Int.negSucc 10144, Int.negSucc 6225, Int.ofNat 19623,
    Int.negSucc 11373, Int.negSucc 20785, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 25946829886, Int.negSucc 54039158725, Int.ofNat 52539653837, Int.negSucc 54278918830, Int.ofNat 54093329948, Int.negSucc 53987345868, Int.ofNat 55390350953, Int.negSucc 51680925041,
    Int.ofNat 54522231561, Int.negSucc 45409773122, Int.ofNat 49117836896, Int.negSucc 33398264236, Int.ofNat 37126344894, Int.negSucc 15211904829, Int.ofNat 18206651501, Int.ofNat 6794954454,
    Int.negSucc 4694960927, Int.ofNat 26703151134, Int.negSucc 24829932339, Int.ofNat 36478021836, Int.negSucc 33890402439, Int.ofNat 30568965743, Int.negSucc 27400870976, Int.ofNat 11677345326,
    Int.negSucc 9981373750, Int.negSucc 8084410577, Int.ofNat 5905754819, Int.negSucc 15538932694, Int.ofNat 10193691509, Int.negSucc 9046801879, Int.ofNat 4995233060, Int.ofNat 158221041,
    Int.ofNat 165543343, Int.ofNat 2748898589, Int.negSucc 348256085, Int.ofNat 1152400401, Int.ofNat 107174040, Int.ofNat 196315674, Int.ofNat 66955567, Int.ofNat 20081940,
    Int.ofNat 8786987, Int.ofNat 800784, Int.ofNat 29678, Int.negSucc 30645, Int.negSucc 235, Int.negSucc 8165, Int.ofNat 11814, Int.negSucc 9926,
    Int.negSucc 18517, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r0_e0_M : List (List Int) := bx_LL_3_r0_e0_p0 ++ bx_LL_3_r0_e0_p1 ++ bx_LL_3_r0_e0_p2 ++ bx_LL_3_r0_e0_p3 ++ bx_LL_3_r0_e0_p4 ++ bx_LL_3_r0_e0_p5 ++ bx_LL_3_r0_e0_p6
private def bx_LL_3_r0_e0 : List (List Int) × Nat := (bx_LL_3_r0_e0_M, 187772059357002)
private def bx_LL_3_r0 : List (List (List Int) × Nat) := [bx_LL_3_r0_e0]

private def bx_LL_3_r1_e0_p0 : List (List Int) := [
  [
    Int.ofNat 8570213871289071320, Int.negSucc 16645402204995054977, Int.ofNat 14232796998496762874, Int.negSucc 8916506919955047344, Int.ofNat 2298778400280720703, Int.ofNat 2075846620418583326, Int.negSucc 2150636683153974400, Int.negSucc 721008143184082058,
    Int.ofNat 3462937857769840959, Int.negSucc 4187440661913763801, Int.ofNat 3178018561988719631, Int.negSucc 1715669930416584521, Int.ofNat 679790532388714491, Int.negSucc 197815863152854542, Int.ofNat 41665742697141787, Int.negSucc 6025796778168108,
    Int.ofNat 459845255803271, Int.ofNat 22530814569358, Int.negSucc 91201244555790, Int.ofNat 83975658496326, Int.negSucc 7372335865648, Int.ofNat 13000379078124, Int.negSucc 10279702856418, Int.negSucc 80175810093627,
    Int.ofNat 80097288303218, Int.ofNat 57042194649154, Int.negSucc 99527258692460, Int.negSucc 16530962006285, Int.ofNat 76862613813588, Int.negSucc 3413436253760, Int.negSucc 46790389890564, Int.ofNat 5996646565316,
    Int.ofNat 24832510872818, Int.negSucc 2800705273829, Int.negSucc 11864871574059, Int.ofNat 133521357088, Int.ofNat 4986549342612, Int.ofNat 789451186681, Int.negSucc 1693752726108, Int.negSucc 701862130744,
    Int.ofNat 334992155343, Int.ofNat 371347623887, Int.ofNat 105316599352, Int.negSucc 125765599316, Int.negSucc 188287849679, Int.ofNat 10423060926, Int.ofNat 168997614502, Int.ofNat 17281502413,
    Int.negSucc 132466482231, Int.negSucc 4766647213, Int.ofNat 96954940067, Int.negSucc 18821877158, Int.negSucc 60497370543, Int.ofNat 35982669008, Int.ofNat 20898744308, Int.negSucc 32308413006,
    Int.ofNat 9042704244, Int.ofNat 9997753487, Int.negSucc 12694291442, Int.ofNat 5278698196, Int.ofNat 1500942204, Int.negSucc 2813374149, Int.ofNat 2000714416, Int.negSucc 837511110,
    Int.ofNat 5917913, Int.ofNat 129982218, Int.negSucc 147574036, Int.ofNat 81013854, Int.negSucc 34366019, Int.ofNat 14912590, Int.negSucc 3896786, Int.ofNat 1551319,
    Int.negSucc 264211, Int.ofNat 101702, Int.negSucc 11067, Int.ofNat 3647, Int.negSucc 216, Int.negSucc 65, Int.ofNat 7, Int.negSucc 21
],
  [
    Int.negSucc 16645402204995054977, Int.ofNat 31996922854555199487, Int.negSucc 26614191673142894589, Int.ofNat 15846113444409626184, Int.negSucc 3183429225917306512, Int.negSucc 4637645174532345896, Int.ofNat 4088855512709763013, Int.ofNat 1841328157193077843,
    Int.negSucc 7148557486514550323, Int.ofNat 8364002624978602820, Int.negSucc 6233947225898556240, Int.ofNat 3317215512789151517, Int.negSucc 1295414051082424454, Int.ofNat 370520392128462694, Int.negSucc 76256964215926972, Int.ofNat 10615254354092946,
    Int.negSucc 718117130824522, Int.negSucc 63283721916655, Int.ofNat 184565721110482, Int.negSucc 166185232144497, Int.ofNat 13372331767704, Int.negSucc 26261717549757, Int.ofNat 18580022937588, Int.ofNat 162634789440689,
    Int.negSucc 157687910753870, Int.negSucc 117307563915824, Int.ofNat 197397946358003, Int.ofNat 36145507221809, Int.negSucc 153268578835842, Int.ofNat 4263083488539, Int.ofNat 93971820884164, Int.negSucc 10516276602324,
    Int.negSucc 50102339926444, Int.ofNat 5308747386006, Int.ofNat 23817574578244, Int.negSucc 617054145345, Int.negSucc 9832366005756, Int.negSucc 1152820400763, Int.ofNat 3229970626826, Int.ofNat 1133267211339,
    Int.negSucc 577830165048, Int.negSucc 617022087156, Int.negSucc 247434920995, Int.ofNat 200886473036, Int.ofNat 385656203115, Int.ofNat 1354463551, Int.negSucc 336757811224, Int.negSucc 47227621631,
    Int.ofNat 260742822328, Int.ofNat 18007278053, Int.negSucc 189186741867, Int.ofNat 32453504216, Int.ofNat 116503810722, Int.negSucc 70176938957, Int.negSucc 38176603522, Int.ofNat 65921978494,
    Int.negSucc 19887027291, Int.negSucc 22600183310, Int.ofNat 24932499105, Int.negSucc 9358232525, Int.negSucc 1937996507, Int.ofNat 6087465039, Int.negSucc 4083563198, Int.ofNat 1387399816,
    Int.negSucc 212980053, Int.negSucc 359343421, Int.ofNat 268432608, Int.negSucc 159223406, Int.ofNat 75329137, Int.negSucc 24632655, Int.ofNat 10120845, Int.negSucc 2127485,
    Int.ofNat 831628, Int.negSucc 113555, Int.ofNat 42159, Int.negSucc 3527, Int.ofNat 687, Int.negSucc 8, Int.negSucc 107, Int.ofNat 6
],
  [
    Int.ofNat 14232796998496762874, Int.negSucc 26614191673142894589, Int.ofNat 20390189291920739096, Int.negSucc 10022759690834898662, Int.negSucc 523382854174051613, Int.ofNat 5606150188562580558, Int.negSucc 3221444477687044844, Int.negSucc 3047361000543066021,
    Int.ofNat 7741210024012872540, Int.negSucc 8273257961536861594, Int.ofNat 5851358412758494131, Int.negSucc 2982382299486247971, Int.ofNat 1114023138055704915, Int.negSucc 301850411931363125, Int.ofNat 57623975553257165, Int.negSucc 7015670417329387,
    Int.ofNat 252281881855943, Int.ofNat 98160620429011, Int.negSucc 188119239679794, Int.ofNat 158941138606190, Int.negSucc 7748496001559, Int.ofNat 26248743450053, Int.negSucc 11973200849634, Int.negSucc 168015443391231,
    Int.ofNat 148530311883249, Int.ofNat 128287823582784, Int.negSucc 193152476187320, Int.negSucc 46049573093824, Int.ofNat 152586569636704, Int.ofNat 1698658517307, Int.negSucc 94073425117491, Int.ofNat 7345739556097,
    Int.ofNat 50159553745272, Int.negSucc 3361413138426, Int.negSucc 23904031428453, Int.negSucc 694384159650, Int.ofNat 9958216289242, Int.ofNat 1931938498568, Int.negSucc 3327345251899, Int.negSucc 1501360179229,
    Int.ofNat 626227078223, Int.ofNat 750753668361, Int.ofNat 230107212042, Int.negSucc 236808149234, Int.negSucc 381110517756, Int.ofNat 4792477090, Int.ofNat 336939096717, Int.ofNat 47275784263,
    Int.negSucc 263573904052, Int.negSucc 18715530431, Int.ofNat 194198804657, Int.negSucc 31649821913, Int.negSucc 122968403456, Int.ofNat 69046839635, Int.ofNat 44317838939, Int.negSucc 64284288263,
    Int.ofNat 16504655600, Int.ofNat 20781814455, Int.negSucc 25160273388, Int.ofNat 10101964264, Int.ofNat 3259312701, Int.negSucc 5661921522, Int.ofNat 3925621328, Int.negSucc 1613584393,
    Int.negSucc 15457035, Int.ofNat 267370785, Int.negSucc 292115951, Int.ofNat 159145567, Int.negSucc 66752763, Int.ofNat 28880134, Int.negSucc 7472069, Int.ofNat 2971804,
    Int.negSucc 500452, Int.ofNat 192589, Int.negSucc 20648, Int.ofNat 6742, Int.negSucc 386, Int.negSucc 141, Int.ofNat 15, Int.negSucc 41
],
  [
    Int.negSucc 8916506919955047344, Int.ofNat 15846113444409626184, Int.negSucc 10022759690834898662, Int.ofNat 1903732013679765711, Int.ofNat 4631025713781433097, Int.negSucc 5716869823937543188, Int.ofNat 1204351783007880820, Int.ofNat 4973515157678768524,
    Int.negSucc 8455031726762999217, Int.ofNat 7944035600255407618, Int.negSucc 5175772093488433515, Int.ofNat 2455881826479553477, Int.negSucc 848658736489943646, Int.ofNat 207997444051163040, Int.negSucc 34137715428207867, Int.ofNat 2965695197906116,
    Int.ofNat 171111748895277, Int.negSucc 115095618567918, Int.ofNat 191319112019058, Int.negSucc 147198838073104, Int.ofNat 103092252090, Int.negSucc 26664070392431, Int.ofNat 919642315653, Int.ofNat 176591616634853,
    Int.negSucc 132995971839369, Int.negSucc 144642186961470, Int.ofNat 183987377382879, Int.ofNat 61755806912478, Int.negSucc 149857990863618, Int.negSucc 12747950632439, Int.ofNat 94348292953417, Int.negSucc 1210923127307,
    Int.negSucc 50771536969852, Int.ofNat 820045254265, Int.ofNat 23974458635819, Int.ofNat 1317931438522, Int.negSucc 9686459191410, Int.negSucc 1870958862447, Int.ofNat 3049270696416, Int.ofNat 1336014510320,
    Int.negSucc 465224472668, Int.negSucc 636345007458, Int.negSucc 294461674214, Int.ofNat 172457741418, Int.ofNat 396638049766, Int.ofNat 33267779750, Int.negSucc 334910710912, Int.negSucc 72781366344,
    Int.ofNat 257993184215, Int.ofNat 36691878409, Int.negSucc 189704113526, Int.ofNat 20015574486, Int.ofNat 120376759243, Int.negSucc 63864250564, Int.negSucc 43114793444, Int.ofNat 64910590009,
    Int.negSucc 16848952194, Int.negSucc 24062110643, Int.ofNat 24564228409, Int.negSucc 8394856725, Int.negSucc 2463459366, Int.ofNat 6109311224, Int.negSucc 3952971678, Int.ofNat 1262286217,
    Int.negSucc 154200204, Int.negSucc 367856003, Int.ofNat 265153056, Int.negSucc 152496147, Int.ofNat 71497801, Int.negSucc 22914374, Int.ofNat 9380607, Int.negSucc 1931101,
    Int.ofNat 754428, Int.negSucc 100410, Int.ofNat 37136, Int.negSucc 2987, Int.ofNat 506, Int.ofNat 2, Int.negSucc 104, Int.ofNat 6
],
  [
    Int.ofNat 2298778400280720703, Int.negSucc 3183429225917306512, Int.negSucc 523382854174051613, Int.ofNat 4631025713781433097, Int.negSucc 6238834232387033288, Int.ofNat 3550145830098449191, Int.ofNat 2123748013121111012, Int.negSucc 7187096790444871752,
    Int.ofNat 8855155189979112200, Int.negSucc 7180171417112006360, Int.ofNat 4204912280625737889, Int.negSucc 1802260474850296189, Int.ofNat 552052042448607305, Int.negSucc 113884022455577945, Int.ofNat 13688600798987824, Int.negSucc 153904981908758,
    Int.negSucc 325366396232937, Int.ofNat 101726625686149, Int.negSucc 193469776263992, Int.ofNat 128749135485090, Int.ofNat 10331719150541, Int.ofNat 26365393459134, Int.ofNat 15743483744995, Int.negSucc 185482697411451,
    Int.ofNat 108376086433709, Int.ofNat 166325825489454, Int.negSucc 169337323048018, Int.negSucc 83143502898990, Int.ofNat 144604024185462, Int.ofNat 26961377532863, Int.negSucc 92919722366978, Int.negSucc 6698114952605,
    Int.ofNat 50349957031045, Int.ofNat 3433677371180, Int.negSucc 23860100294548, Int.negSucc 3579605687699, Int.ofNat 9692475430827, Int.ofNat 2964565246230, Int.negSucc 3074163143523, Int.negSucc 1771705961467,
    Int.ofNat 478300114390, Int.ofNat 763248507272, Int.ofNat 287878836962, Int.negSucc 188591889421, Int.negSucc 390600742415, Int.negSucc 43977440288, Int.ofNat 330022848059, Int.ofNat 85120713739,
    Int.negSucc 256731826255, Int.negSucc 46125569068, Int.ofNat 193198226422, Int.negSucc 13409770573, Int.negSucc 127807624132, Int.ofNat 59792600804, Int.ofNat 51471996749, Int.negSucc 62851606013,
    Int.ofNat 11738260922, Int.ofNat 22961455539, Int.negSucc 24349898186, Int.ofNat 8727675055, Int.ofNat 3984521098, Int.negSucc 5735176226, Int.ofNat 3691087860, Int.negSucc 1432690513,
    Int.negSucc 91869952, Int.ofNat 286725551, Int.negSucc 282326867, Int.ofNat 150474436, Int.negSucc 61035920, Int.ofNat 26179386, Int.negSucc 6572786, Int.ofNat 2607318,
    Int.negSucc 424173, Int.ofNat 163111, Int.negSucc 16698, Int.ofNat 5277, Int.negSucc 268, Int.negSucc 165, Int.ofNat 16, Int.negSucc 37
],
  [
    Int.ofNat 2075846620418583326, Int.negSucc 4637645174532345896, Int.ofNat 5606150188562580558, Int.negSucc 5716869823937543188, Int.ofNat 3550145830098449191, Int.ofNat 973195972468972251, Int.negSucc 5953809964020999809, Int.ofNat 8820033544454769203,
    Int.negSucc 8451569040096566521, Int.ofNat 5877260973876130147, Int.negSucc 3024607716583749447, Int.ofNat 1127569012596960538, Int.negSucc 285866585691704232, Int.ofNat 42347154312818584, Int.negSucc 1643396150016670, Int.negSucc 771362720819419,
    Int.ofNat 235019650794004, Int.negSucc 84061119751696, Int.ofNat 197324114196600, Int.negSucc 104293260091097, Int.negSucc 20373656153100, Int.negSucc 25633258088725, Int.negSucc 37598192388089, Int.ofNat 192701634493760,
    Int.negSucc 74361218022551, Int.negSucc 189076332478546, Int.ofNat 145607480707734, Int.ofNat 108265636132253, Int.negSucc 134128722230496, Int.negSucc 45509846708638, Int.ofNat 89860360622021, Int.ofNat 17275487117598,
    Int.negSucc 49505062929378, Int.negSucc 8175113209443, Int.ofNat 23149366511245, Int.ofNat 5152511521422, Int.negSucc 8959329087640, Int.negSucc 3251136005620, Int.ofNat 2550715832448, Int.ofNat 1700369716260,
    Int.negSucc 211729025794, Int.negSucc 654922693060, Int.negSucc 385113140566, Int.ofNat 109343361941, Int.ofNat 409784817870, Int.ofNat 97323210014, Int.negSucc 323684784475, Int.negSucc 122717934371,
    Int.ofNat 247055993981, Int.ofNat 73420862301, Int.negSucc 187086849647, Int.negSucc 5161354968, Int.ofNat 126007710888, Int.negSucc 50333713139, Int.negSucc 52199549505, Int.ofNat 62020863767,
    Int.negSucc 10719447797, Int.negSucc 26594613037, Int.ofNat 23582588375, Int.negSucc 6473879147, Int.negSucc 3427649452, Int.ofNat 6090069700, Int.negSucc 3675391955, Int.ofNat 1022098419,
    Int.negSucc 46736700, Int.negSucc 379576428, Int.ofNat 256895413, Int.negSucc 139284747, Int.ofNat 64186327, Int.negSucc 19757091, Int.ofNat 8033632, Int.negSucc 1584700,
    Int.ofNat 618638, Int.negSucc 78082, Int.ofNat 28604, Int.negSucc 2110, Int.ofNat 220, Int.ofNat 17, Int.negSucc 98, Int.ofNat 5
],
  [
    Int.negSucc 2150636683153974400, Int.ofNat 4088855512709763013, Int.negSucc 3221444477687044844, Int.ofNat 1204351783007880820, Int.ofNat 2123748013121111012, Int.negSucc 5953809964020999809, Int.ofNat 8662779323109275138, Int.negSucc 8971210416213133689,
    Int.ofNat 7015922333367462790, Int.negSucc 4165192904049330208, Int.ofNat 1830066299986153084, Int.negSucc 557378142626639273, Int.ofNat 99876268163548158, Int.negSucc 4567411093390422, Int.negSucc 1710869570168606, Int.ofNat 472233618361466,
    Int.negSucc 110584645899274, Int.ofNat 90639703157501, Int.negSucc 199089815247159, Int.ofNat 71460248550958, Int.ofNat 29996719651134, Int.ofNat 22264313403184, Int.ofNat 65365050241015, Int.negSucc 193474659505899,
    Int.ofNat 28839009981145, Int.ofNat 210319565235512, Int.negSucc 112156175238249, Int.negSucc 134946503443107, Int.ofNat 117144116535303, Int.ofNat 65580184921228, Int.negSucc 82455500062605, Int.negSucc 29176409073799,
    Int.ofNat 46373300729945, Int.ofNat 14441924256123, Int.negSucc 21900155481185, Int.negSucc 8166562201825, Int.ofNat 8525302163183, Int.ofNat 4519976721918, Int.negSucc 2422649232749, Int.negSucc 2125865558677,
    Int.ofNat 183888563225, Int.ofNat 742104103032, Int.ofNat 378862891129, Int.negSucc 96161894254, Int.negSucc 391966668771, Int.negSucc 125474062771, Int.ofNat 306105332365, Int.ofNat 145837817831,
    Int.negSucc 236300701602, Int.negSucc 90425859234, Int.ofNat 185340004695, Int.ofNat 17285774576, Int.negSucc 132151120110, Int.ofNat 42980595106, Int.ofNat 61875198314, Int.negSucc 59080687676,
    Int.ofNat 3826164779, Int.ofNat 25970406081, Int.negSucc 22615352161, Int.ofNat 6438671849, Int.ofNat 5031516836, Int.negSucc 5755482989, Int.ofNat 3282380499, Int.negSucc 1144702001,
    Int.negSucc 201375799, Int.ofNat 310081867, Int.negSucc 264122952, Int.ofNat 136093161, Int.negSucc 52247122, Int.ofNat 22110350, Int.negSucc 5274758, Int.ofNat 2085135,
    Int.negSucc 319546, Int.ofNat 122698, Int.negSucc 11565, Int.ofNat 3385, Int.negSucc 128, Int.negSucc 186, Int.ofNat 15, Int.negSucc 32
],
  [
    Int.negSucc 721008143184082058, Int.ofNat 1841328157193077843, Int.negSucc 3047361000543066021, Int.ofNat 4973515157678768524, Int.negSucc 7187096790444871752, Int.ofNat 8820033544454769203, Int.negSucc 8971210416213133689, Int.ofNat 7408441838961787190,
    Int.negSucc 4847055905973713910, Int.ofNat 2420023618288590343, Int.negSucc 859918859730134886, Int.ofNat 183828995239176032, Int.negSucc 9461219925079806, Int.negSucc 4539216948896844, Int.ofNat 516451583591281, Int.negSucc 131248751111687,
    Int.ofNat 91921932592517, Int.negSucc 115298238345067, Int.ofNat 190930962661086, Int.negSucc 31950143807425, Int.negSucc 35132436697432, Int.negSucc 15528020777330, Int.negSucc 96436094090567, Int.ofNat 183173102252055,
    Int.ofNat 26587338162801, Int.negSucc 222915176931201, Int.ofNat 65930695628052, Int.ofNat 159221256526376, Int.negSucc 91158717580995, Int.negSucc 86806319108205, Int.ofNat 70909041823015, Int.ofNat 42210093722608,
    Int.negSucc 41326625430018, Int.negSucc 20588468884194, Int.ofNat 19159633606901, Int.ofNat 10368304260457, Int.negSucc 6844905933683, Int.negSucc 5026479475231, Int.ofNat 1501372314459, Int.ofNat 2101375531025,
    Int.ofNat 218466423461, Int.negSucc 626389864587, Int.negSucc 504865425893, Int.ofNat 1785748931, Int.ofNat 405787703981, Int.ofNat 190399476832, Int.negSucc 288296278310, Int.negSucc 191961257856,
    Int.ofNat 217523034348, Int.ofNat 125050336541, Int.negSucc 174161453589, Int.negSucc 42513252004, Int.ofNat 128972497872, Int.negSucc 28368469544, Int.negSucc 63539692036, Int.ofNat 55688241927,
    Int.negSucc 1606830609, Int.negSucc 29377930609, Int.ofNat 21562064144, Int.negSucc 3662333147, Int.negSucc 4647064935, Int.ofNat 5918023503, Int.negSucc 3229187343, Int.ofNat 690312105,
    Int.ofNat 89649287, Int.negSucc 385368473, Int.ofNat 241078258, Int.negSucc 120310792, Int.ofNat 54129020, Int.negSucc 15672538, Int.ofNat 6317185, Int.negSucc 1165950,
    Int.ofNat 455102, Int.negSucc 52769, Int.ofNat 18930, Int.negSucc 1195, Int.negSucc 61, Int.ofNat 28, Int.negSucc 86, Int.ofNat 4
]
]

private def bx_LL_3_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 3462937857769840959, Int.negSucc 7148557486514550323, Int.ofNat 7741210024012872540, Int.negSucc 8455031726762999217, Int.ofNat 8855155189979112200, Int.negSucc 8451569040096566521, Int.ofNat 7015922333367462790, Int.negSucc 4847055905973713910,
    Int.ofNat 2651056390278415549, Int.negSucc 1064086312526546522, Int.ofNat 264730063851563067, Int.negSucc 16177826387058768, Int.negSucc 10005188946161020, Int.ofNat 805181257432471, Int.ofNat 493114528723972, Int.ofNat 274119781228709,
    Int.negSucc 103606296563878, Int.ofNat 131408127303382, Int.negSucc 166676667371409, Int.negSucc 11826267002180, Int.ofNat 35744462711667, Int.ofNat 1829760938806, Int.ofNat 128588134841274, Int.negSucc 156032745341831,
    Int.negSucc 89603404780638, Int.ofNat 221335705325782, Int.negSucc 9273289307362, Int.negSucc 175673388349157, Int.ofNat 55637222626658, Int.ofNat 104699988915299, Int.negSucc 52351670402082, Int.negSucc 54519946840613,
    Int.ofNat 32636115159706, Int.ofNat 27272342839712, Int.negSucc 15526702186698, Int.negSucc 13367470109942, Int.ofNat 5531871992354, Int.ofNat 6099002336431, Int.negSucc 1109623310544, Int.negSucc 2356130718600,
    Int.negSucc 293470381007, Int.ofNat 618608421434, Int.ofNat 483558826715, Int.ofNat 52083964097, Int.negSucc 361959939332, Int.negSucc 233442682238, Int.ofNat 247920003173, Int.ofNat 221172609078,
    Int.negSucc 190069844085, Int.negSucc 146380786083, Int.ofNat 161881102299, Int.ofNat 58892395365, Int.negSucc 130247014779, Int.ofNat 17554456817, Int.ofNat 72771438690, Int.negSucc 51198323494,
    Int.negSucc 6807106787, Int.ofNat 28815708945, Int.negSucc 19511745571, Int.ofNat 3329114161, Int.ofNat 6149225111, Int.negSucc 5592775724, Int.ofNat 2692155019, Int.negSucc 775942375,
    Int.negSucc 319028363, Int.ofNat 326389602, Int.negSucc 236010774, Int.ofNat 116561151, Int.negSucc 41475537, Int.ofNat 17259874, Int.negSucc 3824099, Int.ofNat 1507184,
    Int.negSucc 211321, Int.ofNat 80873, Int.negSucc 6687, Int.ofNat 1612, Int.negSucc 16, Int.negSucc 188, Int.ofNat 13, Int.negSucc 25
],
  [
    Int.negSucc 4187440661913763801, Int.ofNat 8364002624978602820, Int.negSucc 8273257961536861594, Int.ofNat 7944035600255407618, Int.negSucc 7180171417112006360, Int.ofNat 5877260973876130147, Int.negSucc 4165192904049330208, Int.ofNat 2420023618288590343,
    Int.negSucc 1064086312526546522, Int.ofNat 298844661464721471, Int.negSucc 21592070818544682, Int.negSucc 15978461340986939, Int.ofNat 1860785171247686, Int.ofNat 1921277497186227, Int.ofNat 212987882903417, Int.negSucc 449499857931874,
    Int.ofNat 20566105629853, Int.negSucc 144978412842729, Int.ofNat 127271231858614, Int.ofNat 53279805701238, Int.negSucc 29670025521038, Int.ofNat 19840997176805, Int.negSucc 153840641828980, Int.ofNat 107280392818346,
    Int.ofNat 152376821718672, Int.negSucc 197209539979753, Int.negSucc 56225948579620, Int.ofNat 178454000803123, Int.negSucc 11052038362579, Int.negSucc 116596358564410, Int.ofNat 28450392288105, Int.ofNat 64142425480489,
    Int.negSucc 20878553009936, Int.negSucc 32264303392413, Int.ofNat 9597324677570, Int.ofNat 15181692644240, Int.negSucc 2519023167822, Int.negSucc 6462478459641, Int.negSucc 278655697126, Int.ofNat 2268791516571,
    Int.ofNat 813414251468, Int.negSucc 474774409421, Int.negSucc 612774846338, Int.negSucc 155520068007, Int.ofNat 353873768283, Int.ofNat 298822577722, Int.negSucc 209232749385, Int.negSucc 266512721219,
    Int.ofNat 156264135154, Int.ofNat 182511715543, Int.negSucc 141317744557, Int.negSucc 88337270370, Int.ofNat 122612815018, Int.ofNat 2275825318, Int.negSucc 73725289120, Int.ofNat 44113180766,
    Int.ofNat 9823745453, Int.negSucc 31161037807, Int.ofNat 18046671760, Int.negSucc 182879495, Int.negSucc 5836650254, Int.ofNat 5464637261, Int.negSucc 2607660459, Int.ofNat 307939612,
    Int.ofNat 227440784, Int.negSucc 375150924, Int.ofNat 215644506, Int.negSucc 97082704, Int.ofNat 42446517, Int.negSucc 11307154, Int.ofNat 4516877, Int.negSucc 758877,
    Int.ofNat 296623, Int.negSucc 30343, Int.ofNat 10361, Int.negSucc 484, Int.negSucc 251, Int.ofNat 31, Int.negSucc 69, Int.ofNat 3
],
  [
    Int.ofNat 3178018561988719631, Int.negSucc 6233947225898556240, Int.ofNat 5851358412758494131, Int.negSucc 5175772093488433515, Int.ofNat 4204912280625737889, Int.negSucc 3024607716583749447, Int.ofNat 1830066299986153084, Int.negSucc 859918859730134886,
    Int.ofNat 264730063851563067, Int.negSucc 21592070818544682, Int.negSucc 18610746673574502, Int.ofNat 3010873968225897, Int.ofNat 3419615182468855, Int.negSucc 335601480652021, Int.negSucc 1030956628137664, Int.ofNat 158666714864571,
    Int.ofNat 67687016298765, Int.ofNat 187899076483314, Int.negSucc 67547558099425, Int.negSucc 86166862603068, Int.ofNat 20696998875672, Int.negSucc 51386217478883, Int.ofNat 164358796694632, Int.negSucc 36208520475358,
    Int.negSucc 203787129579925, Int.ofNat 146238708018396, Int.ofNat 120764090194401, Int.negSucc 160615418276810, Int.negSucc 39200392884334, Int.ofNat 116959363944822, Int.ofNat 1869964811387, Int.negSucc 68841253540045,
    Int.ofNat 5521722664202, Int.ofNat 35583945845396, Int.negSucc 2967467941701, Int.negSucc 16483102413043, Int.ofNat 120829216384, Int.ofNat 6643956586060, Int.ofNat 958309052243, Int.negSucc 2104114576616,
    Int.negSucc 910772714355, Int.ofNat 305542521916, Int.ofNat 551970471304, Int.ofNat 254405767157, Int.negSucc 269026216342, Int.negSucc 346063985772, Int.ofNat 137310922945, Int.ofNat 291161374202,
    Int.negSucc 105877762192, Int.negSucc 201038682356, Int.ofNat 113128284834, Int.ofNat 105468376467, Int.negSucc 114563978986, Int.negSucc 15785975961, Int.ofNat 79744331265, Int.negSucc 37526663291,
    Int.negSucc 18904749058, Int.ofNat 30114065731, Int.negSucc 14704789970, Int.negSucc 314104450, Int.ofNat 6996352625, Int.negSucc 5116367393, Int.ofNat 1943602134, Int.negSucc 370927912,
    Int.negSucc 415087970, Int.ofNat 324756272, Int.negSucc 198092380, Int.ofNat 93295750, Int.negSucc 30122890, Int.ofNat 12312530, Int.negSucc 2467892, Int.ofNat 972222,
    Int.negSucc 120254, Int.ofNat 45581, Int.negSucc 3055, Int.ofNat 339, Int.ofNat 45, Int.negSucc 167, Int.ofNat 10, Int.negSucc 17
],
  [
    Int.negSucc 1715669930416584521, Int.ofNat 3317215512789151517, Int.negSucc 2982382299486247971, Int.ofNat 2455881826479553477, Int.negSucc 1802260474850296189, Int.ofNat 1127569012596960538, Int.negSucc 557378142626639273, Int.ofNat 183828995239176032,
    Int.negSucc 16177826387058768, Int.negSucc 15978461340986939, Int.ofNat 3010873968225897, Int.ofNat 4049140346325203, Int.negSucc 927944369483913, Int.negSucc 1502239280203402, Int.ofNat 566036593986698, Int.ofNat 282929238359078,
    Int.ofNat 38836331641568, Int.negSucc 224528162488724, Int.negSucc 24987623189376, Int.ofNat 99724309372342, Int.negSucc 12279702958945, Int.ofNat 88251377090595, Int.negSucc 146941688645560, Int.negSucc 52783053387982,
    Int.ofNat 228396500257737, Int.negSucc 67389052070022, Int.negSucc 174246766385469, Int.ofNat 119207895959146, Int.ofNat 88081812430860, Int.negSucc 102434166255540, Int.negSucc 33483146873517, Int.ofNat 65320411884623,
    Int.ofNat 11754321798013, Int.negSucc 34836785394202, Int.negSucc 5716513045499, Int.ofNat 16064063260836, Int.ofNat 3905159887484, Int.negSucc 6236132558058, Int.negSucc 2580779687304, Int.ofNat 1789539781546,
    Int.ofNat 1415828526102, Int.negSucc 118007778772, Int.negSucc 624950264138, Int.negSucc 346449530250, Int.ofNat 217403369890, Int.ofNat 389119719786, Int.negSucc 70705497216, Int.negSucc 318254994653,
    Int.ofNat 53722456704, Int.ofNat 227206827181, Int.negSucc 80016332792, Int.negSucc 132982812295, Int.ofNat 99294670321, Int.ofNat 38937770649, Int.negSucc 77751342329, Int.ofNat 26176984344,
    Int.ofNat 21902447065, Int.negSucc 30424202879, Int.ofNat 12800435522, Int.ofNat 3495280266, Int.negSucc 6637027411, Int.ofNat 4636317509, Int.negSucc 1842266994, Int.negSucc 66455642,
    Int.ofNat 336141438, Int.negSucc 341766987, Int.ofNat 180574730, Int.negSucc 72012631, Int.ofNat 30537220, Int.negSucc 7299183, Int.ofNat 2896833, Int.negSucc 428223,
    Int.ofNat 167923, Int.negSucc 14289, Int.ofNat 4248, Int.negSucc 70, Int.negSucc 318, Int.ofNat 26, Int.negSucc 50, Int.ofNat 2
],
  [
    Int.ofNat 679790532388714491, Int.negSucc 1295414051082424454, Int.ofNat 1114023138055704915, Int.negSucc 848658736489943646, Int.ofNat 552052042448607305, Int.negSucc 285866585691704232, Int.ofNat 99876268163548158, Int.negSucc 9461219925079806,
    Int.negSucc 10005188946161020, Int.ofNat 1860785171247686, Int.ofNat 3419615182468855, Int.negSucc 927944369483913, Int.negSucc 1669149475182367, Int.ofNat 928536257669265, Int.ofNat 371675779304285, Int.negSucc 227946810855191,
    Int.negSucc 281189946784098, Int.ofNat 146601223357409, Int.ofNat 130606730260115, Int.negSucc 78809645627555, Int.ofNat 14386886120711, Int.negSucc 121923448076633, Int.ofNat 93841581455342, Int.ofNat 143301048130566,
    Int.negSucc 210481545642526, Int.negSucc 30924329304614, Int.ofNat 199708952822127, Int.negSucc 53740812092379, Int.negSucc 126274060182961, Int.ofNat 70848517312127, Int.ofNat 63379976796114, Int.negSucc 52789248527566,
    Int.negSucc 28907313900393, Int.ofNat 29760334230891, Int.ofNat 13500453681987, Int.negSucc 13459148062677, Int.negSucc 6693119506055, Int.ofNat 4715704280042, Int.ofNat 3281529992654, Int.negSucc 976866106168,
    Int.negSucc 1435348293443, Int.negSucc 241983494977, Int.ofNat 492140488774, Int.ofNat 469891580513, Int.negSucc 85133903832, Int.negSucc 416490597732, Int.negSucc 31843900073, Int.ofNat 320282810227,
    Int.ofNat 19123905311, Int.negSucc 231061675917, Int.ofNat 33886564149, Int.ofNat 144143298707, Int.negSucc 78196163363, Int.negSucc 52531374813, Int.ofNat 77144911832, Int.negSucc 17595905412,
    Int.negSucc 30022839406, Int.ofNat 28357537187, Int.negSucc 8271784546, Int.negSucc 3938038217, Int.ofNat 7205542786, Int.negSucc 4251738466, Int.ofNat 1109239156, Int.ofNat 9429116,
    Int.negSucc 462407107, Int.ofNat 298429598, Int.negSucc 153133321, Int.ofNat 68662726, Int.negSucc 19654538, Int.ofNat 7906091, Int.negSucc 1388170, Int.ofNat 549433,
    Int.negSucc 57014, Int.ofNat 20917, Int.negSucc 942, Int.negSucc 330, Int.ofNat 59, Int.negSucc 128, Int.ofNat 6, Int.negSucc 11
],
  [
    Int.negSucc 197815863152854542, Int.ofNat 370520392128462694, Int.negSucc 301850411931363125, Int.ofNat 207997444051163040, Int.negSucc 113884022455577945, Int.ofNat 42347154312818584, Int.negSucc 4567411093390422, Int.negSucc 4539216948896844,
    Int.ofNat 805181257432471, Int.ofNat 1921277497186227, Int.negSucc 335601480652021, Int.negSucc 1502239280203402, Int.ofNat 928536257669265, Int.ofNat 381599416245815, Int.negSucc 425234607605692, Int.negSucc 239363342511628,
    Int.ofNat 319747357301018, Int.ofNat 66151844836603, Int.negSucc 175261535846019, Int.ofNat 26322302547455, Int.negSucc 38147984428392, Int.ofNat 133654060138956, Int.negSucc 2273781623451, Int.negSucc 211560337091219,
    Int.ofNat 141283811540146, Int.ofNat 129502387193011, Int.negSucc 184777450749053, Int.negSucc 25673443154226, Int.ofNat 141477239318506, Int.negSucc 23956633712474, Int.negSucc 82938253209394, Int.ofNat 29596299356943,
    Int.ofNat 42710415332435, Int.negSucc 19415779000609, Int.negSucc 20970447972641, Int.ofNat 9140552453507, Int.ofNat 9963444001724, Int.negSucc 3001111099016, Int.negSucc 4378433493476, Int.ofNat 338192616592,
    Int.ofNat 1636293309459, Int.ofNat 446135279437, Int.negSucc 421557385426, Int.negSucc 507549360745, Int.negSucc 24337224176, Int.ofNat 403330387455, Int.ofNat 121496261381, Int.negSucc 305241937959,
    Int.negSucc 84113664831, Int.ofNat 230822172203, Int.ofNat 10032861117, Int.negSucc 159355218769, Int.ofNat 53908207200, Int.ofNat 74109334844, Int.negSucc 69987904684, Int.ofNat 2794929528,
    Int.ofNat 31749613336, Int.negSucc 25845033435, Int.ofNat 6118592335, Int.ofNat 6643211249, Int.negSucc 6699767461, Int.ofNat 3437044663, Int.negSucc 1017524882, Int.negSucc 365816835,
    Int.ofNat 390329029, Int.negSucc 284670288, Int.ofNat 138798935, Int.negSucc 48105983, Int.ofNat 19815461, Int.negSucc 4122423, Int.ofNat 1635692, Int.negSucc 203239,
    Int.ofNat 79837, Int.negSucc 5071, Int.ofNat 802, Int.ofNat 89, Int.negSucc 286, Int.ofNat 18, Int.negSucc 32, Int.ofNat 1
],
  [
    Int.ofNat 41665742697141787, Int.negSucc 76256964215926972, Int.ofNat 57623975553257165, Int.negSucc 34137715428207867, Int.ofNat 13688600798987824, Int.negSucc 1643396150016670, Int.negSucc 1710869570168606, Int.ofNat 516451583591281,
    Int.ofNat 493114528723972, Int.ofNat 212987882903417, Int.negSucc 1030956628137664, Int.ofNat 566036593986698, Int.ofNat 371675779304285, Int.negSucc 425234607605692, Int.negSucc 204932496684769, Int.ofNat 417704225397291,
    Int.negSucc 32958857063660, Int.negSucc 231934989049149, Int.ofNat 101840949717953, Int.ofNat 15004889552926, Int.ofNat 84152528555186, Int.negSucc 99715608245003, Int.negSucc 110148744180670, Int.ofNat 224442296440426,
    Int.negSucc 25739236655234, Int.negSucc 200476185694998, Int.ofNat 122121037648508, Int.ofNat 103344779421631, Int.negSucc 125476970085005, Int.negSucc 29751531062448, Int.ofNat 86586247792862, Int.negSucc 97871397121,
    Int.negSucc 48818470733149, Int.ofNat 4673933534952, Int.ofNat 24419051002679, Int.negSucc 1969416757912, Int.negSucc 11077609122245, Int.negSucc 323333758812, Int.ofNat 4423923369047, Int.ofNat 1028042828143,
    Int.negSucc 1400266928018, Int.negSucc 894472739697, Int.ofNat 196952385860, Int.ofNat 589981396705, Int.ofNat 183989658135, Int.negSucc 374360924126, Int.negSucc 232092600733, Int.ofNat 263411979572,
    Int.ofNat 164307935147, Int.negSucc 206084026176, Int.negSucc 67559557503, Int.ofNat 155327210454, Int.negSucc 19830024960, Int.negSucc 82920987162, Int.ofNat 59976629071, Int.ofNat 6451144301,
    Int.negSucc 36671402237, Int.ofNat 22511865731, Int.negSucc 989936599, Int.negSucc 6762422579, Int.ofNat 6510873359, Int.negSucc 3040768736, Int.ofNat 311864970, Int.ofNat 299938653,
    Int.negSucc 445924215, Int.ofNat 248123579, Int.negSucc 106537321, Int.ofNat 45576380, Int.negSucc 11245917, Int.ofNat 4480918, Int.negSucc 660321, Int.ofNat 264558,
    Int.negSucc 21234, Int.ofNat 6842, Int.negSucc 35, Int.negSucc 519, Int.ofNat 47, Int.negSucc 86, Int.ofNat 3, Int.negSucc 6
],
  [
    Int.negSucc 6025796778168108, Int.ofNat 10615254354092946, Int.negSucc 7015670417329387, Int.ofNat 2965695197906116, Int.negSucc 153904981908758, Int.negSucc 771362720819419, Int.ofNat 472233618361466, Int.negSucc 131248751111687,
    Int.ofNat 274119781228709, Int.negSucc 449499857931874, Int.ofNat 158666714864571, Int.ofNat 282929238359078, Int.negSucc 227946810855191, Int.negSucc 239363342511628, Int.ofNat 417704225397291, Int.negSucc 78854612198593,
    Int.negSucc 248686955339617, Int.ofNat 177163450421461, Int.ofNat 16802814177816, Int.ofNat 13288729059101, Int.negSucc 118452332886943, Int.ofNat 4119878315051, Int.ofNat 204008521358185, Int.negSucc 160180636858345,
    Int.negSucc 106585303038850, Int.ofNat 212304140803107, Int.negSucc 21181546455483, Int.negSucc 154057595312344, Int.ofNat 74929084076466, Int.ofNat 78418712849254, Int.negSucc 69099878698908, Int.negSucc 31554218687062,
    Int.ofNat 44798079990217, Int.ofNat 11654684766105, Int.negSucc 23705945152056, Int.negSucc 5058111596462, Int.ofNat 10603587390263, Int.ofNat 2864333627418, Int.negSucc 3880557908808, Int.negSucc 1752542361841,
    Int.ofNat 963412860715, Int.ofNat 991527240274, Int.ofNat 73260660041, Int.negSucc 511769783725, Int.negSucc 331173417168, Int.ofNat 273882573585, Int.ofNat 315601058159, Int.negSucc 187165182590,
    Int.negSucc 221049999841, Int.ofNat 164574317160, Int.ofNat 111228007373, Int.negSucc 146252994149, Int.negSucc 10235538311, Int.ofNat 95190337796, Int.negSucc 46817352083, Int.negSucc 21806387531,
    Int.ofNat 35764793694, Int.negSucc 17081164682, Int.negSucc 947615188, Int.ofNat 8423064460, Int.negSucc 5831381564, Int.ofNat 2014321426, Int.negSucc 263171600, Int.negSucc 534214432,
    Int.ofNat 378994481, Int.negSucc 211571572, Int.ofNat 95834378, Int.negSucc 28194347, Int.ofNat 11354631, Int.negSucc 1974621, Int.ofNat 792420, Int.negSucc 77222,
    Int.ofNat 29726, Int.negSucc 1006, Int.negSucc 590, Int.ofNat 104, Int.negSucc 206, Int.ofNat 10, Int.negSucc 18, Int.ofNat 0
]
]

private def bx_LL_3_r1_e0_p2 : List (List Int) := [
  [
    Int.ofNat 459845255803271, Int.negSucc 718117130824522, Int.ofNat 252281881855943, Int.ofNat 171111748895277, Int.negSucc 325366396232937, Int.ofNat 235019650794004, Int.negSucc 110584645899274, Int.ofNat 91921932592517,
    Int.negSucc 103606296563878, Int.ofNat 20566105629853, Int.ofNat 67687016298765, Int.ofNat 38836331641568, Int.negSucc 281189946784098, Int.ofNat 319747357301018, Int.negSucc 32958857063660, Int.negSucc 248686955339617,
    Int.ofNat 207058076642641, Int.ofNat 2320689936821, Int.negSucc 34721318084013, Int.negSucc 91775489708726, Int.ofNat 77275890497149, Int.ofNat 130613573358660, Int.negSucc 222171822707986, Int.ofNat 21881106616271,
    Int.ofNat 207063749383173, Int.negSucc 149233931744977, Int.negSucc 89241502418098, Int.ofNat 156739574161603, Int.negSucc 936090712720, Int.negSucc 104249270429022, Int.ofNat 31599782024703, Int.ofNat 55014044097616,
    Int.negSucc 28564297239477, Int.negSucc 26464259711536, Int.ofNat 17045758489781, Int.ofNat 12734668617367, Int.negSucc 7776590278961, Int.negSucc 6195284555733, Int.ofNat 2601472320655, Int.ofNat 2891108508729,
    Int.negSucc 371240827225, Int.negSucc 1220138178968, Int.negSucc 339939408424, Int.ofNat 448899741864, Int.ofNat 451825689037, Int.negSucc 158769432350, Int.negSucc 382434260356, Int.ofNat 92140365317,
    Int.ofNat 274226528819, Int.negSucc 104366268865, Int.negSucc 160807750896, Int.ofNat 119602638194, Int.ofNat 49817090024, Int.negSucc 93274330682, Int.ofNat 27477538702, Int.ofNat 28973547695,
    Int.negSucc 35405717545, Int.ofNat 12850705499, Int.ofNat 5605984730, Int.negSucc 8004058099, Int.ofNat 4908687601, Int.negSucc 1671536778, Int.negSucc 304716285, Int.ofNat 452835339,
    Int.negSucc 370304795, Int.ofNat 182778940, Int.negSucc 64860679, Int.ofNat 26663004, Int.negSucc 5462154, Int.ofNat 2184785, Int.negSucc 253736, Int.ofNat 103425,
    Int.negSucc 5355, Int.ofNat 613, Int.ofNat 189, Int.negSucc 442, Int.ofNat 28, Int.negSucc 49, Int.ofNat 1, Int.negSucc 2
],
  [
    Int.ofNat 22530814569358, Int.negSucc 63283721916655, Int.ofNat 98160620429011, Int.negSucc 115095618567918, Int.ofNat 101726625686149, Int.negSucc 84061119751696, Int.ofNat 90639703157501, Int.negSucc 115298238345067,
    Int.ofNat 131408127303382, Int.negSucc 144978412842729, Int.ofNat 187899076483314, Int.negSucc 224528162488724, Int.ofNat 146601223357409, Int.ofNat 66151844836603, Int.negSucc 231934989049149, Int.ofNat 177163450421461,
    Int.ofNat 2320689936821, Int.negSucc 50393626968331, Int.negSucc 66838234396003, Int.ofNat 107602167864291, Int.ofNat 59458917566966, Int.negSucc 224030760317432, Int.ofNat 124930363727358, Int.ofNat 138418021987678,
    Int.negSucc 220661995279684, Int.ofNat 22668779650293, Int.ofNat 167109841794720, Int.negSucc 101728462449897, Int.negSucc 74207398546748, Int.ofNat 96369539187143, Int.ofNat 15840555715298, Int.negSucc 62606646694381,
    Int.ofNat 4058928085641, Int.ofNat 33768651180291, Int.negSucc 5259390644337, Int.negSucc 16405471033602, Int.ofNat 2190274868885, Int.ofNat 7352144481307, Int.negSucc 54708197456, Int.negSucc 2972116986613,
    Int.negSucc 681085814363, Int.ofNat 1003742428098, Int.ofNat 709084629882, Int.negSucc 217159514902, Int.negSucc 552144025974, Int.negSucc 22743186199, Int.ofNat 402874031261, Int.ofNat 36378915852,
    Int.negSucc 286552211235, Int.ofNat 22522307457, Int.ofNat 182898057632, Int.negSucc 80174612684, Int.negSucc 75736144119, Int.ofNat 88446322303, Int.negSucc 10595758489, Int.negSucc 40099698440,
    Int.ofNat 31158267352, Int.negSucc 5569107903, Int.negSucc 6700653422, Int.ofNat 8233966933, Int.negSucc 4142709212, Int.ofNat 646871227, Int.ofNat 285053462, Int.negSucc 550871831,
    Int.ofNat 311480382, Int.negSucc 136385328, Int.ofNat 57988090, Int.negSucc 14009624, Int.ofNat 5595050, Int.negSucc 766872, Int.ofNat 316681, Int.negSucc 21249,
    Int.ofNat 6878, Int.ofNat 209, Int.negSucc 818, Int.ofNat 70, Int.negSucc 123, Int.ofNat 5, Int.negSucc 8, Int.ofNat 0
],
  [
    Int.negSucc 91201244555790, Int.ofNat 184565721110482, Int.negSucc 188119239679794, Int.ofNat 191319112019058, Int.negSucc 193469776263992, Int.ofNat 197324114196600, Int.negSucc 199089815247159, Int.ofNat 190930962661086,
    Int.negSucc 166676667371409, Int.ofNat 127271231858614, Int.negSucc 67547558099425, Int.negSucc 24987623189376, Int.ofNat 130606730260115, Int.negSucc 175261535846019, Int.ofNat 101840949717953, Int.ofNat 16802814177816,
    Int.negSucc 34721318084013, Int.negSucc 66838234396003, Int.ofNat 114496932591241, Int.ofNat 21227225205509, Int.negSucc 204612098457316, Int.ofNat 183614267869453, Int.ofNat 57902236345963, Int.negSucc 233556723954150,
    Int.ofNat 125074702727525, Int.ofNat 114450917465617, Int.negSucc 170578160714377, Int.ofNat 4799089502160, Int.ofNat 119337695995483, Int.negSucc 51462538620236, Int.negSucc 58486723308160, Int.ofNat 48553151526514,
    Int.ofNat 22635079756442, Int.negSucc 31264605723949, Int.negSucc 8041302617165, Int.ofNat 16353077580932, Int.ofNat 3442283714189, Int.negSucc 7226763261889, Int.negSucc 2017276230782, Int.ofNat 2618072111615,
    Int.ofNat 1318499424026, Int.negSucc 643726043549, Int.negSucc 834114004401, Int.negSucc 49725540683, Int.ofNat 526941088763, Int.ofNat 202015167049, Int.negSucc 360584787859, Int.negSucc 157226573458,
    Int.ofNat 269318980012, Int.ofNat 58504232578, Int.negSucc 195724703744, Int.ofNat 33391237609, Int.ofNat 104943164924, Int.negSucc 72380244725, Int.negSucc 12990653013, Int.ofNat 41879337500,
    Int.negSucc 24923216846, Int.ofNat 1559448426, Int.ofNat 9651713561, Int.negSucc 7267023326, Int.ofNat 2759010484, Int.negSucc 437570131, Int.negSucc 633129704, Int.ofNat 459966413,
    Int.negSucc 260206817, Int.ofNat 116480956, Int.negSucc 33339664, Int.ofNat 13369247, Int.negSucc 2151466, Int.ofNat 884317, Int.negSucc 72656, Int.ofNat 29247,
    Int.negSucc 289, Int.negSucc 1179, Int.ofNat 157, Int.negSucc 285, Int.ofNat 13, Int.negSucc 24, Int.ofNat 0, Int.negSucc 1
],
  [
    Int.ofNat 83975658496326, Int.negSucc 166185232144497, Int.ofNat 158941138606190, Int.negSucc 147198838073104, Int.ofNat 128749135485090, Int.negSucc 104293260091097, Int.ofNat 71460248550958, Int.negSucc 31950143807425,
    Int.negSucc 11826267002180, Int.ofNat 53279805701238, Int.negSucc 86166862603068, Int.ofNat 99724309372342, Int.negSucc 78809645627555, Int.ofNat 26322302547455, Int.ofNat 15004889552926, Int.ofNat 13288729059101,
    Int.negSucc 91775489708726, Int.ofNat 107602167864291, Int.ofNat 21227225205509, Int.negSucc 194711651023815, Int.ofNat 205607255964515, Int.ofNat 981526656806, Int.negSucc 216391356855590, Int.ofNat 190987778286292,
    Int.ofNat 40343735785141, Int.negSucc 190201282027876, Int.ofNat 91197037820019, Int.ofNat 91548775356676, Int.negSucc 110375588054003, Int.negSucc 14004238311670, Int.ofNat 75849969803348, Int.negSucc 15503664269772,
    Int.negSucc 40838560367744, Int.ofNat 17036078976505, Int.ofNat 19949971105305, Int.negSucc 10499626634619, Int.negSucc 9599645552525, Int.ofNat 4696142345915, Int.ofNat 4608634874204, Int.negSucc 1432528222854,
    Int.negSucc 2148894984187, Int.ofNat 58692630252, Int.ofNat 963656273968, Int.ofNat 352584477585, Int.negSucc 449159190992, Int.negSucc 377753536848, Int.ofNat 262301176279, Int.ofNat 277618656739,
    Int.negSucc 205653158971, Int.negSucc 148310066167, Int.ofNat 173857379444, Int.ofNat 25943458610, Int.negSucc 112349349543, Int.ofNat 48393327531, Int.ofNat 27490768919, Int.negSucc 44004901149,
    Int.ofNat 18198303006, Int.ofNat 5349291172, Int.negSucc 9439903276, Int.ofNat 6131108367, Int.negSucc 2093873253, Int.negSucc 354088172, Int.ofNat 545628587, Int.negSucc 444322435,
    Int.ofNat 214875097, Int.negSucc 73560578, Int.ofNat 29866715, Int.negSucc 5630705, Int.ofNat 2290215, Int.negSucc 224574, Int.ofNat 96806, Int.negSucc 2902,
    Int.negSucc 727, Int.ofNat 319, Int.negSucc 601, Int.ofNat 35, Int.negSucc 61, Int.ofNat 1, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 7372335865648, Int.ofNat 13372331767704, Int.negSucc 7748496001559, Int.ofNat 103092252090, Int.ofNat 10331719150541, Int.negSucc 20373656153100, Int.ofNat 29996719651134, Int.negSucc 35132436697432,
    Int.ofNat 35744462711667, Int.negSucc 29670025521038, Int.ofNat 20696998875672, Int.negSucc 12279702958945, Int.ofNat 14386886120711, Int.negSucc 38147984428392, Int.ofNat 84152528555186, Int.negSucc 118452332886943,
    Int.ofNat 77275890497149, Int.ofNat 59458917566966, Int.negSucc 204612098457316, Int.ofNat 205607255964515, Int.negSucc 18703579660725, Int.negSucc 198194000872547, Int.ofNat 221998544571428, Int.negSucc 21471212642241,
    Int.negSucc 176699970021192, Int.ofNat 153099427012124, Int.ofNat 35316111989719, Int.negSucc 137048313890670, Int.ofNat 47712436720534, Int.ofNat 70547309631132, Int.negSucc 59436359748292, Int.negSucc 22965625029962,
    Int.ofNat 41955552308920, Int.ofNat 3734851790837, Int.negSucc 23428902811617, Int.ofNat 311857109538, Int.ofNat 11462272898361, Int.ofNat 69380741025, Int.negSucc 5081611515167, Int.negSucc 674057819396,
    Int.ofNat 2026829329252, Int.ofNat 798675759010, Int.negSucc 701162930608, Int.negSucc 673992839154, Int.ofNat 211567855258, Int.ofNat 502409544342, Int.negSucc 89887577464, Int.negSucc 346399602602,
    Int.ofNat 100722193861, Int.ofNat 205661380127, Int.negSucc 129508364328, Int.negSucc 73234798679, Int.ofNat 113146001645, Int.negSucc 22248881503, Int.negSucc 45501140882, Int.ofNat 38669212912,
    Int.negSucc 8178044451, Int.negSucc 7653287001, Int.ofNat 9907826091, Int.negSucc 4901352641, Int.ofNat 705364913, Int.ofNat 384569786, Int.negSucc 660782139, Int.ofNat 360215360,
    Int.negSucc 150136891, Int.ofNat 62401583, Int.negSucc 13784095, Int.ofNat 5549046, Int.negSucc 640929, Int.ofNat 280335, Int.negSucc 12488, Int.ofNat 3147,
    Int.ofNat 561, Int.negSucc 1146, Int.ofNat 85, Int.negSucc 148, Int.ofNat 5, Int.negSucc 9, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 13000379078124, Int.negSucc 26261717549757, Int.ofNat 26248743450053, Int.negSucc 26664070392431, Int.ofNat 26365393459134, Int.negSucc 25633258088725, Int.ofNat 22264313403184, Int.negSucc 15528020777330,
    Int.ofNat 1829760938806, Int.ofNat 19840997176805, Int.negSucc 51386217478883, Int.ofNat 88251377090595, Int.negSucc 121923448076633, Int.ofNat 133654060138956, Int.negSucc 99715608245003, Int.ofNat 4119878315051,
    Int.ofNat 130613573358660, Int.negSucc 224030760317432, Int.ofNat 183614267869453, Int.ofNat 981526656806, Int.negSucc 198194000872547, Int.ofNat 230221644973143, Int.negSucc 55734276646221, Int.negSucc 155706582229029,
    Int.ofNat 185819268830446, Int.negSucc 20588416419147, Int.negSucc 131993532105207, Int.ofNat 100731238120243, Int.ofNat 37907000175855, Int.negSucc 87899960014309, Int.ofNat 13508013362618, Int.ofNat 49910472541332,
    Int.negSucc 24150762354744, Int.negSucc 22590863520790, Int.ofNat 17936444822188, Int.ofNat 9438188056796, Int.negSucc 9734354646144, Int.negSucc 4246497877613, Int.ofNat 4217351421350, Int.ofNat 2212826056334,
    Int.negSucc 1412528194984, Int.negSucc 1272035301387, Int.ofNat 262385512937, Int.ofNat 777110424499, Int.ofNat 85569165142, Int.negSucc 511733729169, Int.negSucc 106746278913, Int.ofNat 358729197729,
    Int.ofNat 24372250499, Int.negSucc 242281722572, Int.ofNat 62298907921, Int.ofNat 121102033502, Int.negSucc 92739381398, Int.negSucc 11473518705, Int.ofNat 50053026110, Int.negSucc 30432866083,
    Int.ofNat 1654553037, Int.ofNat 11695210661, Int.negSucc 8490960393, Int.ofNat 3011630002, Int.negSucc 331899110, Int.negSucc 802005239, Int.ofNat 537772321, Int.negSucc 282212832,
    Int.ofNat 121808291, Int.negSucc 31605872, Int.ofNat 12638673, Int.negSucc 1707372, Int.ofNat 740594, Int.negSucc 42417, Int.ofNat 17609, Int.ofNat 773,
    Int.negSucc 1920, Int.ofNat 188, Int.negSucc 331, Int.ofNat 14, Int.negSucc 25, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 10279702856418, Int.ofNat 18580022937588, Int.negSucc 11973200849634, Int.ofNat 919642315653, Int.ofNat 15743483744995, Int.negSucc 37598192388089, Int.ofNat 65365050241015, Int.negSucc 96436094090567,
    Int.ofNat 128588134841274, Int.negSucc 153840641828980, Int.ofNat 164358796694632, Int.negSucc 146941688645560, Int.ofNat 93841581455342, Int.negSucc 2273781623451, Int.negSucc 110148744180670, Int.ofNat 204008521358185,
    Int.negSucc 222171822707986, Int.ofNat 124930363727358, Int.ofNat 57902236345963, Int.negSucc 216391356855590, Int.ofNat 221998544571428, Int.negSucc 55734276646221, Int.negSucc 146387490485190, Int.ofNat 199077676706020,
    Int.negSucc 58471574937545, Int.negSucc 113863325773824, Int.ofNat 133305063733073, Int.negSucc 4903455449843, Int.negSucc 93760961880380, Int.ofNat 52879077800857, Int.ofNat 37030943040656, Int.negSucc 48476408580434,
    Int.negSucc 5623449481847, Int.ofNat 30517619994340, Int.negSucc 3646253307813, Int.negSucc 16290622571461, Int.ofNat 3479539436621, Int.ofNat 7987916617171, Int.negSucc 1511985130616, Int.negSucc 3705531458961,
    Int.ofNat 197277116448, Int.ofNat 1656558389897, Int.ofNat 323409932335, Int.negSucc 760345009007, Int.negSucc 403562308993, Int.ofNat 412662337116, Int.ofNat 307497671771, Int.negSucc 287814727758,
    Int.negSucc 162220083770, Int.ofNat 221915661879, Int.ofNat 23112813222, Int.negSucc 137074094282, Int.ofNat 59605874792, Int.ofNat 34329242226, Int.negSucc 52874220418, Int.ofNat 20189795921,
    Int.ofNat 7619984327, Int.negSucc 11391107739, Int.ofNat 6763771024, Int.negSucc 1997279981, Int.negSucc 629407421, Int.ofNat 683964869, Int.negSucc 484723421, Int.ofNat 221560684,
    Int.negSucc 67906482, Int.ofNat 27131399, Int.negSucc 4270936, Int.ofNat 1819797, Int.negSucc 126752, Int.ofNat 60296, Int.ofNat 469, Int.negSucc 2629,
    Int.ofNat 390, Int.negSucc 689, Int.ofNat 35, Int.negSucc 62, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 80175810093627, Int.ofNat 162634789440689, Int.negSucc 168015443391231, Int.ofNat 176591616634853, Int.negSucc 185482697411451, Int.ofNat 192701634493760, Int.negSucc 193474659505899, Int.ofNat 183173102252055,
    Int.negSucc 156032745341831, Int.ofNat 107280392818346, Int.negSucc 36208520475358, Int.negSucc 52783053387982, Int.ofNat 143301048130566, Int.negSucc 211560337091219, Int.ofNat 224442296440426, Int.negSucc 160180636858345,
    Int.ofNat 21881106616271, Int.ofNat 138418021987678, Int.negSucc 233556723954150, Int.ofNat 190987778286292, Int.negSucc 21471212642241, Int.negSucc 155706582229029, Int.ofNat 199077676706020, Int.negSucc 71613097792151,
    Int.negSucc 101043316776078, Int.ofNat 148175025610997, Int.negSucc 39796718754146, Int.negSucc 84285523490718, Int.ofNat 83307562015692, Int.ofNat 11321485098201, Int.negSucc 60819343316995, Int.ofNat 19639613331813,
    Int.ofNat 30157632290413, Int.negSucc 21272732738101, Int.negSucc 12351241543918, Int.ofNat 13917257781870, Int.ofNat 5102530413576, Int.negSucc 7214431404079, Int.negSucc 2552539570094, Int.ofNat 3177025272628,
    Int.ofNat 1536621221888, Int.negSucc 1204354278228, Int.negSucc 1003611505536, Int.ofNat 405171138238, Int.ofNat 672072838204, Int.negSucc 164104405240, Int.negSucc 441757049071, Int.ofNat 138861312156,
    Int.ofNat 257998679083, Int.negSucc 159071034126, Int.negSucc 95656584790, Int.ofNat 136844138493, Int.negSucc 20222585183, Int.negSucc 58163369547, Int.ofNat 44292510949, Int.negSucc 6235184185,
    Int.negSucc 10752230543, Int.ofNat 11364742369, Int.negSucc 4927784347, Int.ofNat 254851598, Int.ofNat 651224001, Int.negSucc 749824124, Int.ofNat 373693416, Int.negSucc 136657711,
    Int.ofNat 54973225, Int.negSucc 10067687, Int.ofNat 4201473, Int.negSucc 346595, Int.ofNat 171344, Int.negSucc 1854, Int.negSucc 2167, Int.ofNat 748,
    Int.negSucc 1327, Int.ofNat 81, Int.negSucc 145, Int.ofNat 4, Int.negSucc 8, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def bx_LL_3_r1_e0_p3 : List (List Int) := [
  [
    Int.ofNat 80097288303218, Int.negSucc 157687910753870, Int.ofNat 148530311883249, Int.negSucc 132995971839369, Int.ofNat 108376086433709, Int.negSucc 74361218022551, Int.ofNat 28839009981145, Int.ofNat 26587338162801,
    Int.negSucc 89603404780638, Int.ofNat 152376821718672, Int.negSucc 203787129579925, Int.ofNat 228396500257737, Int.negSucc 210481545642526, Int.ofNat 141283811540146, Int.negSucc 25739236655234, Int.negSucc 106585303038850,
    Int.ofNat 207063749383173, Int.negSucc 220661995279684, Int.ofNat 125074702727525, Int.ofNat 40343735785141, Int.negSucc 176699970021192, Int.ofNat 185819268830446, Int.negSucc 58471574937545, Int.negSucc 101043316776078,
    Int.ofNat 152158709990471, Int.negSucc 57516455593646, Int.negSucc 72333114318444, Int.ofNat 99963154094833, Int.negSucc 15226633396624, Int.negSucc 61428467807826, Int.ofNat 43408174686425, Int.ofNat 19022637837965,
    Int.negSucc 35029198219598, Int.ofNat 890223079503, Int.ofNat 20158740279225, Int.negSucc 4821000999393, Int.negSucc 10021261987735, Int.ofNat 3229359600295, Int.ofNat 4777580752653, Int.negSucc 1293975094458,
    Int.negSucc 2322016125294, Int.ofNat 231549786707, Int.ofNat 1204816708020, Int.ofNat 135951267877, Int.negSucc 701138161266, Int.negSucc 156628494157, Int.ofNat 458980530470, Int.ofNat 54618926444,
    Int.negSucc 304979333030, Int.ofNat 55914211490, Int.ofNat 159233792627, Int.negSucc 103054839557, Int.negSucc 26647446071, Int.ofNat 62326359416, Int.negSucc 30756659986, Int.negSucc 2828914157,
    Int.ofNat 14848525591, Int.negSucc 9040892607, Int.ofNat 2358124684, Int.ofNat 177587680, Int.negSucc 1014533115, Int.ofNat 579322190, Int.negSucc 257258461, Int.ofNat 105202518,
    Int.negSucc 22413193, Int.ofNat 9166009, Int.negSucc 883283, Int.ofNat 436320, Int.negSucc 10148, Int.ofNat 2458, Int.ofNat 1324, Int.negSucc 2357,
    Int.ofNat 177, Int.negSucc 316, Int.ofNat 11, Int.negSucc 20, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 57042194649154, Int.negSucc 117307563915824, Int.ofNat 128287823582784, Int.negSucc 144642186961470, Int.ofNat 166325825489454, Int.negSucc 189076332478546, Int.ofNat 210319565235512, Int.negSucc 222915176931201,
    Int.ofNat 221335705325782, Int.negSucc 197209539979753, Int.ofNat 146238708018396, Int.negSucc 67389052070022, Int.negSucc 30924329304614, Int.ofNat 129502387193011, Int.negSucc 200476185694998, Int.ofNat 212304140803107,
    Int.negSucc 149233931744977, Int.ofNat 22668779650293, Int.ofNat 114450917465617, Int.negSucc 190201282027876, Int.ofNat 153099427012124, Int.negSucc 20588416419147, Int.negSucc 113863325773824, Int.ofNat 148175025610997,
    Int.negSucc 57516455593646, Int.negSucc 67337125725562, Int.ofNat 105569074804451, Int.negSucc 33524207115767, Int.negSucc 55028113900873, Int.ofNat 59846843511760, Int.ofNat 3541541199637, Int.negSucc 41086094724463,
    Int.ofNat 16558321221566, Int.ofNat 18863949806498, Int.negSucc 16382693834904, Int.negSucc 6777600915474, Int.ofNat 10469437480035, Int.ofNat 2384817941037, Int.negSucc 5409382535202, Int.negSucc 1191957421493,
    Int.ofNat 2451936150588, Int.ofNat 860133233955, Int.negSucc 1058239230583, Int.negSucc 658617626013, Int.ofNat 512483877094, Int.ofNat 454625563685, Int.negSucc 331541003539, Int.negSucc 251245852184,
    Int.ofNat 258646321606, Int.ofNat 68298660073, Int.negSucc 171961729293, Int.ofNat 49370614399, Int.ofNat 56107198958, Int.negSucc 60024145659, Int.ofNat 15334611582, Int.ofNat 13665260430,
    Int.negSucc 13414507022, Int.ofNat 6105626198, Int.negSucc 1113240780, Int.negSucc 1117076998, Int.ofNat 811917805, Int.negSucc 451879998, Int.ofNat 190163221, Int.negSucc 47192847,
    Int.ofNat 18959534, Int.negSucc 2118182, Int.ofNat 1027040, Int.negSucc 33831, Int.ofNat 18216, Int.ofNat 2136, Int.negSucc 3818, Int.ofNat 361,
    Int.negSucc 647, Int.ofNat 27, Int.negSucc 49, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 99527258692460, Int.ofNat 197397946358003, Int.negSucc 193152476187320, Int.ofNat 183987377382879, Int.negSucc 169337323048018, Int.ofNat 145607480707734, Int.negSucc 112156175238249, Int.ofNat 65930695628052,
    Int.negSucc 9273289307362, Int.negSucc 56225948579620, Int.ofNat 120764090194401, Int.negSucc 174246766385469, Int.ofNat 199708952822127, Int.negSucc 184777450749053, Int.ofNat 122121037648508, Int.negSucc 21181546455483,
    Int.negSucc 89241502418098, Int.ofNat 167109841794720, Int.negSucc 170578160714377, Int.ofNat 91197037820019, Int.ofNat 35316111989719, Int.negSucc 131993532105207, Int.ofNat 133305063733073, Int.negSucc 39796718754146,
    Int.negSucc 72333114318444, Int.ofNat 105569074804451, Int.negSucc 39820692578256, Int.negSucc 48737946558244, Int.ofNat 68140376092239, Int.negSucc 10937385824627, Int.negSucc 40702607177093, Int.ofNat 29520041081456,
    Int.ofNat 11806774070215, Int.negSucc 24065091357217, Int.ofNat 1304658866010, Int.ofNat 14359092796992, Int.negSucc 3658471115157, Int.negSucc 7499572842432, Int.ofNat 2424439066777, Int.ofNat 3745331755406,
    Int.negSucc 1039459465638, Int.negSucc 1908801055469, Int.ofNat 300798338990, Int.ofNat 1049162376991, Int.negSucc 68613621663, Int.negSucc 625531205620, Int.ofNat 75354760975, Int.ofNat 368548354713,
    Int.negSucc 138549899563, Int.negSucc 163783773662, Int.ofNat 149769769790, Int.ofNat 8743654683, Int.negSucc 79241080715, Int.ofNat 43094006880, Int.ofNat 3358805796, Int.negSucc 15896695341,
    Int.ofNat 11473688880, Int.negSucc 3645600396, Int.negSucc 755109451, Int.ofNat 993332843, Int.negSucc 737367699, Int.ofNat 324504737, Int.negSucc 94078158, Int.ofNat 37264547,
    Int.negSucc 4805901, Int.ofNat 2268897, Int.negSucc 93756, Int.ofNat 59893, Int.ofNat 3074, Int.negSucc 5524, Int.ofNat 690, Int.negSucc 1240,
    Int.ofNat 61, Int.negSucc 111, Int.ofNat 2, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16530962006285, Int.ofNat 36145507221809, Int.negSucc 46049573093824, Int.ofNat 61755806912478, Int.negSucc 83143502898990, Int.ofNat 108265636132253, Int.negSucc 134946503443107, Int.ofNat 159221256526376,
    Int.negSucc 175673388349157, Int.ofNat 178454000803123, Int.negSucc 160615418276810, Int.ofNat 119207895959146, Int.negSucc 53740812092379, Int.negSucc 25673443154226, Int.ofNat 103344779421631, Int.negSucc 154057595312344,
    Int.ofNat 156739574161603, Int.negSucc 101728462449897, Int.ofNat 4799089502160, Int.ofNat 91548775356676, Int.negSucc 137048313890670, Int.ofNat 100731238120243, Int.negSucc 4903455449843, Int.negSucc 84285523490718,
    Int.ofNat 99963154094833, Int.negSucc 33524207115767, Int.negSucc 48737946558244, Int.ofNat 70438303455822, Int.negSucc 19927593219657, Int.negSucc 37736520798676, Int.ofNat 38604644518243, Int.ofNat 2954031482957,
    Int.negSucc 26979598884855, Int.ofNat 10589556009246, Int.ofNat 13000505812432, Int.negSucc 10464497472913, Int.negSucc 5317376592882, Int.ofNat 6659295366181, Int.ofNat 2284499558056, Int.negSucc 3501223109771,
    Int.negSucc 1223250176481, Int.ofNat 1710052817378, Int.ofNat 772880989512, Int.negSucc 881982997572, Int.negSucc 477107785358, Int.ofNat 537807295877, Int.ofNat 230330052301, Int.negSucc 369576089929,
    Int.negSucc 29700247930, Int.ofNat 221284607077, Int.negSucc 82247466553, Int.negSucc 67380015270, Int.ofNat 73282375057, Int.negSucc 19503446616, Int.negSucc 13068319116, Int.ofNat 17501386979,
    Int.negSucc 7726498654, Int.ofNat 527577836, Int.ofNat 966281016, Int.negSucc 1109258598, Int.ofNat 522092293, Int.negSucc 177691014, Int.ofNat 69707657, Int.negSucc 10350328,
    Int.ofNat 4742551, Int.negSucc 233323, Int.ofNat 156827, Int.ofNat 3745, Int.negSucc 6796, Int.ofNat 1237, Int.negSucc 2227, Int.ofNat 131,
    Int.negSucc 239, Int.ofNat 6, Int.negSucc 11, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 76862613813588, Int.negSucc 153268578835842, Int.ofNat 152586569636704, Int.negSucc 149857990863618, Int.ofNat 144604024185462, Int.negSucc 134128722230496, Int.ofNat 117144116535303, Int.negSucc 91158717580995,
    Int.ofNat 55637222626658, Int.negSucc 11052038362579, Int.negSucc 39200392884334, Int.ofNat 88081812430860, Int.negSucc 126274060182961, Int.ofNat 141477239318506, Int.negSucc 125476970085005, Int.ofNat 74929084076466,
    Int.negSucc 936090712720, Int.negSucc 74207398546748, Int.ofNat 119337695995483, Int.negSucc 110375588054003, Int.ofNat 47712436720534, Int.ofNat 37907000175855, Int.negSucc 93760961880380, Int.ofNat 83307562015692,
    Int.negSucc 15226633396624, Int.negSucc 55028113900873, Int.ofNat 68140376092239, Int.negSucc 19927593219657, Int.negSucc 36171061581741, Int.ofNat 43558145862383, Int.negSucc 4081110123623, Int.negSucc 27601719301887,
    Int.ofNat 18249247889271, Int.ofNat 8645903395108, Int.negSucc 15414736546292, Int.ofNat 228154941463, Int.ofNat 9184373514163, Int.negSucc 1952257813369, Int.negSucc 4794876692451, Int.ofNat 1316889631495,
    Int.ofNat 2478151785187, Int.negSucc 594275653473, Int.negSucc 1365510399192, Int.ofNat 264285704398, Int.ofNat 802621331134, Int.negSucc 201068503024, Int.negSucc 457239835041, Int.ofNat 219169246069,
    Int.ofNat 193809242503, Int.negSucc 192738363515, Int.negSucc 6109126277, Int.ofNat 91082982594, Int.negSucc 54382093145, Int.negSucc 895969396, Int.ofNat 21861222594, Int.negSucc 13274347114,
    Int.ofNat 3289888043, Int.ofNat 472032079, Int.negSucc 1517085033, Int.ofNat 790060037, Int.negSucc 318162285, Int.ofNat 124268915, Int.negSucc 21203989, Int.ofNat 9422359,
    Int.negSucc 537790, Int.ofNat 364057, Int.ofNat 3226, Int.negSucc 6044, Int.ofNat 2079, Int.negSucc 3736, Int.ofNat 263, Int.negSucc 484,
    Int.ofNat 14, Int.negSucc 27, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3413436253760, Int.ofNat 4263083488539, Int.ofNat 1698658517307, Int.negSucc 12747950632439, Int.ofNat 26961377532863, Int.negSucc 45509846708638, Int.ofNat 65580184921228, Int.negSucc 86806319108205,
    Int.ofNat 104699988915299, Int.negSucc 116596358564410, Int.ofNat 116959363944822, Int.negSucc 102434166255540, Int.ofNat 70848517312127, Int.negSucc 23956633712474, Int.negSucc 29751531062448, Int.ofNat 78418712849254,
    Int.negSucc 104249270429022, Int.ofNat 96369539187143, Int.negSucc 51462538620236, Int.negSucc 14004238311670, Int.ofNat 70547309631132, Int.negSucc 87899960014309, Int.ofNat 52879077800857, Int.ofNat 11321485098201,
    Int.negSucc 61428467807826, Int.ofNat 59846843511760, Int.negSucc 10937385824627, Int.negSucc 37736520798676, Int.ofNat 43558145862383, Int.negSucc 6753119390838, Int.negSucc 27811229635076, Int.ofNat 23123387107507,
    Int.ofNat 4737070975016, Int.negSucc 17973824723960, Int.ofNat 6068242380018, Int.ofNat 9214790575451, Int.negSucc 7013253179974, Int.negSucc 3919596682068, Int.ofNat 4693345043746, Int.ofNat 1720438361354,
    Int.negSucc 2561065875960, Int.negSucc 914887210978, Int.ofNat 1345255228093, Int.ofNat 529823710547, Int.negSucc 773242280991, Int.negSucc 246106318632, Int.ofNat 486126943054, Int.ofNat 18282934990,
    Int.negSucc 269979686855, Int.ofNat 107045539202, Int.ofNat 76692487268, Int.negSucc 93882820609, Int.ofNat 23755247061, Int.ofNat 20776040944, Int.negSucc 19486737193, Int.ofNat 8046889390,
    Int.negSucc 853309057, Int.negSucc 1833742271, Int.ofNat 1119811755, Int.negSucc 540278311, Int.ofNat 211389769, Int.negSucc 41382287, Int.ofNat 17841471, Int.negSucc 1165351,
    Int.ofNat 779544, Int.negSucc 270, Int.negSucc 185, Int.ofNat 3265, Int.negSucc 5845, Int.ofNat 501, Int.negSucc 926, Int.ofNat 32,
    Int.negSucc 61, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 46790389890564, Int.ofNat 93971820884164, Int.negSucc 94073425117491, Int.ofNat 94348292953417, Int.negSucc 92919722366978, Int.ofNat 89860360622021, Int.negSucc 82455500062605, Int.ofNat 70909041823015,
    Int.negSucc 52351670402082, Int.ofNat 28450392288105, Int.ofNat 1869964811387, Int.negSucc 33483146873517, Int.ofNat 63379976796114, Int.negSucc 82938253209394, Int.ofNat 86586247792862, Int.negSucc 69099878698908,
    Int.ofNat 31599782024703, Int.ofNat 15840555715298, Int.negSucc 58486723308160, Int.ofNat 75849969803348, Int.negSucc 59436359748292, Int.ofNat 13508013362618, Int.ofNat 37030943040656, Int.negSucc 60819343316995,
    Int.ofNat 43408174686425, Int.ofNat 3541541199637, Int.negSucc 40702607177093, Int.ofNat 38604644518243, Int.negSucc 4081110123623, Int.negSucc 27811229635076, Int.ofNat 24799512824777, Int.ofNat 2846690946263,
    Int.negSucc 18995100332995, Int.ofNat 9815720690413, Int.ofNat 7775552973793, Int.negSucc 10610798522530, Int.negSucc 1396105109949, Int.ofNat 7223184037655, Int.negSucc 490639422471, Int.negSucc 4077415924183,
    Int.ofNat 567540745246, Int.ofNat 2168731956710, Int.negSucc 367971905757, Int.negSucc 1164468429635, Int.ofNat 291212902811, Int.ofNat 610524996916, Int.negSucc 290559653409, Int.negSucc 247364631960,
    Int.ofNat 247436649214, Int.ofNat 12434964027, Int.negSucc 122647574968, Int.ofNat 60981414634, Int.ofNat 9562271952, Int.negSucc 24556677762, Int.ofNat 15025196759, Int.negSucc 3449448643,
    Int.negSucc 1826867638, Int.ofNat 1475900563, Int.negSucc 870353053, Int.ofNat 343547536, Int.negSucc 77029207, Int.ofNat 32254150, Int.negSucc 2392841, Int.ofNat 1568456,
    Int.negSucc 9863, Int.ofNat 16178, Int.ofNat 4780, Int.negSucc 8494, Int.ofNat 900, Int.negSucc 1669, Int.ofNat 69, Int.negSucc 131,
    Int.ofNat 1, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5996646565316, Int.negSucc 10516276602324, Int.ofNat 7345739556097, Int.negSucc 1210923127307, Int.negSucc 6698114952605, Int.ofNat 17275487117598, Int.negSucc 29176409073799, Int.ofNat 42210093722608,
    Int.negSucc 54519946840613, Int.ofNat 64142425480489, Int.negSucc 68841253540045, Int.ofNat 65320411884623, Int.negSucc 52789248527566, Int.ofNat 29596299356943, Int.negSucc 97871397121, Int.negSucc 31554218687062,
    Int.ofNat 55014044097616, Int.negSucc 62606646694381, Int.ofNat 48553151526514, Int.negSucc 15503664269772, Int.negSucc 22965625029962, Int.ofNat 49910472541332, Int.negSucc 48476408580434, Int.ofNat 19639613331813,
    Int.ofNat 19022637837965, Int.negSucc 41086094724463, Int.ofNat 29520041081456, Int.ofNat 2954031482957, Int.negSucc 27601719301887, Int.ofNat 23123387107507, Int.ofNat 2846690946263, Int.negSucc 19258496593563,
    Int.ofNat 11270536360156, Int.ofNat 6363132827666, Int.negSucc 11955156925520, Int.ofNat 1353369360814, Int.ofNat 7848398953513, Int.negSucc 3185435313842, Int.negSucc 4228181241916, Int.ofNat 2534423105752,
    Int.ofNat 2123545034710, Int.negSucc 1599408662932, Int.negSucc 1035602190725, Int.ofNat 989720088619, Int.ofNat 436980509839, Int.negSucc 633954689446, Int.negSucc 73366293169, Int.ofNat 361684830282,
    Int.negSucc 107604939363, Int.negSucc 119536638868, Int.ofNat 105820357632, Int.negSucc 16112322421, Int.negSucc 25593652397, Int.ofNat 23868262533, Int.negSucc 7760498793, Int.negSucc 1145145736,
    Int.ofNat 1785270874, Int.negSucc 1330313542, Int.ofNat 534111913, Int.negSucc 136893305, Int.ofNat 55743076, Int.negSucc 4675878, Int.ofNat 2993554, Int.negSucc 30599,
    Int.ofNat 51913, Int.ofNat 6488, Int.negSucc 11400, Int.ofNat 1528, Int.negSucc 2834, Int.ofNat 139, Int.negSucc 267, Int.ofNat 4,
    Int.negSucc 8, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 24832510872818, Int.negSucc 50102339926444, Int.ofNat 50159553745272, Int.negSucc 50771536969852, Int.ofNat 50349957031045, Int.negSucc 49505062929378, Int.ofNat 46373300729945, Int.negSucc 41326625430018,
    Int.ofNat 32636115159706, Int.negSucc 20878553009936, Int.ofNat 5521722664202, Int.ofNat 11754321798013, Int.negSucc 28907313900393, Int.ofNat 42710415332435, Int.negSucc 48818470733149, Int.ofNat 44798079990217,
    Int.negSucc 28564297239477, Int.ofNat 4058928085641, Int.ofNat 22635079756442, Int.negSucc 40838560367744, Int.ofNat 41955552308920, Int.negSucc 24150762354744, Int.negSucc 5623449481847, Int.ofNat 30157632290413,
    Int.negSucc 35029198219598, Int.ofNat 16558321221566, Int.ofNat 11806774070215, Int.negSucc 26979598884855, Int.ofNat 18249247889271, Int.ofNat 4737070975016, Int.negSucc 18995100332995, Int.ofNat 11270536360156,
    Int.ofNat 5825853168821, Int.negSucc 12002354820374, Int.ofNat 3207827459899, Int.ofNat 6929493827471, Int.negSucc 5304520246459, Int.negSucc 2895031801758, Int.ofNat 4175560867198, Int.ofNat 971392141852,
    Int.negSucc 2636178875484, Int.negSucc 219891555203, Int.ofNat 1543051696578, Int.negSucc 102839040856, Int.negSucc 852739781734, Int.ofNat 258952754843, Int.ofNat 380414805538, Int.negSucc 269947568811,
    Int.negSucc 63352216278, Int.ofNat 147459131514, Int.negSucc 58524498771, Int.negSucc 18897689501, Int.ofNat 33396851444, Int.negSucc 14125965277, Int.ofNat 665647567, Int.ofNat 1930894260,
    Int.negSucc 1929371245, Int.ofNat 795445689, Int.negSucc 232490512, Int.ofNat 92201198, Int.negSucc 8716870, Int.ofNat 5447016, Int.negSucc 70202, Int.ofNat 120982,
    Int.ofNat 8101, Int.negSucc 14017, Int.ofNat 2450, Int.negSucc 4531, Int.ofNat 267, Int.negSucc 515, Int.ofNat 9, Int.negSucc 18,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2800705273829, Int.ofNat 5308747386006, Int.negSucc 3361413138426, Int.ofNat 820045254265, Int.ofNat 3433677371180, Int.negSucc 8175113209443, Int.ofNat 14441924256123, Int.negSucc 20588468884194,
    Int.ofNat 27272342839712, Int.negSucc 32264303392413, Int.ofNat 35583945845396, Int.negSucc 34836785394202, Int.ofNat 29760334230891, Int.negSucc 19415779000609, Int.ofNat 4673933534952, Int.ofNat 11654684766105,
    Int.negSucc 26464259711536, Int.ofNat 33768651180291, Int.negSucc 31264605723949, Int.ofNat 17036078976505, Int.ofNat 3734851790837, Int.negSucc 22590863520790, Int.ofNat 30517619994340, Int.negSucc 21272732738101,
    Int.ofNat 890223079503, Int.ofNat 18863949806498, Int.negSucc 24065091357217, Int.ofNat 10589556009246, Int.ofNat 8645903395108, Int.negSucc 17973824723960, Int.ofNat 9815720690413, Int.ofNat 6363132827666,
    Int.negSucc 12002354820374, Int.ofNat 3824441231136, Int.ofNat 5863053566569, Int.negSucc 6429348542142, Int.negSucc 884512716912, Int.ofNat 5013553757429, Int.negSucc 972245289401, Int.negSucc 3054696683115,
    Int.ofNat 1170518077064, Int.ofNat 1662429832335, Int.negSucc 946419322650, Int.negSucc 793194499892, Int.ofNat 700101815803, Int.ofNat 242955239281, Int.negSucc 441296953103, Int.ofNat 59545581385,
    Int.ofNat 170666194187, Int.negSucc 116383843761, Int.negSucc 648007817, Int.ofNat 41563818890, Int.negSucc 22657206720, Int.ofNat 4106026230, Int.ofNat 1754677228, Int.negSucc 2654974864,
    Int.ofNat 1136443119, Int.negSucc 377678745, Int.ofNat 146114952, Int.negSucc 15524549, Int.ofNat 9474179, Int.negSucc 139921, Int.ofNat 244633, Int.ofNat 9173,
    Int.negSucc 15586, Int.ofNat 3706, Int.negSucc 6800, Int.ofNat 485, Int.negSucc 945, Int.ofNat 20, Int.negSucc 40, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11864871574059, Int.ofNat 23817574578244, Int.negSucc 23904031428453, Int.ofNat 23974458635819, Int.negSucc 23860100294548, Int.ofNat 23149366511245, Int.negSucc 21900155481185, Int.ofNat 19159633606901,
    Int.negSucc 15526702186698, Int.ofNat 9597324677570, Int.negSucc 2967467941701, Int.negSucc 5716513045499, Int.ofNat 13500453681987, Int.negSucc 20970447972641, Int.ofNat 24419051002679, Int.negSucc 23705945152056,
    Int.ofNat 17045758489781, Int.negSucc 5259390644337, Int.negSucc 8041302617165, Int.ofNat 19949971105305, Int.negSucc 23428902811617, Int.ofNat 17936444822188, Int.negSucc 3646253307813, Int.negSucc 12351241543918,
    Int.ofNat 20158740279225, Int.negSucc 16382693834904, Int.ofNat 1304658866010, Int.ofNat 13000505812432, Int.negSucc 15414736546292, Int.ofNat 6068242380018, Int.ofNat 7775552973793, Int.negSucc 11955156925520,
    Int.ofNat 3207827459899, Int.ofNat 5863053566569, Int.negSucc 6744380261223, Int.ofNat 567502760188, Int.ofNat 5184806861480, Int.negSucc 2973279771815, Int.negSucc 2831077673274, Int.ofNat 2784499605785,
    Int.ofNat 1255450499762, Int.negSucc 1923767998877, Int.negSucc 386367421601, Int.ofNat 1160770204933, Int.negSucc 75627477354, Int.negSucc 578073009021, Int.ofNat 248838311831, Int.ofNat 159728683541,
    Int.negSucc 184303696067, Int.ofNat 32084260776, Int.ofNat 45720958578, Int.negSucc 33138935850, Int.ofNat 9625559948, Int.ofNat 1073886993, Int.negSucc 3466075323, Int.ofNat 1559953795,
    Int.negSucc 587393175, Int.ofNat 222097803, Int.negSucc 26437263, Int.ofNat 15775003, Int.negSucc 255324, Int.ofNat 453983, Int.ofNat 9154, Int.negSucc 15323,
    Int.ofNat 5282, Int.negSucc 9557, Int.ofNat 840, Int.negSucc 1647, Int.ofNat 41, Int.negSucc 82, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 133521357088, Int.negSucc 617054145345, Int.negSucc 694384159650, Int.ofNat 1317931438522, Int.negSucc 3579605687699, Int.ofNat 5152511521422, Int.negSucc 8166562201825, Int.ofNat 10368304260457,
    Int.negSucc 13367470109942, Int.ofNat 15181692644240, Int.negSucc 16483102413043, Int.ofNat 16064063260836, Int.negSucc 13459148062677, Int.ofNat 9140552453507, Int.negSucc 1969416757912, Int.negSucc 5058111596462,
    Int.ofNat 12734668617367, Int.negSucc 16405471033602, Int.ofNat 16353077580932, Int.negSucc 10499626634619, Int.ofNat 311857109538, Int.ofNat 9438188056796, Int.negSucc 16290622571461, Int.ofNat 13917257781870,
    Int.negSucc 4821000999393, Int.negSucc 6777600915474, Int.ofNat 14359092796992, Int.negSucc 10464497472913, Int.ofNat 228154941463, Int.ofNat 9214790575451, Int.negSucc 10610798522530, Int.ofNat 1353369360814,
    Int.ofNat 6929493827471, Int.negSucc 6429348542142, Int.ofNat 567502760188, Int.ofNat 5159004662770, Int.negSucc 4228585108249, Int.negSucc 2352394193427, Int.ofNat 4179452048452, Int.ofNat 507917621583,
    Int.negSucc 2831509386898, Int.ofNat 300922287790, Int.ofNat 1550587794720, Int.negSucc 547493148627, Int.negSucc 643549758616, Int.ofNat 488107168888, Int.ofNat 104034732703, Int.negSucc 253791190285,
    Int.ofNat 80251394728, Int.ofNat 43225100279, Int.negSucc 44999781524, Int.ofNat 17500219803, Int.negSucc 287284091, Int.negSucc 4292381302, Int.ofNat 2060719289, Int.negSucc 875425900,
    Int.ofNat 324173410, Int.negSucc 43073464, Int.ofNat 25167104, Int.negSucc 436652, Int.ofNat 792268, Int.ofNat 7493, Int.negSucc 12727, Int.ofNat 7083,
    Int.negSucc 12523, Int.ofNat 1382, Int.negSucc 2725, Int.ofNat 80, Int.negSucc 163, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4986549342612, Int.negSucc 9832366005756, Int.ofNat 9958216289242, Int.negSucc 9686459191410, Int.ofNat 9692475430827, Int.negSucc 8959329087640, Int.ofNat 8525302163183, Int.negSucc 6844905933683,
    Int.ofNat 5531871992354, Int.negSucc 2519023167822, Int.ofNat 120829216384, Int.ofNat 3905159887484, Int.negSucc 6693119506055, Int.ofNat 9963444001724, Int.negSucc 11077609122245, Int.ofNat 10603587390263,
    Int.negSucc 7776590278961, Int.ofNat 2190274868885, Int.ofNat 3442283714189, Int.negSucc 9599645552525, Int.ofNat 11462272898361, Int.negSucc 9734354646144, Int.ofNat 3479539436621, Int.ofNat 5102530413576,
    Int.negSucc 10021261987735, Int.ofNat 10469437480035, Int.negSucc 3658471115157, Int.negSucc 5317376592882, Int.ofNat 9184373514163, Int.negSucc 7013253179974, Int.negSucc 1396105109949, Int.ofNat 7848398953513,
    Int.negSucc 5304520246459, Int.negSucc 884512716912, Int.ofNat 5184806861480, Int.negSucc 4228585108249, Int.negSucc 2117942026489, Int.ofNat 4980268889929, Int.negSucc 196579948922, Int.negSucc 3507388861837,
    Int.ofNat 1074329582693, Int.ofNat 1817046668358, Int.negSucc 1093380285282, Int.negSucc 625155710572, Int.ofNat 748145502487, Int.ofNat 3381595338, Int.negSucc 315649570148, Int.ofNat 142017687177,
    Int.ofNat 32270682469, Int.negSucc 57380865118, Int.ofNat 27713542245, Int.negSucc 2453888593, Int.negSucc 5042536949, Int.ofNat 2624455263, Int.negSucc 1251382006, Int.ofNat 454879145,
    Int.negSucc 67172903, Int.ofNat 38497440, Int.negSucc 708153, Int.ofNat 1315355, Int.ofNat 3760, Int.negSucc 7899, Int.ofNat 8923, Int.negSucc 15209,
    Int.ofNat 2164, Int.negSucc 4281, Int.ofNat 149, Int.negSucc 308, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 789451186681, Int.negSucc 1152820400763, Int.ofNat 1931938498568, Int.negSucc 1870958862447, Int.ofNat 2964565246230, Int.negSucc 3251136005620, Int.ofNat 4519976721918, Int.negSucc 5026479475231,
    Int.ofNat 6099002336431, Int.negSucc 6462478459641, Int.ofNat 6643956586060, Int.negSucc 6236132558058, Int.ofNat 4715704280042, Int.negSucc 3001111099016, Int.negSucc 323333758812, Int.ofNat 2864333627418,
    Int.negSucc 6195284555733, Int.ofNat 7352144481307, Int.negSucc 7226763261889, Int.ofNat 4696142345915, Int.ofNat 69380741025, Int.negSucc 4246497877613, Int.ofNat 7987916617171, Int.negSucc 7214431404079,
    Int.ofNat 3229359600295, Int.ofNat 2384817941037, Int.negSucc 7499572842432, Int.ofNat 6659295366181, Int.negSucc 1952257813369, Int.negSucc 3919596682068, Int.ofNat 7223184037655, Int.negSucc 3185435313842,
    Int.negSucc 2895031801758, Int.ofNat 5013553757429, Int.negSucc 2973279771815, Int.negSucc 2352394193427, Int.ofNat 4980268889929, Int.negSucc 482960820659, Int.negSucc 3861486874274, Int.ofNat 1681064881536,
    Int.ofNat 1960482590277, Int.negSucc 1602432718237, Int.negSucc 542728530077, Int.ofNat 994249371366, Int.negSucc 129291962870, Int.negSucc 362928889220, Int.ofNat 212532543707, Int.ofNat 12700918102,
    Int.negSucc 69297519493, Int.ofNat 39876997257, Int.negSucc 5452358425, Int.negSucc 5621718452, Int.ofNat 3228492424, Int.negSucc 1717257190, Int.ofNat 614335210, Int.negSucc 100307214,
    Int.ofNat 56499457, Int.negSucc 1095727, Int.ofNat 2088568, Int.negSucc 2264, Int.negSucc 1684, Int.ofNat 10539, Int.negSucc 16972, Int.ofNat 3221,
    Int.negSucc 6376, Int.ofNat 266, Int.negSucc 558, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1693752726108, Int.ofNat 3229970626826, Int.negSucc 3327345251899, Int.ofNat 3049270696416, Int.negSucc 3074163143523, Int.ofNat 2550715832448, Int.negSucc 2422649232749, Int.ofNat 1501372314459,
    Int.negSucc 1109623310544, Int.negSucc 278655697126, Int.ofNat 958309052243, Int.negSucc 2580779687304, Int.ofNat 3281529992654, Int.negSucc 4378433493476, Int.ofNat 4423923369047, Int.negSucc 3880557908808,
    Int.ofNat 2601472320655, Int.negSucc 54708197456, Int.negSucc 2017276230782, Int.ofNat 4608634874204, Int.negSucc 5081611515167, Int.ofNat 4217351421350, Int.negSucc 1511985130616, Int.negSucc 2552539570094,
    Int.ofNat 4777580752653, Int.negSucc 5409382535202, Int.ofNat 2424439066777, Int.ofNat 2284499558056, Int.negSucc 4794876692451, Int.ofNat 4693345043746, Int.negSucc 490639422471, Int.negSucc 4228181241916,
    Int.ofNat 4175560867198, Int.negSucc 972245289401, Int.negSucc 2831077673274, Int.ofNat 4179452048452, Int.negSucc 196579948922, Int.negSucc 3861486874274, Int.ofNat 1910497708479, Int.ofNat 2016018066070,
    Int.negSucc 1962905697098, Int.negSucc 441948732937, Int.ofNat 1194172984130, Int.negSucc 269407966696, Int.negSucc 393118034824, Int.ofNat 284437300747, Int.negSucc 13512551214, Int.negSucc 79848532789,
    Int.ofNat 53218910151, Int.negSucc 9171253700, Int.negSucc 5955507379, Int.ofNat 3843983592, Int.negSucc 2264362590, Int.ofNat 799477585, Int.negSucc 143471838, Int.ofNat 79607820,
    Int.negSucc 1622456, Int.ofNat 3178091, Int.negSucc 10599, Int.ofNat 4518, Int.ofNat 11656, Int.negSucc 17172, Int.ofNat 4555, Int.negSucc 8986,
    Int.ofNat 456, Int.negSucc 970, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 701862130744, Int.ofNat 1133267211339, Int.negSucc 1501360179229, Int.ofNat 1336014510320, Int.negSucc 1771705961467, Int.ofNat 1700369716260, Int.negSucc 2125865558677, Int.ofNat 2101375531025,
    Int.negSucc 2356130718600, Int.ofNat 2268791516571, Int.negSucc 2104114576616, Int.ofNat 1789539781546, Int.negSucc 976866106168, Int.ofNat 338192616592, Int.ofNat 1028042828143, Int.negSucc 1752542361841,
    Int.ofNat 2891108508729, Int.negSucc 2972116986613, Int.ofNat 2618072111615, Int.negSucc 1432528222854, Int.negSucc 674057819396, Int.ofNat 2212826056334, Int.negSucc 3705531458961, Int.ofNat 3177025272628,
    Int.negSucc 1293975094458, Int.negSucc 1191957421493, Int.ofNat 3745331755406, Int.negSucc 3501223109771, Int.ofNat 1316889631495, Int.ofNat 1720438361354, Int.negSucc 4077415924183, Int.ofNat 2534423105752,
    Int.ofNat 971392141852, Int.negSucc 3054696683115, Int.ofNat 2784499605785, Int.ofNat 507917621583, Int.negSucc 3507388861837, Int.ofNat 1681064881536, Int.ofNat 2016018066070, Int.negSucc 2093020488000,
    Int.negSucc 374585868780, Int.ofNat 1323640205827, Int.negSucc 386620217764, Int.negSucc 408472924454, Int.ofNat 349028949922, Int.negSucc 42373147506, Int.negSucc 88399231822, Int.ofNat 66654014526,
    Int.negSucc 13344673547, Int.negSucc 6013367357, Int.ofNat 4439221916, Int.negSucc 2871453707, Int.ofNat 1003661112, Int.negSucc 196618537, Int.ofNat 107760190, Int.negSucc 2302187,
    Int.ofNat 4636426, Int.negSucc 21155, Int.ofNat 9331, Int.ofNat 12069, Int.negSucc 15421, Int.ofNat 6116, Int.negSucc 11954, Int.ofNat 748,
    Int.negSucc 1616, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 334992155343, Int.negSucc 577830165048, Int.ofNat 626227078223, Int.negSucc 465224472668, Int.ofNat 478300114390, Int.negSucc 211729025794, Int.ofNat 183888563225, Int.ofNat 218466423461,
    Int.negSucc 293470381007, Int.ofNat 813414251468, Int.negSucc 910772714355, Int.ofNat 1415828526102, Int.negSucc 1435348293443, Int.ofNat 1636293309459, Int.negSucc 1400266928018, Int.ofNat 963412860715,
    Int.negSucc 371240827225, Int.negSucc 681085814363, Int.ofNat 1318499424026, Int.negSucc 2148894984187, Int.ofNat 2026829329252, Int.negSucc 1412528194984, Int.ofNat 197277116448, Int.ofNat 1536621221888,
    Int.negSucc 2322016125294, Int.ofNat 2451936150588, Int.negSucc 1039459465638, Int.negSucc 1223250176481, Int.ofNat 2478151785187, Int.negSucc 2561065875960, Int.ofNat 567540745246, Int.ofNat 2123545034710,
    Int.negSucc 2636178875484, Int.ofNat 1170518077064, Int.ofNat 1255450499762, Int.negSucc 2831509386898, Int.ofNat 1074329582693, Int.ofNat 1960482590277, Int.negSucc 1962905697098, Int.negSucc 374585868780,
    Int.ofNat 1368338479383, Int.negSucc 453396040507, Int.negSucc 414217779702, Int.ofNat 397808720274, Int.negSucc 68620505256, Int.negSucc 94667123431, Int.ofNat 78923520943, Int.negSucc 17569218475,
    Int.negSucc 5823337629, Int.ofNat 4983275342, Int.negSucc 3504814731, Int.ofNat 1216790036, Int.negSucc 258236213, Int.ofNat 140229737, Int.negSucc 3132251, Int.ofNat 6483697,
    Int.negSucc 33881, Int.ofNat 12183, Int.ofNat 11742, Int.negSucc 11844, Int.ofNat 7786, Int.negSucc 14955, Int.ofNat 1179, Int.negSucc 2586,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 371347623887, Int.negSucc 617022087156, Int.ofNat 750753668361, Int.negSucc 636345007458, Int.ofNat 763248507272, Int.negSucc 654922693060, Int.ofNat 742104103032, Int.negSucc 626389864587,
    Int.ofNat 618608421434, Int.negSucc 474774409421, Int.ofNat 305542521916, Int.negSucc 118007778772, Int.negSucc 241983494977, Int.ofNat 446135279437, Int.negSucc 894472739697, Int.ofNat 991527240274,
    Int.negSucc 1220138178968, Int.ofNat 1003742428098, Int.negSucc 643726043549, Int.ofNat 58692630252, Int.ofNat 798675759010, Int.negSucc 1272035301387, Int.ofNat 1656558389897, Int.negSucc 1204354278228,
    Int.ofNat 231549786707, Int.ofNat 860133233955, Int.negSucc 1908801055469, Int.ofNat 1710052817378, Int.negSucc 594275653473, Int.negSucc 914887210978, Int.ofNat 2168731956710, Int.negSucc 1599408662932,
    Int.negSucc 219891555203, Int.ofNat 1662429832335, Int.negSucc 1923767998877, Int.ofNat 300922287790, Int.ofNat 1817046668358, Int.negSucc 1602432718237, Int.negSucc 441948732937, Int.ofNat 1323640205827,
    Int.negSucc 453396040507, Int.negSucc 415439071330, Int.ofNat 424050982981, Int.negSucc 86987087759, Int.negSucc 98676362538, Int.ofNat 88777098004, Int.negSucc 21357575339, Int.negSucc 5470971493,
    Int.ofNat 5449071301, Int.negSucc 4120695604, Int.ofNat 1426033671, Int.negSucc 325117614, Int.ofNat 175537805, Int.negSucc 4087246, Int.ofNat 8689049, Int.negSucc 48827,
    Int.ofNat 13917, Int.ofNat 10860, Int.negSucc 7239, Int.ofNat 9388, Int.negSucc 17496, Int.ofNat 1783, Int.negSucc 3974, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 105316599352, Int.negSucc 247434920995, Int.ofNat 230107212042, Int.negSucc 294461674214, Int.ofNat 287878836962, Int.negSucc 385113140566, Int.ofNat 378862891129, Int.negSucc 504865425893,
    Int.ofNat 483558826715, Int.negSucc 612774846338, Int.ofNat 551970471304, Int.negSucc 624950264138, Int.ofNat 492140488774, Int.negSucc 421557385426, Int.ofNat 196952385860, Int.ofNat 73260660041,
    Int.negSucc 339939408424, Int.ofNat 709084629882, Int.negSucc 834114004401, Int.ofNat 963656273968, Int.negSucc 701162930608, Int.ofNat 262385512937, Int.ofNat 323409932335, Int.negSucc 1003611505536,
    Int.ofNat 1204816708020, Int.negSucc 1058239230583, Int.ofNat 300798338990, Int.ofNat 772880989512, Int.negSucc 1365510399192, Int.ofNat 1345255228093, Int.negSucc 367971905757, Int.negSucc 1035602190725,
    Int.ofNat 1543051696578, Int.negSucc 946419322650, Int.negSucc 386367421601, Int.ofNat 1550587794720, Int.negSucc 1093380285282, Int.negSucc 542728530077, Int.ofNat 1194172984130, Int.negSucc 386620217764,
    Int.negSucc 414217779702, Int.ofNat 424050982981, Int.negSucc 93586081455, Int.negSucc 100605725452, Int.ofNat 95159758751, Int.negSucc 24221117317, Int.negSucc 5080193174, Int.ofNat 5815303061,
    Int.negSucc 4669976974, Int.ofNat 1617060183, Int.negSucc 392440779, Int.ofNat 211489438, Int.negSucc 5116115, Int.ofNat 11158058, Int.negSucc 66044, Int.ofNat 16780,
    Int.ofNat 9818, Int.negSucc 3034, Int.ofNat 10701, Int.negSucc 18971, Int.ofNat 2590, Int.negSucc 5867, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 125765599316, Int.ofNat 200886473036, Int.negSucc 236808149234, Int.ofNat 172457741418, Int.negSucc 188591889421, Int.ofNat 109343361941, Int.negSucc 96161894254, Int.ofNat 1785748931,
    Int.ofNat 52083964097, Int.negSucc 155520068007, Int.ofNat 254405767157, Int.negSucc 346449530250, Int.ofNat 469891580513, Int.negSucc 507549360745, Int.ofNat 589981396705, Int.negSucc 511769783725,
    Int.ofNat 448899741864, Int.negSucc 217159514902, Int.negSucc 49725540683, Int.ofNat 352584477585, Int.negSucc 673992839154, Int.ofNat 777110424499, Int.negSucc 760345009007, Int.ofNat 405171138238,
    Int.ofNat 135951267877, Int.negSucc 658617626013, Int.ofNat 1049162376991, Int.negSucc 881982997572, Int.ofNat 264285704398, Int.ofNat 529823710547, Int.negSucc 1164468429635, Int.ofNat 989720088619,
    Int.negSucc 102839040856, Int.negSucc 793194499892, Int.ofNat 1160770204933, Int.negSucc 547493148627, Int.negSucc 625155710572, Int.ofNat 994249371366, Int.negSucc 269407966696, Int.negSucc 408472924454,
    Int.ofNat 397808720274, Int.negSucc 86987087759, Int.negSucc 100605725452, Int.ofNat 97369314303, Int.negSucc 25763782045, Int.negSucc 4780190459, Int.ofNat 6066982397, Int.negSucc 5104395314,
    Int.ofNat 1775608782, Int.negSucc 454236008, Int.ofNat 245354245, Int.negSucc 6144361, Int.ofNat 13731691, Int.negSucc 85303, Int.ofNat 23611, Int.ofNat 9104,
    Int.negSucc 944, Int.ofNat 11511, Int.negSucc 18780, Int.ofNat 3614, Int.negSucc 8323, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 188287849679, Int.ofNat 385656203115, Int.negSucc 381110517756, Int.ofNat 396638049766, Int.negSucc 390600742415, Int.ofNat 409784817870, Int.negSucc 391966668771, Int.ofNat 405787703981,
    Int.negSucc 361959939332, Int.ofNat 353873768283, Int.negSucc 269026216342, Int.ofNat 217403369890, Int.negSucc 85133903832, Int.negSucc 24337224176, Int.ofNat 183989658135, Int.negSucc 331173417168,
    Int.ofNat 451825689037, Int.negSucc 552144025974, Int.ofNat 526941088763, Int.negSucc 449159190992, Int.ofNat 211567855258, Int.ofNat 85569165142, Int.negSucc 403562308993, Int.ofNat 672072838204,
    Int.negSucc 701138161266, Int.ofNat 512483877094, Int.negSucc 68613621663, Int.negSucc 477107785358, Int.ofNat 802621331134, Int.negSucc 773242280991, Int.ofNat 291212902811, Int.ofNat 436980509839,
    Int.negSucc 852739781734, Int.ofNat 700101815803, Int.negSucc 75627477354, Int.negSucc 643549758616, Int.ofNat 748145502487, Int.negSucc 129291962870, Int.negSucc 393118034824, Int.ofNat 349028949922,
    Int.negSucc 68620505256, Int.negSucc 98676362538, Int.ofNat 95159758751, Int.negSucc 25763782045, Int.negSucc 4668166357, Int.ofNat 6194946483, Int.negSucc 5383254234, Int.ofNat 1889152732,
    Int.negSucc 504209263, Int.ofNat 274183752, Int.negSucc 7081962, Int.ofNat 16199833, Int.negSucc 105740, Int.ofNat 36408, Int.ofNat 9132, Int.negSucc 2416,
    Int.ofNat 11666, Int.negSucc 16489, Int.ofNat 4846, Int.negSucc 11350, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10423060926, Int.ofNat 1354463551, Int.ofNat 4792477090, Int.ofNat 33267779750, Int.negSucc 43977440288, Int.ofNat 97323210014, Int.negSucc 125474062771, Int.ofNat 190399476832,
    Int.negSucc 233442682238, Int.ofNat 298822577722, Int.negSucc 346063985772, Int.ofNat 389119719786, Int.negSucc 416490597732, Int.ofNat 403330387455, Int.negSucc 374360924126, Int.ofNat 273882573585,
    Int.negSucc 158769432350, Int.negSucc 22743186199, Int.ofNat 202015167049, Int.negSucc 377753536848, Int.ofNat 502409544342, Int.negSucc 511733729169, Int.ofNat 412662337116, Int.negSucc 164104405240,
    Int.negSucc 156628494157, Int.ofNat 454625563685, Int.negSucc 625531205620, Int.ofNat 537807295877, Int.negSucc 201068503024, Int.negSucc 246106318632, Int.ofNat 610524996916, Int.negSucc 633954689446,
    Int.ofNat 258952754843, Int.ofNat 242955239281, Int.negSucc 578073009021, Int.ofNat 488107168888, Int.ofNat 3381595338, Int.negSucc 362928889220, Int.ofNat 284437300747, Int.negSucc 42373147506,
    Int.negSucc 94667123431, Int.ofNat 88777098004, Int.negSucc 24221117317, Int.negSucc 4780190459, Int.ofNat 6194946483, Int.negSucc 5479387495, Int.ofNat 1948397070, Int.negSucc 536778745,
    Int.ofNat 295220550, Int.negSucc 7835983, Int.ofNat 18328396, Int.negSucc 125659, Int.ofNat 54946, Int.ofNat 10062, Int.negSucc 8024, Int.ofNat 11132,
    Int.negSucc 12001, Int.ofNat 6246, Int.negSucc 14881, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 168997614502, Int.negSucc 336757811224, Int.ofNat 336939096717, Int.negSucc 334910710912, Int.ofNat 330022848059, Int.negSucc 323684784475, Int.ofNat 306105332365, Int.negSucc 288296278310,
    Int.ofNat 247920003173, Int.negSucc 209232749385, Int.ofNat 137310922945, Int.negSucc 70705497216, Int.negSucc 31843900073, Int.ofNat 121496261381, Int.negSucc 232092600733, Int.ofNat 315601058159,
    Int.negSucc 382434260356, Int.ofNat 402874031261, Int.negSucc 360584787859, Int.ofNat 262301176279, Int.negSucc 89887577464, Int.negSucc 106746278913, Int.ofNat 307497671771, Int.negSucc 441757049071,
    Int.ofNat 458980530470, Int.negSucc 331541003539, Int.ofNat 75354760975, Int.ofNat 230330052301, Int.negSucc 457239835041, Int.ofNat 486126943054, Int.negSucc 290559653409, Int.negSucc 73366293169,
    Int.ofNat 380414805538, Int.negSucc 441296953103, Int.ofNat 248838311831, Int.ofNat 104034732703, Int.negSucc 315649570148, Int.ofNat 212532543707, Int.negSucc 13512551214, Int.negSucc 88399231822,
    Int.ofNat 78923520943, Int.negSucc 21357575339, Int.negSucc 5080193174, Int.ofNat 6066982397, Int.negSucc 5383254234, Int.ofNat 1948397070, Int.negSucc 548093501, Int.ofNat 306324149,
    Int.negSucc 8325424, Int.ofNat 19895039, Int.negSucc 142671, Int.ofNat 76201, Int.ofNat 11711, Int.negSucc 17057, Int.ofNat 10023, Int.negSucc 5670,
    Int.ofNat 7740, Int.negSucc 18763, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17281502413, Int.negSucc 47227621631, Int.ofNat 47275784263, Int.negSucc 72781366344, Int.ofNat 85120713739, Int.negSucc 122717934371, Int.ofNat 145837817831, Int.negSucc 191961257856,
    Int.ofNat 221172609078, Int.negSucc 266512721219, Int.ofNat 291161374202, Int.negSucc 318254994653, Int.ofNat 320282810227, Int.negSucc 305241937959, Int.ofNat 263411979572, Int.negSucc 187165182590,
    Int.ofNat 92140365317, Int.ofNat 36378915852, Int.negSucc 157226573458, Int.ofNat 277618656739, Int.negSucc 346399602602, Int.ofNat 358729197729, Int.negSucc 287814727758, Int.ofNat 138861312156,
    Int.ofNat 54618926444, Int.negSucc 251245852184, Int.ofNat 368548354713, Int.negSucc 369576089929, Int.ofNat 219169246069, Int.ofNat 18282934990, Int.negSucc 247364631960, Int.ofNat 361684830282,
    Int.negSucc 269947568811, Int.ofNat 59545581385, Int.ofNat 159728683541, Int.negSucc 253791190285, Int.ofNat 142017687177, Int.ofNat 12700918102, Int.negSucc 79848532789, Int.ofNat 66654014526,
    Int.negSucc 17569218475, Int.negSucc 5470971493, Int.ofNat 5815303061, Int.negSucc 5104395314, Int.ofNat 1889152732, Int.negSucc 536778745, Int.ofNat 306324149, Int.negSucc 8495095,
    Int.ofNat 20725986, Int.negSucc 154215, Int.ofNat 95065, Int.ofNat 13587, Int.negSucc 27551, Int.ofNat 8597, Int.ofNat 1675, Int.ofNat 9222,
    Int.negSucc 22756, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 132466482231, Int.ofNat 260742822328, Int.negSucc 263573904052, Int.ofNat 257993184215, Int.negSucc 256731826255, Int.ofNat 247055993981, Int.negSucc 236300701602, Int.ofNat 217523034348,
    Int.negSucc 190069844085, Int.ofNat 156264135154, Int.negSucc 105877762192, Int.ofNat 53722456704, Int.ofNat 19123905311, Int.negSucc 84113664831, Int.ofNat 164307935147, Int.negSucc 221049999841,
    Int.ofNat 274226528819, Int.negSucc 286552211235, Int.ofNat 269318980012, Int.negSucc 205653158971, Int.ofNat 100722193861, Int.ofNat 24372250499, Int.negSucc 162220083770, Int.ofNat 257998679083,
    Int.negSucc 304979333030, Int.ofNat 258646321606, Int.negSucc 138549899563, Int.negSucc 29700247930, Int.ofNat 193809242503, Int.negSucc 269979686855, Int.ofNat 247436649214, Int.negSucc 107604939363,
    Int.negSucc 63352216278, Int.ofNat 170666194187, Int.negSucc 184303696067, Int.ofNat 80251394728, Int.ofNat 32270682469, Int.negSucc 69297519493, Int.ofNat 53218910151, Int.negSucc 13344673547,
    Int.negSucc 5823337629, Int.ofNat 5449071301, Int.negSucc 4669976974, Int.ofNat 1775608782, Int.negSucc 504209263, Int.ofNat 295220550, Int.negSucc 8325424, Int.ofNat 20725986,
    Int.negSucc 158312, Int.ofNat 106196, Int.ofNat 15063, Int.negSucc 36798, Int.ofNat 7201, Int.ofNat 8860, Int.ofNat 10567, Int.negSucc 26549,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4766647213, Int.ofNat 18007278053, Int.negSucc 18715530431, Int.ofNat 36691878409, Int.negSucc 46125569068, Int.ofNat 73420862301, Int.negSucc 90425859234, Int.ofNat 125050336541,
    Int.negSucc 146380786083, Int.ofNat 182511715543, Int.negSucc 201038682356, Int.ofNat 227206827181, Int.negSucc 231061675917, Int.ofNat 230822172203, Int.negSucc 206084026176, Int.ofNat 164574317160,
    Int.negSucc 104366268865, Int.ofNat 22522307457, Int.ofNat 58504232578, Int.negSucc 148310066167, Int.ofNat 205661380127, Int.negSucc 242281722572, Int.ofNat 221915661879, Int.negSucc 159071034126,
    Int.ofNat 55914211490, Int.ofNat 68298660073, Int.negSucc 163783773662, Int.ofNat 221284607077, Int.negSucc 192738363515, Int.ofNat 107045539202, Int.ofNat 12434964027, Int.negSucc 119536638868,
    Int.ofNat 147459131514, Int.negSucc 116383843761, Int.ofNat 32084260776, Int.ofNat 43225100279, Int.negSucc 57380865118, Int.ofNat 39876997257, Int.negSucc 9171253700, Int.negSucc 6013367357,
    Int.ofNat 4983275342, Int.negSucc 4120695604, Int.ofNat 1617060183, Int.negSucc 454236008, Int.ofNat 274183752, Int.negSucc 7835983, Int.ofNat 19895039, Int.negSucc 154215,
    Int.ofNat 106196, Int.ofNat 15622, Int.negSucc 42209, Int.ofNat 6187, Int.ofNat 14595, Int.ofNat 11646, Int.negSucc 29799, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 96954940067, Int.negSucc 189186741867, Int.ofNat 194198804657, Int.negSucc 189704113526, Int.ofNat 193198226422, Int.negSucc 187086849647, Int.ofNat 185340004695, Int.negSucc 174161453589,
    Int.ofNat 161881102299, Int.negSucc 141317744557, Int.ofNat 113128284834, Int.negSucc 80016332792, Int.ofNat 33886564149, Int.ofNat 10032861117, Int.negSucc 67559557503, Int.ofNat 111228007373,
    Int.negSucc 160807750896, Int.ofNat 182898057632, Int.negSucc 195724703744, Int.ofNat 173857379444, Int.negSucc 129508364328, Int.ofNat 62298907921, Int.ofNat 23112813222, Int.negSucc 95656584790,
    Int.ofNat 159233792627, Int.negSucc 171961729293, Int.ofNat 149769769790, Int.negSucc 82247466553, Int.negSucc 6109126277, Int.ofNat 76692487268, Int.negSucc 122647574968, Int.ofNat 105820357632,
    Int.negSucc 58524498771, Int.negSucc 648007817, Int.ofNat 45720958578, Int.negSucc 44999781524, Int.ofNat 27713542245, Int.negSucc 5452358425, Int.negSucc 5955507379, Int.ofNat 4439221916,
    Int.negSucc 3504814731, Int.ofNat 1426033671, Int.negSucc 392440779, Int.ofNat 245354245, Int.negSucc 7081962, Int.ofNat 18328396, Int.negSucc 142671, Int.ofNat 95065,
    Int.ofNat 15063, Int.negSucc 42209, Int.ofNat 5817, Int.ofNat 17779, Int.ofNat 12345, Int.negSucc 32183, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 18821877158, Int.ofNat 32453504216, Int.negSucc 31649821913, Int.ofNat 20015574486, Int.negSucc 13409770573, Int.negSucc 5161354968, Int.ofNat 17285774576, Int.negSucc 42513252004,
    Int.ofNat 58892395365, Int.negSucc 88337270370, Int.ofNat 105468376467, Int.negSucc 132982812295, Int.ofNat 144143298707, Int.negSucc 159355218769, Int.ofNat 155327210454, Int.negSucc 146252994149,
    Int.ofNat 119602638194, Int.negSucc 80174612684, Int.ofNat 33391237609, Int.ofNat 25943458610, Int.negSucc 73234798679, Int.ofNat 121102033502, Int.negSucc 137074094282, Int.ofNat 136844138493,
    Int.negSucc 103054839557, Int.ofNat 49370614399, Int.ofNat 8743654683, Int.negSucc 67380015270, Int.ofNat 91082982594, Int.negSucc 93882820609, Int.ofNat 60981414634, Int.negSucc 16112322421,
    Int.negSucc 18897689501, Int.ofNat 41563818890, Int.negSucc 33138935850, Int.ofNat 17500219803, Int.negSucc 2453888593, Int.negSucc 5621718452, Int.ofNat 3843983592, Int.negSucc 2871453707,
    Int.ofNat 1216790036, Int.negSucc 325117614, Int.ofNat 211489438, Int.negSucc 6144361, Int.ofNat 16199833, Int.negSucc 125659, Int.ofNat 76201, Int.ofNat 13587,
    Int.negSucc 36798, Int.ofNat 6187, Int.ofNat 17779, Int.ofNat 12587, Int.negSucc 33446, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 60497370543, Int.ofNat 116503810722, Int.negSucc 122968403456, Int.ofNat 120376759243, Int.negSucc 127807624132, Int.ofNat 126007710888, Int.negSucc 132151120110, Int.ofNat 128972497872,
    Int.negSucc 130247014779, Int.ofNat 122612815018, Int.negSucc 114563978986, Int.ofNat 99294670321, Int.negSucc 78196163363, Int.ofNat 53908207200, Int.negSucc 19830024960, Int.negSucc 10235538311,
    Int.ofNat 49817090024, Int.negSucc 75736144119, Int.ofNat 104943164924, Int.negSucc 112349349543, Int.ofNat 113146001645, Int.negSucc 92739381398, Int.ofNat 59605874792, Int.negSucc 20222585183,
    Int.negSucc 26647446071, Int.ofNat 56107198958, Int.negSucc 79241080715, Int.ofNat 73282375057, Int.negSucc 54382093145, Int.ofNat 23755247061, Int.ofNat 9562271952, Int.negSucc 25593652397,
    Int.ofNat 33396851444, Int.negSucc 22657206720, Int.ofNat 9625559948, Int.negSucc 287284091, Int.negSucc 5042536949, Int.ofNat 3228492424, Int.negSucc 2264362590, Int.ofNat 1003661112,
    Int.negSucc 258236213, Int.ofNat 175537805, Int.negSucc 5116115, Int.ofNat 13731691, Int.negSucc 105740, Int.ofNat 54946, Int.ofNat 11711, Int.negSucc 27551,
    Int.ofNat 7201, Int.ofNat 14595, Int.ofNat 12345, Int.negSucc 33446, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 35982669008, Int.negSucc 70176938957, Int.ofNat 69046839635, Int.negSucc 63864250564, Int.ofNat 59792600804, Int.negSucc 50333713139, Int.ofNat 42980595106, Int.negSucc 28368469544,
    Int.ofNat 17554456817, Int.ofNat 2275825318, Int.negSucc 15785975961, Int.ofNat 38937770649, Int.negSucc 52531374813, Int.ofNat 74109334844, Int.negSucc 82920987162, Int.ofNat 95190337796,
    Int.negSucc 93274330682, Int.ofNat 88446322303, Int.negSucc 72380244725, Int.ofNat 48393327531, Int.negSucc 22248881503, Int.negSucc 11473518705, Int.ofNat 34329242226, Int.negSucc 58163369547,
    Int.ofNat 62326359416, Int.negSucc 60024145659, Int.ofNat 43094006880, Int.negSucc 19503446616, Int.negSucc 895969396, Int.ofNat 20776040944, Int.negSucc 24556677762, Int.ofNat 23868262533,
    Int.negSucc 14125965277, Int.ofNat 4106026230, Int.ofNat 1073886993, Int.negSucc 4292381302, Int.ofNat 2624455263, Int.negSucc 1717257190, Int.ofNat 799477585, Int.negSucc 196618537,
    Int.ofNat 140229737, Int.negSucc 4087246, Int.ofNat 11158058, Int.negSucc 85303, Int.ofNat 36408, Int.ofNat 10062, Int.negSucc 17057, Int.ofNat 8597,
    Int.ofNat 8860, Int.ofNat 11646, Int.negSucc 32183, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20898744308, Int.negSucc 38176603522, Int.ofNat 44317838939, Int.negSucc 43114793444, Int.ofNat 51471996749, Int.negSucc 52199549505, Int.ofNat 61875198314, Int.negSucc 63539692036,
    Int.ofNat 72771438690, Int.negSucc 73725289120, Int.ofNat 79744331265, Int.negSucc 77751342329, Int.ofNat 77144911832, Int.negSucc 69987904684, Int.ofNat 59976629071, Int.negSucc 46817352083,
    Int.ofNat 27477538702, Int.negSucc 10595758489, Int.negSucc 12990653013, Int.ofNat 27490768919, Int.negSucc 45501140882, Int.ofNat 50053026110, Int.negSucc 52874220418, Int.ofNat 44292510949,
    Int.negSucc 30756659986, Int.ofNat 15334611582, Int.ofNat 3358805796, Int.negSucc 13068319116, Int.ofNat 21861222594, Int.negSucc 19486737193, Int.ofNat 15025196759, Int.negSucc 7760498793,
    Int.ofNat 665647567, Int.ofNat 1754677228, Int.negSucc 3466075323, Int.ofNat 2060719289, Int.negSucc 1251382006, Int.ofNat 614335210, Int.negSucc 143471838, Int.ofNat 107760190,
    Int.negSucc 3132251, Int.ofNat 8689049, Int.negSucc 66044, Int.ofNat 23611, Int.ofNat 9132, Int.negSucc 8024, Int.ofNat 10023, Int.ofNat 1675,
    Int.ofNat 10567, Int.negSucc 29799, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 32308413006, Int.ofNat 65921978494, Int.negSucc 64284288263, Int.ofNat 64910590009, Int.negSucc 62851606013, Int.ofNat 62020863767, Int.negSucc 59080687676, Int.ofNat 55688241927,
    Int.negSucc 51198323494, Int.ofNat 44113180766, Int.negSucc 37526663291, Int.ofNat 26176984344, Int.negSucc 17595905412, Int.ofNat 2794929528, Int.ofNat 6451144301, Int.negSucc 21806387531,
    Int.ofNat 28973547695, Int.negSucc 40099698440, Int.ofNat 41879337500, Int.negSucc 44004901149, Int.ofNat 38669212912, Int.negSucc 30432866083, Int.ofNat 20189795921, Int.negSucc 6235184185,
    Int.negSucc 2828914157, Int.ofNat 13665260430, Int.negSucc 15896695341, Int.ofNat 17501386979, Int.negSucc 13274347114, Int.ofNat 8046889390, Int.negSucc 3449448643, Int.negSucc 1145145736,
    Int.ofNat 1930894260, Int.negSucc 2654974864, Int.ofNat 1559953795, Int.negSucc 875425900, Int.ofNat 454879145, Int.negSucc 100307214, Int.ofNat 79607820, Int.negSucc 2302187,
    Int.ofNat 6483697, Int.negSucc 48827, Int.ofNat 16780, Int.ofNat 9104, Int.negSucc 2416, Int.ofNat 11132, Int.negSucc 5670, Int.ofNat 9222,
    Int.negSucc 26549, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r1_e0_M : List (List Int) := bx_LL_3_r1_e0_p0 ++ bx_LL_3_r1_e0_p1 ++ bx_LL_3_r1_e0_p2 ++ bx_LL_3_r1_e0_p3 ++ bx_LL_3_r1_e0_p4 ++ bx_LL_3_r1_e0_p5 ++ bx_LL_3_r1_e0_p6
private def bx_LL_3_r1_e0 : List (List Int) × Nat := (bx_LL_3_r1_e0_M, 288216986226863)
private def bx_LL_3_r1 : List (List (List Int) × Nat) := [bx_LL_3_r1_e0]

private def bx_LL_3_r2_e0_p0 : List (List Int) := [
  [
    Int.negSucc 7617004521414121795, Int.ofNat 16141469460680653728, Int.negSucc 16970123999847246692, Int.ofNat 14303216201164196462, Int.negSucc 7333263212665181674, Int.negSucc 864723306962887987, Int.ofNat 6127216752587071157, Int.negSucc 6758363195048807226,
    Int.ofNat 4291347687236150954, Int.negSucc 1426079032324260461, Int.negSucc 214161948470612168, Int.ofNat 592505042827573396, Int.negSucc 396556640550291226, Int.ofNat 161349084358361352, Int.negSucc 44176414248652896, Int.ofNat 8337075247701448,
    Int.negSucc 1003218196773969, Int.negSucc 4821285363763, Int.ofNat 12339192812302, Int.negSucc 10751228224501, Int.ofNat 27238230807901, Int.ofNat 1924075211104, Int.negSucc 13210484881079, Int.negSucc 1925004986507,
    Int.negSucc 7617947518706, Int.ofNat 19686936763975, Int.ofNat 8102648595535, Int.negSucc 29386277406697, Int.ofNat 258523302070, Int.ofNat 26652929846307, Int.negSucc 5402303132504, Int.negSucc 19376646605177,
    Int.ofNat 5509370700368, Int.ofNat 12736164740363, Int.negSucc 3306653664456, Int.negSucc 7801906471624, Int.ofNat 1190582378214, Int.ofNat 4373157157120, Int.negSucc 14402908443, Int.negSucc 2190050234144,
    Int.negSucc 369704048145, Int.ofNat 969678545282, Int.ofNat 360759753319, Int.negSucc 378946331270, Int.negSucc 243562617596, Int.ofNat 128628368111, Int.ofNat 141572587082, Int.negSucc 34296308931,
    Int.negSucc 81836833788, Int.ofNat 4703121789, Int.ofNat 55215948605, Int.negSucc 5234262579, Int.negSucc 39767406233, Int.ofNat 17171255540, Int.ofNat 18404644026, Int.negSucc 19660418901,
    Int.ofNat 2893752551, Int.ofNat 7177017403, Int.negSucc 8178529820, Int.ofNat 2534397524, Int.ofNat 1663872668, Int.negSucc 1368315792, Int.ofNat 1280952128, Int.negSucc 372678526,
    Int.negSucc 102230563, Int.negSucc 6262581, Int.negSucc 137375668, Int.ofNat 1723801, Int.negSucc 31773053, Int.negSucc 955895, Int.negSucc 3919379, Int.negSucc 251129,
    Int.negSucc 304261, Int.negSucc 28369, Int.negSucc 15286, Int.negSucc 2315, Int.negSucc 414, Int.negSucc 195, Int.ofNat 5, Int.negSucc 16
],
  [
    Int.ofNat 16141469460680653728, Int.negSucc 33471320020091360370, Int.ofNat 33698005257136247539, Int.negSucc 27099792971872784766, Int.ofNat 12781692412636888266, Int.ofNat 3104804660842235562, Int.negSucc 12776820873536577531, Int.ofNat 13402209037652992500,
    Int.negSucc 8252536889717407100, Int.ofNat 2599008266841915511, Int.ofNat 532329740436959546, Int.negSucc 1194776107425396963, Int.ofNat 775443570300781948, Int.negSucc 309041780891898639, Int.ofNat 82778225764170613, Int.negSucc 15188590322599678,
    Int.ofNat 1733537582375221, Int.ofNat 41291251296826, Int.negSucc 24591439636245, Int.ofNat 21378387419444, Int.negSucc 53793681920739, Int.negSucc 4812498200513, Int.ofNat 26152910274450, Int.ofNat 4550472693185,
    Int.ofNat 15188339483521, Int.negSucc 38722115188952, Int.negSucc 17177932416840, Int.ofNat 58134014609900, Int.ofNat 941793412079, Int.negSucc 53798130901378, Int.ofNat 9975729881315, Int.ofNat 39557267662520,
    Int.negSucc 10870442138685, Int.negSucc 25565593694924, Int.ofNat 6673387298896, Int.ofNat 15011830216267, Int.negSucc 2413309625096, Int.negSucc 8022909879339, Int.ofNat 30157824653, Int.ofNat 3876849057344,
    Int.ofNat 739906147945, Int.negSucc 1686982140015, Int.negSucc 719783559547, Int.ofNat 657607007459, Int.ofNat 486173952623, Int.negSucc 222234842638, Int.negSucc 282889606806, Int.ofNat 55211058836,
    Int.ofNat 162564674039, Int.negSucc 2259183259, Int.negSucc 107645552753, Int.ofNat 6078269315, Int.ofNat 75348154818, Int.negSucc 33097545525, Int.negSucc 32610572227, Int.ofNat 41751833449,
    Int.negSucc 7513557300, Int.negSucc 18310159831, Int.ofNat 14204949756, Int.negSucc 4340491762, Int.negSucc 1333710091, Int.ofNat 4468940985, Int.negSucc 1809079487, Int.ofNat 677185847,
    Int.negSucc 184190686, Int.negSucc 377710108, Int.ofNat 10891350, Int.negSucc 145100940, Int.negSucc 1389421, Int.negSucc 23586239, Int.negSucc 1143832, Int.negSucc 2278801,
    Int.negSucc 178925, Int.negSucc 142460, Int.negSucc 16262, Int.negSucc 5519, Int.negSucc 1312, Int.negSucc 65, Int.negSucc 115, Int.ofNat 7
],
  [
    Int.negSucc 16970123999847246692, Int.ofNat 33698005257136247539, Int.negSucc 30754484475585205582, Int.ofNat 21634328120828606501, Int.negSucc 7115377017151608266, Int.negSucc 6841149271160469135, Int.ofNat 13970667567975935137, Int.negSucc 12870400106694875820,
    Int.ofNat 7232295278120917284, Int.negSucc 1876061772409146851, Int.negSucc 807702334367955585, Int.ofNat 1207111342915494284, Int.negSucc 719302087222790925, Int.ofNat 269416219136983370, Int.negSucc 67363314885213010, Int.ofNat 11271171283283203,
    Int.negSucc 1054568795179408, Int.negSucc 113061924963494, Int.ofNat 23572115409195, Int.negSucc 23039416569240, Int.ofNat 53166917334804, Int.ofNat 7655131002931, Int.negSucc 25995380176082, Int.negSucc 4326730442185,
    Int.negSucc 17038919532501, Int.ofNat 38079222651937, Int.ofNat 19930532952564, Int.negSucc 58101453856768, Int.negSucc 3480530021261, Int.ofNat 53617374743278, Int.negSucc 7692759646212, Int.negSucc 39425750372291,
    Int.ofNat 8983651983316, Int.ofNat 26003960675805, Int.negSucc 5419853684466, Int.negSucc 15863432855362, Int.ofNat 1741310864883, Int.ofNat 8812353975045, Int.ofNat 284345734078, Int.negSucc 4361901793332,
    Int.negSucc 878503876224, Int.ofNat 1903754902578, Int.ofNat 777343057768, Int.negSucc 729847139001, Int.negSucc 507121640876, Int.ofNat 240166434902, Int.ofNat 289176606805, Int.negSucc 59114867207,
    Int.negSucc 164870964286, Int.ofNat 3891749154, Int.ofNat 110598646263, Int.negSucc 6880413245, Int.negSucc 80288193520, Int.ofNat 32305553967, Int.ofNat 38195387663, Int.negSucc 38864528439,
    Int.ofNat 4714969509, Int.ofNat 14735061247, Int.negSucc 16116203294, Int.ofNat 4805427933, Int.ofNat 3474569216, Int.negSucc 2744424525, Int.ofNat 2500746916, Int.negSucc 719565166,
    Int.negSucc 220943877, Int.negSucc 9523900, Int.negSucc 271226955, Int.ofNat 3264307, Int.negSucc 61759125, Int.negSucc 1908231, Int.negSucc 7534367, Int.negSucc 488668,
    Int.negSucc 578852, Int.negSucc 54511, Int.negSucc 28723, Int.negSucc 4431, Int.negSucc 757, Int.negSucc 376, Int.ofNat 12, Int.negSucc 32
],
  [
    Int.ofNat 14303216201164196462, Int.negSucc 27099792971872784766, Int.ofNat 21634328120828606501, Int.negSucc 11340387999583719888, Int.negSucc 1456046283357649551, Int.ofNat 11539222494893252923, Int.negSucc 14786571152048046426, Int.ofNat 11476959811980130256,
    Int.negSucc 5503952306145974858, Int.ofNat 812342130733277096, Int.ofNat 1148964363501887774, Int.negSucc 1178703335217185207, Int.ofNat 619161049671030129, Int.negSucc 208743508224578960, Int.ofNat 45900361785070589, Int.negSucc 6347424177261865,
    Int.ofNat 310508431344384, Int.ofNat 168131358424897, Int.negSucc 14588938703550, Int.ofNat 24493629727403, Int.negSucc 50724227163522, Int.negSucc 12351764630121, Int.ofNat 25063650143075, Int.ofNat 5329295357845,
    Int.ofNat 18722168908032, Int.negSucc 35764558990146, Int.negSucc 24576445994432, Int.ofNat 56399861797024, Int.ofNat 8921709740654, Int.negSucc 54088629496202, Int.ofNat 3772854873610, Int.ofNat 40633165187006,
    Int.negSucc 6781085198179, Int.negSucc 26438533432365, Int.ofNat 4210599444121, Int.ofNat 15421039619087, Int.negSucc 1042432578963, Int.negSucc 8101664751275, Int.negSucc 663224057893, Int.ofNat 3817215743995,
    Int.ofNat 1053188982740, Int.negSucc 1606209118845, Int.negSucc 845193180574, Int.ofNat 597864463336, Int.ofNat 530265478709, Int.negSucc 186843809408, Int.negSucc 295901837333, Int.ofNat 35889885598,
    Int.ofNat 165189949721, Int.ofNat 8984474313, Int.negSucc 108076439249, Int.negSucc 1407489107, Int.ofNat 76855307403, Int.negSucc 28626466990, Int.negSucc 35246501205, Int.ofNat 40534363698,
    Int.negSucc 5599286240, Int.negSucc 19041078175, Int.ofNat 13862548607, Int.negSucc 3676397779, Int.negSucc 1585371839, Int.ofNat 4437012385, Int.negSucc 1743761444, Int.ofNat 590782965,
    Int.negSucc 162001897, Int.negSucc 379257280, Int.ofNat 11278871, Int.negSucc 138848169, Int.negSucc 1541554, Int.negSucc 22014507, Int.negSucc 1103273, Int.negSucc 2082871,
    Int.negSucc 166865, Int.negSucc 127388, Int.negSucc 14908, Int.negSucc 4773, Int.negSucc 1205, Int.negSucc 45, Int.negSucc 106, Int.ofNat 7
],
  [
    Int.negSucc 7333263212665181674, Int.ofNat 12781692412636888266, Int.negSucc 7115377017151608266, Int.negSucc 1456046283357649551, Int.ofNat 10044330853706121342, Int.negSucc 14839464192374707260, Int.ofNat 13939536226519373803, Int.negSucc 8892134887022559433,
    Int.ofNat 3233063647653347349, Int.ofNat 341577117473474025, Int.negSucc 1405015974153094276, Int.ofNat 1062619530052533108, Int.negSucc 476812130474639364, Int.ofNat 137125291163300399, Int.negSucc 23992725446502203, Int.ofNat 2153200612537962,
    Int.ofNat 167097867761859, Int.negSucc 170432049089600, Int.negSucc 367506040386, Int.negSucc 28744988431341, Int.ofNat 47640108181175, Int.ofNat 18481970618159, Int.negSucc 23584326541359, Int.negSucc 5153880168495,
    Int.negSucc 22175651326000, Int.ofNat 32883388863641, Int.ofNat 30564889197238, Int.negSucc 54379436552869, Int.negSucc 15318582659821, Int.ofNat 53084734584618, Int.ofNat 1779419822108, Int.negSucc 40447099411496,
    Int.ofNat 2695680237750, Int.ofNat 27003204734196, Int.negSucc 1726361944632, Int.negSucc 16313692743055, Int.negSucc 218914499313, Int.ofNat 8843100611888, Int.ofNat 1225309983704, Int.negSucc 4229870020976,
    Int.negSucc 1285260740937, Int.ofNat 1764848890628, Int.ofNat 934776885067, Int.negSucc 633884906958, Int.negSucc 560624477654, Int.ofNat 185088613833, Int.ofNat 303702717349, Int.negSucc 29683476544,
    Int.negSucc 166552552491, Int.negSucc 12838846088, Int.ofNat 109975128457, Int.ofNat 3997924793, Int.negSucc 81858519168, Int.ofNat 25960168574, Int.ofNat 42037656035, Int.negSucc 37247407623,
    Int.ofNat 1523427980, Int.ofNat 15759368344, Int.negSucc 15321478446, Int.ofNat 4019940453, Int.ofNat 3880239724, Int.negSucc 2752214178, Int.ofNat 2314639041, Int.negSucc 644243283,
    Int.negSucc 266414513, Int.negSucc 1526326, Int.negSucc 260299268, Int.ofNat 2690258, Int.negSucc 56604699, Int.negSucc 1889175, Int.negSucc 6680154, Int.negSucc 449101,
    Int.negSucc 497373, Int.negSucc 48266, Int.negSucc 23752, Int.negSucc 3883, Int.negSucc 570, Int.negSucc 333, Int.ofNat 14, Int.negSucc 28
],
  [
    Int.negSucc 864723306962887987, Int.ofNat 3104804660842235562, Int.negSucc 6841149271160469135, Int.ofNat 11539222494893252923, Int.negSucc 14839464192374707260, Int.ofNat 14655386793143854892, Int.negSucc 10821684948479947875, Int.ofNat 5358975481199543711,
    Int.negSucc 887096303897958128, Int.negSucc 1249026590069585848, Int.ofNat 1437381328533511407, Int.negSucc 841174664788656148, Int.ofNat 310662970041285893, Int.negSucc 69414460523613680, Int.ofNat 7336907341995607, Int.ofNat 95195373208551,
    Int.negSucc 270399734062506, Int.ofNat 128727741059663, Int.ofNat 16897074776062, Int.ofNat 34600495879310, Int.negSucc 41278835353621, Int.negSucc 25918323624890, Int.ofNat 20766222727320, Int.ofNat 5574282351820,
    Int.ofNat 25061713746721, Int.negSucc 27326072506428, Int.negSucc 38001496058511, Int.ofNat 49602310410793, Int.ofNat 24273734188867, Int.negSucc 51730284326281, Int.negSucc 8698056325871, Int.ofNat 40751392337411,
    Int.ofNat 1650202820032, Int.negSucc 26974538545381, Int.negSucc 885506141437, Int.ofNat 15593319327123, Int.ofNat 1752766682697, Int.negSucc 7945532374732, Int.negSucc 2039326229773, Int.ofNat 3559721310699,
    Int.ofNat 1652660873901, Int.negSucc 1389620082161, Int.negSucc 1073644018440, Int.ofNat 458757359827, Int.ofNat 604717616963, Int.negSucc 110014725408, Int.negSucc 314577671278, Int.negSucc 4131839494,
    Int.ofNat 166593668925, Int.ofNat 31558162554, Int.negSucc 106729497579, Int.negSucc 16453265391, Int.ofNat 78544710771, Int.negSucc 19275812258, Int.negSucc 39928543887, Int.ofNat 37587874385,
    Int.negSucc 1813087956, Int.negSucc 20223176872, Int.ofNat 13052932891, Int.negSucc 2374586377, Int.negSucc 2036848815, Int.ofNat 4334350045, Int.negSucc 1607763321, Int.ofNat 426906548,
    Int.negSucc 121832087, Int.negSucc 378880957, Int.ofNat 11534422, Int.negSucc 126687299, Int.negSucc 1810933, Int.negSucc 19120330, Int.negSucc 1020983, Int.negSucc 1734545,
    Int.negSucc 144596, Int.negSucc 101436, Int.negSucc 12509, Int.negSucc 3537, Int.negSucc 1019, Int.negSucc 15, Int.negSucc 90, Int.ofNat 7
],
  [
    Int.ofNat 6127216752587071157, Int.negSucc 12776820873536577531, Int.ofNat 13970667567975935137, Int.negSucc 14786571152048046426, Int.ofNat 13939536226519373803, Int.negSucc 10821684948479947875, Int.ofNat 6192526799899114485, Int.negSucc 1796000140892566757,
    Int.negSucc 896937646889858625, Int.ofNat 1632953579935401545, Int.negSucc 1201090011512629426, Int.ofNat 550474821646976057, Int.negSucc 155245378697538335, Int.ofNat 20461420894342597, Int.ofNat 832151659505736, Int.negSucc 382568412814741,
    Int.ofNat 177576732715332, Int.negSucc 85932987666492, Int.negSucc 26513963034928, Int.negSucc 44054438465468, Int.ofNat 32510403305125, Int.ofNat 33254603494574, Int.negSucc 16426916092107, Int.negSucc 4220077772973,
    Int.negSucc 29029891921469, Int.ofNat 20270746902594, Int.ofNat 45358808989011, Int.negSucc 42846986507059, Int.negSucc 33413688862870, Int.ofNat 47399943116560, Int.ofNat 17193032599390, Int.negSucc 38778025355705,
    Int.negSucc 7886496462685, Int.ofNat 26619006406701, Int.ofNat 4533617154265, Int.negSucc 15936796625322, Int.negSucc 3488199457904, Int.ofNat 8330655623716, Int.ofNat 2739159152840, Int.negSucc 3756538341017,
    Int.negSucc 1903928415045, Int.ofNat 1432372684245, Int.ofNat 1154821818637, Int.negSucc 438726577259, Int.negSucc 625257669158, Int.ofNat 82944692917, Int.ofNat 315211726687, Int.ofNat 21504963903,
    Int.negSucc 162834843944, Int.negSucc 40728965119, Int.ofNat 105173985663, Int.ofNat 22162062866, Int.negSucc 82129917905, Int.ofNat 14783446437, Int.ofNat 47302812205, Int.negSucc 33782366175,
    Int.negSucc 3638273024, Int.ofNat 17063405260, Int.negSucc 13782806852, Int.ofNat 2741145393, Int.ofNat 4439317759, Int.negSucc 2717043236, Int.ofNat 1999522630, Int.negSucc 526312233,
    Int.negSucc 329366662, Int.ofNat 8732636, Int.negSucc 241193688, Int.ofNat 1694336, Int.negSucc 48695363, Int.negSucc 1831933, Int.negSucc 5438312, Int.negSucc 387384,
    Int.negSucc 383963, Int.negSucc 39219, Int.negSucc 17137, Int.negSucc 3117, Int.negSucc 338, Int.negSucc 273, Int.ofNat 16, Int.negSucc 23
],
  [
    Int.negSucc 6758363195048807226, Int.ofNat 13402209037652992500, Int.negSucc 12870400106694875820, Int.ofNat 11476959811980130256, Int.negSucc 8892134887022559433, Int.ofNat 5358975481199543711, Int.negSucc 1796000140892566757, Int.negSucc 717708330333861812,
    Int.ofNat 1684618986723018098, Int.negSucc 1451794833151433049, Int.ofNat 787894073560456114, Int.negSucc 270713955980424644, Int.ofNat 45656269664969163, Int.ofNat 2621322718098968, Int.negSucc 1596230932500395, Int.negSucc 166634597507609,
    Int.negSucc 159161449631912, Int.ofNat 56695730794865, Int.ofNat 30856591176403, Int.ofNat 53239769460380, Int.negSucc 18086122765609, Int.negSucc 39900414881242, Int.ofNat 10545855108897, Int.ofNat 2286549526769,
    Int.ofNat 31184419915613, Int.negSucc 9472784287913, Int.negSucc 52567126845354, Int.ofNat 32097310888153, Int.ofNat 43612361965356, Int.negSucc 41259928161675, Int.negSucc 25933650020324, Int.ofNat 35897289938300,
    Int.ofNat 13912146275483, Int.negSucc 24716336069572, Int.negSucc 8395353735323, Int.ofNat 14218150765037, Int.ofNat 5797342057537, Int.negSucc 6935690437855, Int.negSucc 3947830539994, Int.ofNat 2845400146409,
    Int.ofNat 2430997527690, Int.negSucc 941998096744, Int.negSucc 1340943912940, Int.ofNat 210374175483, Int.ofNat 675854608351, Int.ofNat 15381194038, Int.negSucc 322591548976, Int.negSucc 65159061277,
    Int.ofNat 158814427797, Int.ofNat 64375570261, Int.negSucc 99182574220, Int.negSucc 38489018752, Int.ofNat 77693331952, Int.negSucc 4623050358, Int.negSucc 45324745288, Int.ofNat 32030665087,
    Int.ofNat 3634673268, Int.negSucc 21291022538, Int.ofNat 11571319801, Int.negSucc 521488959, Int.negSucc 2582667678, Int.ofNat 4094370197, Int.negSucc 1395757095, Int.ofNat 205107568,
    Int.negSucc 71671630, Int.negSucc 370741913, Int.ofNat 10894576, Int.negSucc 109448643, Int.negSucc 2122074, Int.negSucc 15358847, Int.negSucc 897164, Int.negSucc 1307417,
    Int.negSucc 115582, Int.negSucc 71286, Int.negSucc 9582, Int.negSucc 2193, Int.negSucc 794, Int.ofNat 12, Int.negSucc 71, Int.ofNat 5
]
]

private def bx_LL_3_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 4291347687236150954, Int.negSucc 8252536889717407100, Int.ofNat 7232295278120917284, Int.negSucc 5503952306145974858, Int.ofNat 3233063647653347349, Int.negSucc 887096303897958128, Int.negSucc 896937646889858625, Int.ofNat 1684618986723018098,
    Int.negSucc 1539263336855233457, Int.ofNat 935500869697853335, Int.negSucc 374333397492923543, Int.ofNat 78141673713484361, Int.ofNat 4200200543267104, Int.negSucc 4982233273525626, Int.negSucc 561826998297552, Int.ofNat 288064012523883,
    Int.ofNat 275283751347664, Int.negSucc 7690264980714, Int.negSucc 27857947998339, Int.negSucc 62085964654631, Int.negSucc 88661214442, Int.ofNat 42798596119410, Int.negSucc 3003791053194, Int.ofNat 2061224559504,
    Int.negSucc 32459697617418, Int.negSucc 3179686190476, Int.ofNat 56550757690260, Int.negSucc 17911563482059, Int.negSucc 51752998625327, Int.ofNat 30612974706223, Int.ofNat 35196383489384, Int.negSucc 29780587482458,
    Int.negSucc 21145727151907, Int.ofNat 21887112465014, Int.ofNat 12549540914332, Int.negSucc 13098257466750, Int.negSucc 7601446358466, Int.ofNat 6486974321481, Int.ofNat 4540938997310, Int.negSucc 2611620482715,
    Int.negSucc 2566723107597, Int.ofNat 788382682186, Int.ofNat 1346883864009, Int.negSucc 110410538910, Int.negSucc 656279279842, Int.negSucc 72369153778, Int.ofNat 302955600879, Int.ofNat 93203726401,
    Int.negSucc 143944376845, Int.negSucc 77585679693, Int.ofNat 90772943201, Int.ofNat 46439148027, Int.negSucc 77571037544, Int.negSucc 1464224141, Int.ofNat 52054219763, Int.negSucc 27551167449,
    Int.negSucc 10303483977, Int.ofNat 18038081150, Int.negSucc 11276139006, Int.ofNat 1061858743, Int.ofNat 4977834661, Int.negSucc 2580840382, Int.ofNat 1560412333, Int.negSucc 379191625,
    Int.negSucc 392350199, Int.ofNat 17624381, Int.negSucc 213480766, Int.ofNat 334387, Int.negSucc 39009649, Int.negSucc 1707666, Int.negSucc 4033169, Int.negSucc 310326,
    Int.negSucc 263783, Int.negSucc 29054, Int.negSucc 10601, Int.negSucc 2297, Int.negSucc 135, Int.negSucc 207, Int.ofNat 15, Int.negSucc 17
],
  [
    Int.negSucc 1426079032324260461, Int.ofNat 2599008266841915511, Int.negSucc 1876061772409146851, Int.ofNat 812342130733277096, Int.ofNat 341577117473474025, Int.negSucc 1249026590069585848, Int.ofNat 1632953579935401545, Int.negSucc 1451794833151433049,
    Int.ofNat 935500869697853335, Int.negSucc 416301553718268680, Int.ofNat 102006716772960934, Int.ofNat 4583206227714008, Int.negSucc 9759668326370828, Int.negSucc 309155769017744, Int.ofNat 1415367516670752, Int.ofNat 279824468969839,
    Int.negSucc 307038588384211, Int.negSucc 85959186544431, Int.ofNat 6680724654663, Int.ofNat 64932100737810, Int.ofNat 23867701544007, Int.negSucc 41010940534100, Int.negSucc 4267734549249, Int.negSucc 7958983191221,
    Int.ofNat 29437449665620, Int.ofNat 19010561410544, Int.negSucc 57100012165842, Int.ofNat 7309016867, Int.ofNat 57476515733437, Int.negSucc 17273891716237, Int.negSucc 42038599937306, Int.ofNat 21357390417966,
    Int.ofNat 26829071262352, Int.negSucc 16547786235332, Int.negSucc 16627205483974, Int.ofNat 9612210816969, Int.ofNat 10149615788255, Int.negSucc 4310309820389, Int.negSucc 5863324182983, Int.ofNat 1387418176171,
    Int.ofNat 3110998160671, Int.negSucc 178367468138, Int.negSucc 1512142621721, Int.negSucc 162307339651, Int.ofNat 682771223829, Int.ofNat 185911839499, Int.negSucc 293796265466, Int.negSucc 141227142592,
    Int.ofNat 130349526782, Int.ofNat 102696765371, Int.negSucc 79338601785, Int.negSucc 64895917693, Int.ofNat 70323582388, Int.ofNat 14943026215, Int.negSucc 49189477630, Int.ofNat 22960453634,
    Int.ofNat 10147423068, Int.negSucc 21427535524, Int.ofNat 9229771883, Int.ofNat 1682439673, Int.negSucc 3068360895, Int.ofNat 3646183662, Int.negSucc 1111673385, Int.negSucc 42862276,
    Int.negSucc 22069629, Int.negSucc 348727214, Int.ofNat 8798820, Int.negSucc 88616271, Int.negSucc 2362316, Int.negSucc 11303603, Int.negSucc 737468, Int.negSucc 882697,
    Int.negSucc 84330, Int.negSucc 43540, Int.negSucc 6689, Int.negSucc 1077, Int.negSucc 574, Int.ofNat 28, Int.negSucc 52, Int.ofNat 4
],
  [
    Int.negSucc 214161948470612168, Int.ofNat 532329740436959546, Int.negSucc 807702334367955585, Int.ofNat 1148964363501887774, Int.negSucc 1405015974153094276, Int.ofNat 1437381328533511407, Int.negSucc 1201090011512629426, Int.ofNat 787894073560456114,
    Int.negSucc 374333397492923543, Int.ofNat 102006716772960934, Int.ofNat 4462886458460877, Int.negSucc 13303550458696172, Int.ofNat 530929045718290, Int.ofNat 2754330002426237, Int.negSucc 183196845305534, Int.negSucc 745379650509095,
    Int.ofNat 69530445120887, Int.ofNat 158396430157513, Int.ofNat 47587695642781, Int.negSucc 53944765075468, Int.negSucc 47763029786802, Int.ofNat 30740552079442, Int.ofNat 10517464223437, Int.ofNat 15250209687062,
    Int.negSucc 22346118391756, Int.negSucc 34333172449802, Int.ofNat 49972708784757, Int.ofNat 20280612484366, Int.negSucc 57307670289540, Int.negSucc 271026708835, Int.ofNat 46785768129646, Int.negSucc 9786747456751,
    Int.negSucc 31806558085648, Int.ofNat 10035400625107, Int.ofNat 19474246016412, Int.negSucc 6212789139605, Int.negSucc 11082076517806, Int.ofNat 2591934869017, Int.ofNat 5890400891232, Int.negSucc 540623018795,
    Int.negSucc 2919024877566, Int.negSucc 226453099314, Int.ofNat 1350325320113, Int.ofNat 348990033414, Int.negSucc 585052629561, Int.negSucc 267682651637, Int.ofNat 238950147861, Int.ofNat 174423133427,
    Int.negSucc 98208644102, Int.negSucc 116099825757, Int.ofNat 60606260249, Int.ofNat 72850121705, Int.negSucc 63752758790, Int.negSucc 21758894711, Int.ofNat 53390457666, Int.negSucc 17841492789,
    Int.negSucc 17437267949, Int.ofNat 17893188858, Int.negSucc 7690108372, Int.negSucc 814127612, Int.ofNat 5272396259, Int.negSucc 2292148782, Int.ofNat 1024905665, Int.negSucc 223533946,
    Int.negSucc 435362456, Int.ofNat 21898474, Int.negSucc 178011092, Int.negSucc 1164869, Int.negSucc 28777090, Int.negSucc 1495730, Int.negSucc 2693338, Int.negSucc 227534,
    Int.negSucc 158889, Int.negSucc 19482, Int.negSucc 5437, Int.negSucc 1563, Int.negSucc 4, Int.negSucc 146, Int.ofNat 12, Int.negSucc 11
],
  [
    Int.ofNat 592505042827573396, Int.negSucc 1194776107425396963, Int.ofNat 1207111342915494284, Int.negSucc 1178703335217185207, Int.ofNat 1062619530052533108, Int.negSucc 841174664788656148, Int.ofNat 550474821646976057, Int.negSucc 270713955980424644,
    Int.ofNat 78141673713484361, Int.ofNat 4583206227714008, Int.negSucc 13303550458696172, Int.ofNat 1008699488857111, Int.ofNat 3621898724564513, Int.negSucc 858483377497609, Int.negSucc 1084425092568770, Int.ofNat 448309329254121,
    Int.ofNat 257821462032418, Int.negSucc 98866686237434, Int.negSucc 111286606030326, Int.ofNat 14747508406450, Int.ofNat 66210360121463, Int.negSucc 13258324338747, Int.negSucc 11308799273058, Int.negSucc 22247497371740,
    Int.ofNat 8777707108593, Int.ofNat 47938092281149, Int.negSucc 36094710268084, Int.negSucc 39726164714353, Int.ofNat 50136644593008, Int.ofNat 18620397393826, Int.negSucc 45210506853278, Int.negSucc 3994972877289,
    Int.ofNat 33023492537933, Int.negSucc 1008148628647, Int.negSucc 21406084826537, Int.ofNat 881832950049, Int.ofNat 12595372457317, Int.ofNat 276846236107, Int.negSucc 6687681521881, Int.negSucc 871408944033,
    Int.ofNat 3189540640541, Int.ofNat 862937458124, Int.negSucc 1375132352023, Int.negSucc 612395234924, Int.ofNat 542618340863, Int.ofNat 369023567816, Int.negSucc 197686312191, Int.negSucc 212963055775,
    Int.ofNat 69823910285, Int.ofNat 135107970341, Int.negSucc 41548612292, Int.negSucc 89280039073, Int.ofNat 52129540769, Int.ofNat 37045519887, Int.negSucc 48464032830, Int.ofNat 10082685340,
    Int.ofNat 16528616220, Int.negSucc 19717507528, Int.ofNat 6004372491, Int.ofNat 3879474356, Int.negSucc 3314697756, Int.ofNat 2949873728, Int.negSucc 778025830, Int.negSucc 274650867,
    Int.ofNat 16279185, Int.negSucc 309134696, Int.ofNat 5304374, Int.negSucc 66342539, Int.negSucc 2410972, Int.negSucc 7523349, Int.negSucc 556298, Int.negSucc 525733,
    Int.negSucc 55434, Int.negSucc 22519, Int.negSucc 4268, Int.negSucc 352, Int.negSucc 388, Int.ofNat 30, Int.negSucc 34, Int.ofNat 3
],
  [
    Int.negSucc 396556640550291226, Int.ofNat 775443570300781948, Int.negSucc 719302087222790925, Int.ofNat 619161049671030129, Int.negSucc 476812130474639364, Int.ofNat 310662970041285893, Int.negSucc 155245378697538335, Int.ofNat 45656269664969163,
    Int.ofNat 4200200543267104, Int.negSucc 9759668326370828, Int.ofNat 530929045718290, Int.ofNat 3621898724564513, Int.negSucc 1180655248440203, Int.negSucc 1227943996686541, Int.ofNat 843568852856539, Int.ofNat 238934489531776,
    Int.negSucc 306653065529556, Int.negSucc 80438202118380, Int.ofNat 117018592369600, Int.ofNat 48816636380831, Int.negSucc 63166237796661, Int.negSucc 9864721889116, Int.ofNat 6022877706941, Int.ofNat 24856799695678,
    Int.ofNat 9822276865818, Int.negSucc 54077036095540, Int.ofNat 12883984671275, Int.ofNat 55411905205552, Int.negSucc 34385806604183, Int.negSucc 36437187602254, Int.ofNat 38493465696903, Int.ofNat 17973703940130,
    Int.negSucc 30779837250177, Int.negSucc 8107791829715, Int.ofNat 20085710644814, Int.ofNat 4473383149606, Int.negSucc 11266933569289, Int.negSucc 3140864962636, Int.ofNat 5558011233823, Int.ofNat 2245260155221,
    Int.negSucc 2442079616973, Int.negSucc 1451121463173, Int.ofNat 963928662410, Int.ofNat 839577419967, Int.negSucc 339697928876, Int.negSucc 448646011273, Int.ofNat 99779433523, Int.ofNat 237031908901,
    Int.negSucc 18442367284, Int.negSucc 141101820621, Int.ofNat 11240898178, Int.ofNat 93055213542, Int.negSucc 37030044395, Int.negSucc 42636806212, Int.ofNat 47898028407, Int.negSucc 4842962979,
    Int.negSucc 23290877263, Int.ofNat 15862194454, Int.negSucc 3214818704, Int.negSucc 2551581387, Int.ofNat 5101969477, Int.negSucc 1834716140, Int.ofNat 452812591, Int.negSucc 84845769,
    Int.negSucc 441289364, Int.ofNat 20041198, Int.negSucc 137545732, Int.negSucc 2431567, Int.negSucc 19262221, Int.negSucc 1200057, Int.negSucc 1593713, Int.negSucc 149936,
    Int.negSucc 82009, Int.negSucc 11772, Int.negSucc 2142, Int.negSucc 994, Int.ofNat 50, Int.negSucc 95, Int.ofNat 9, Int.negSucc 7
],
  [
    Int.ofNat 161349084358361352, Int.negSucc 309041780891898639, Int.ofNat 269416219136983370, Int.negSucc 208743508224578960, Int.ofNat 137125291163300399, Int.negSucc 69414460523613680, Int.ofNat 20461420894342597, Int.ofNat 2621322718098968,
    Int.negSucc 4982233273525626, Int.negSucc 309155769017744, Int.ofNat 2754330002426237, Int.negSucc 858483377497609, Int.negSucc 1227943996686541, Int.ofNat 1010031177545537, Int.ofNat 172899324189787, Int.negSucc 471868205454756,
    Int.ofNat 18291943294800, Int.ofNat 200195660514911, Int.negSucc 25116713697518, Int.negSucc 99053436961714, Int.ofNat 31001545159494, Int.ofNat 26278313091882, Int.ofNat 7630212500465, Int.negSucc 20265202158413,
    Int.negSucc 30689210787016, Int.ofNat 49407712027768, Int.ofNat 14438647255497, Int.negSucc 60734960836779, Int.ofNat 10772747675376, Int.ofNat 48777337656345, Int.negSucc 23446150236324, Int.negSucc 30810444985837,
    Int.ofNat 23242931624240, Int.ofNat 17488414242258, Int.negSucc 16965670127952, Int.negSucc 9867645066214, Int.ofNat 10057289753236, Int.ofNat 5733585091170, Int.negSucc 4986799905716, Int.negSucc 3332975359663,
    Int.ofNat 2080626155022, Int.ofNat 1859817930139, Int.negSucc 720646956840, Int.negSucc 976198004586, Int.ofNat 191284677797, Int.ofNat 486217531122, Int.negSucc 18813811276, Int.negSucc 243147345343,
    Int.negSucc 24709522095, Int.ofNat 142377341474, Int.ofNat 14649075906, Int.negSucc 100637907914, Int.ofNat 20815997748, Int.ofNat 56274517502, Int.negSucc 40065401000, Int.negSucc 5449439533,
    Int.ofNat 20965435670, Int.negSucc 15490968884, Int.ofNat 2194625765, Int.ofNat 5571024495, Int.negSucc 3171324707, Int.ofNat 2035285488, Int.negSucc 439341242, Int.negSucc 444956002,
    Int.ofNat 35945492, Int.negSucc 253058949, Int.ofNat 1218416, Int.negSucc 45157433, Int.negSucc 2193647, Int.negSucc 4450565, Int.negSucc 376277, Int.negSucc 270234,
    Int.negSucc 32407, Int.negSucc 9390, Int.negSucc 2520, Int.negSucc 1, Int.negSucc 246, Int.ofNat 24, Int.negSucc 21, Int.ofNat 1
],
  [
    Int.negSucc 44176414248652896, Int.ofNat 82778225764170613, Int.negSucc 67363314885213010, Int.ofNat 45900361785070589, Int.negSucc 23992725446502203, Int.ofNat 7336907341995607, Int.ofNat 832151659505736, Int.negSucc 1596230932500395,
    Int.negSucc 561826998297552, Int.ofNat 1415367516670752, Int.negSucc 183196845305534, Int.negSucc 1084425092568770, Int.ofNat 843568852856539, Int.ofNat 172899324189787, Int.negSucc 532480574215162, Int.ofNat 104941426089454,
    Int.ofNat 239398825570798, Int.negSucc 113633057465448, Int.negSucc 99105755807963, Int.ofNat 87213339809313, Int.ofNat 18299399738176, Int.negSucc 24332689725657, Int.negSucc 21480108577324, Int.ofNat 3197995228840,
    Int.ofNat 47561772050000, Int.negSucc 30610549913433, Int.negSucc 42187351760999, Int.ofNat 53646842444754, Int.ofNat 16459189124767, Int.negSucc 51776693562672, Int.ofNat 4005426551957, Int.ofNat 37552996333270,
    Int.negSucc 11158425688763, Int.negSucc 23947544035125, Int.ofNat 9626040909221, Int.ofNat 14510482534047, Int.negSucc 5633156012455, Int.negSucc 8426626194160, Int.ofNat 2456293184854, Int.ofNat 4601068842134,
    Int.negSucc 754421797787, Int.negSucc 2339330010837, Int.ofNat 86114206423, Int.ofNat 1115277681602, Int.ofNat 92379388491, Int.negSucc 509341130339, Int.negSucc 106345422868, Int.ofNat 235401180376,
    Int.ofNat 85970568729, Int.negSucc 130659743600, Int.negSucc 51943066663, Int.ofNat 94627174012, Int.ofNat 2198061959, Int.negSucc 57569979491, Int.ofNat 33038557268, Int.ofNat 9582507505,
    Int.negSucc 25621946577, Int.ofNat 11581132546, Int.ofNat 1505972915, Int.negSucc 3733909458, Int.ofNat 4335892693, Int.negSucc 1252490156, Int.negSucc 67238043, Int.ofNat 13229271,
    Int.negSucc 402310275, Int.ofNat 13095783, Int.negSucc 96595434, Int.negSucc 3093610, Int.negSucc 11480026, Int.negSucc 857654, Int.negSucc 817365, Int.negSucc 86973,
    Int.negSucc 34912, Int.negSucc 6450, Int.negSucc 492, Int.negSucc 600, Int.ofNat 55, Int.negSucc 57, Int.ofNat 5, Int.negSucc 3
],
  [
    Int.ofNat 8337075247701448, Int.negSucc 15188590322599678, Int.ofNat 11271171283283203, Int.negSucc 6347424177261865, Int.ofNat 2153200612537962, Int.ofNat 95195373208551, Int.negSucc 382568412814741, Int.negSucc 166634597507609,
    Int.ofNat 288064012523883, Int.ofNat 279824468969839, Int.negSucc 745379650509095, Int.ofNat 448309329254121, Int.ofNat 238934489531776, Int.negSucc 471868205454756, Int.ofNat 104941426089454, Int.ofNat 248552567678806,
    Int.negSucc 172960729815739, Int.negSucc 78572818267597, Int.ofNat 131097150849518, Int.negSucc 12544374980348, Int.negSucc 47080675514985, Int.negSucc 241359118451, Int.ofNat 25149739289692, Int.ofNat 21760290397349,
    Int.negSucc 50410862120009, Int.negSucc 851797306390, Int.ofNat 59808012371444, Int.negSucc 30325643340456, Int.negSucc 41939020328336, Int.ofNat 42765176414299, Int.ofNat 18241038381781, Int.negSucc 37658636320356,
    Int.negSucc 3663554786932, Int.ofNat 26306066738373, Int.negSucc 1130012128881, Int.negSucc 15971323834885, Int.ofNat 1137303025600, Int.ofNat 8794457760423, Int.negSucc 187122787081, Int.negSucc 4485539712406,
    Int.negSucc 348513443517, Int.ofNat 2146830224260, Int.ofNat 430888940639, Int.negSucc 974158177866, Int.negSucc 325639489637, Int.ofNat 424392034255, Int.ofNat 207846891984, Int.negSucc 185861730825,
    Int.negSucc 131477291588, Int.ofNat 102973445648, Int.ofNat 77729412838, Int.negSucc 85775637312, Int.negSucc 20160158963, Int.ofNat 64421063433, Int.negSucc 22655496964, Int.negSucc 20381204148,
    Int.ofNat 21465091930, Int.negSucc 8827971114, Int.negSucc 1502108511, Int.ofNat 6242530883, Int.negSucc 2592326870, Int.ofNat 1024730893, Int.negSucc 153533630, Int.negSucc 519416498,
    Int.ofNat 35916291, Int.negSucc 187212675, Int.negSucc 2215697, Int.negSucc 27372124, Int.negSucc 1733303, Int.negSucc 2287127, Int.negSucc 222141, Int.negSucc 115947,
    Int.negSucc 16749, Int.negSucc 2789, Int.negSucc 1413, Int.ofNat 100, Int.negSucc 146, Int.ofNat 14, Int.negSucc 11, Int.ofNat 0
]
]

private def bx_LL_3_r2_e0_p2 : List (List Int) := [
  [
    Int.negSucc 1003218196773969, Int.ofNat 1733537582375221, Int.negSucc 1054568795179408, Int.ofNat 310508431344384, Int.ofNat 167097867761859, Int.negSucc 270399734062506, Int.ofNat 177576732715332, Int.negSucc 159161449631912,
    Int.ofNat 275283751347664, Int.negSucc 307038588384211, Int.ofNat 69530445120887, Int.ofNat 257821462032418, Int.negSucc 306653065529556, Int.ofNat 18291943294800, Int.ofNat 239398825570798, Int.negSucc 172960729815739,
    Int.negSucc 67281223753956, Int.ofNat 154653307827426, Int.negSucc 44082053068589, Int.negSucc 53453365215294, Int.ofNat 27526661634599, Int.ofNat 27260463706254, Int.negSucc 6478983907460, Int.negSucc 46080657864443,
    Int.ofNat 33429217235162, Int.ofNat 35520774781439, Int.negSucc 59191493703729, Int.negSucc 2879286832901, Int.ofNat 55614985421957, Int.negSucc 20649076988473, Int.negSucc 36206479815370, Int.ofNat 26953999638731,
    Int.ofNat 18825028870016, Int.negSucc 22795933736011, Int.negSucc 9025749049569, Int.ofNat 15482189028825, Int.ofNat 4685919652256, Int.negSucc 8963555577679, Int.negSucc 2785811080736, Int.ofNat 4538995512735,
    Int.ofNat 1732716928462, Int.negSucc 2054182797121, Int.negSucc 1028524508621, Int.ofNat 851372415226, Int.ofNat 569157869896, Int.negSucc 331512336465, Int.negSucc 305341215829, Int.ofNat 127106228172,
    Int.ofNat 176231561377, Int.negSucc 66616874898, Int.negSucc 108567791551, Int.ofNat 65836123482, Int.ofNat 45524033328, Int.negSucc 58276207227, Int.ofNat 9482371829, Int.ofNat 21615395386,
    Int.negSucc 22527330585, Int.ofNat 5537132430, Int.ofNat 5403516535, Int.negSucc 4011083617, Int.ofNat 3031442695, Int.negSucc 652786900, Int.negSucc 440822089, Int.ofNat 58336395,
    Int.negSucc 324450004, Int.ofNat 4296093, Int.negSucc 60268036, Int.negSucc 2985611, Int.negSucc 5946571, Int.negSucc 529140, Int.negSucc 352112, Int.negSucc 43581,
    Int.negSucc 11338, Int.negSucc 3299, Int.ofNat 93, Int.negSucc 346, Int.ofNat 38, Int.negSucc 31, Int.ofNat 2, Int.negSucc 1
],
  [
    Int.negSucc 4821285363763, Int.ofNat 41291251296826, Int.negSucc 113061924963494, Int.ofNat 168131358424897, Int.negSucc 170432049089600, Int.ofNat 128727741059663, Int.negSucc 85932987666492, Int.ofNat 56695730794865,
    Int.negSucc 7690264980714, Int.negSucc 85959186544431, Int.ofNat 158396430157513, Int.negSucc 98866686237434, Int.negSucc 80438202118380, Int.ofNat 200195660514911, Int.negSucc 113633057465448, Int.negSucc 78572818267597,
    Int.ofNat 154653307827426, Int.negSucc 56738304681369, Int.negSucc 53886558521789, Int.ofNat 47757700559178, Int.ofNat 17490387622253, Int.negSucc 26150422388592, Int.negSucc 28189258216269, Int.ofNat 49522517279174,
    Int.ofNat 3990092977244, Int.negSucc 60129052307281, Int.ofNat 36177205224157, Int.ofNat 37707825771061, Int.negSucc 52093186131520, Int.negSucc 7894942337329, Int.ofNat 43629345916291, Int.negSucc 9255276998866,
    Int.negSucc 28538521474303, Int.ofNat 12802659262210, Int.ofNat 16883222113394, Int.negSucc 9703132428336, Int.negSucc 9727472355068, Int.ofNat 5563439065074, Int.ofNat 5498161882567, Int.negSucc 2631784631709,
    Int.negSucc 2985784767460, Int.ofNat 1069272590276, Int.ofNat 1537767116771, Int.negSucc 379671711440, Int.negSucc 755779399343, Int.ofNat 113459025996, Int.ofNat 367366392728, Int.negSucc 21922061988,
    Int.negSucc 196051659279, Int.ofNat 9977738569, Int.ofNat 120114372320, Int.negSucc 37433104017, Int.negSucc 58348568412, Int.ofNat 53540561849, Int.ofNat 1016088995, Int.negSucc 29693117578,
    Int.ofNat 16871302514, Int.negSucc 987733326, Int.negSucc 4136099145, Int.ofNat 5599256621, Int.negSucc 1696781079, Int.ofNat 113972916, Int.ofNat 29982059, Int.negSucc 489861682,
    Int.ofNat 22406216, Int.negSucc 122183268, Int.negSucc 3980959, Int.negSucc 14399834, Int.negSucc 1155310, Int.negSucc 989861, Int.negSucc 111156, Int.negSucc 39153,
    Int.negSucc 7798, Int.negSucc 284, Int.negSucc 775, Int.ofNat 88, Int.negSucc 80, Int.ofNat 7, Int.negSucc 5, Int.ofNat 0
],
  [
    Int.ofNat 12339192812302, Int.negSucc 24591439636245, Int.ofNat 23572115409195, Int.negSucc 14588938703550, Int.negSucc 367506040386, Int.ofNat 16897074776062, Int.negSucc 26513963034928, Int.ofNat 30856591176403,
    Int.negSucc 27857947998339, Int.ofNat 6680724654663, Int.ofNat 47587695642781, Int.negSucc 111286606030326, Int.ofNat 117018592369600, Int.negSucc 25116713697518, Int.negSucc 99105755807963, Int.ofNat 131097150849518,
    Int.negSucc 44082053068589, Int.negSucc 53886558521789, Int.ofNat 54608618547484, Int.ofNat 10410218176743, Int.negSucc 35295242871005, Int.negSucc 9718297210645, Int.ofNat 51995560381268, Int.negSucc 22295920025758,
    Int.negSucc 44240644555243, Int.ofNat 57408011109339, Int.ofNat 4778772732110, Int.negSucc 58456940649439, Int.ofNat 27927590499005, Int.ofNat 35464131453347, Int.negSucc 36977336123574, Int.negSucc 12621927639981,
    Int.ofNat 30543307508713, Int.ofNat 603146294015, Int.negSucc 20278644894842, Int.ofNat 2556994572714, Int.ofNat 11895133968589, Int.negSucc 1967993900927, Int.negSucc 6452095366139, Int.ofNat 840864921698,
    Int.ofNat 3305666247806, Int.negSucc 178563723171, Int.negSucc 1615001964078, Int.negSucc 55378533005, Int.ofNat 759685654815, Int.ofNat 92787184984, Int.negSucc 355373357041, Int.negSucc 76683280000,
    Int.ofNat 187529407408, Int.ofNat 43073380962, Int.negSucc 124687478030, Int.ofNat 6348476571, Int.ofNat 75265424092, Int.negSucc 39234713341, Int.negSucc 16720823546, Int.ofNat 26516097746,
    Int.negSucc 13813196080, Int.negSucc 728232976, Int.ofNat 7334186002, Int.negSucc 3308229259, Int.ofNat 1477278979, Int.negSucc 171557829, Int.negSucc 606389641, Int.ofNat 56292120,
    Int.negSucc 226785425, Int.negSucc 2605167, Int.negSucc 32505636, Int.negSucc 2268655, Int.negSucc 2594077, Int.negSucc 271885, Int.negSucc 121226, Int.negSucc 18833,
    Int.negSucc 2160, Int.negSucc 1663, Int.ofNat 178, Int.negSucc 189, Int.ofNat 20, Int.negSucc 15, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 10751228224501, Int.ofNat 21378387419444, Int.negSucc 23039416569240, Int.ofNat 24493629727403, Int.negSucc 28744988431341, Int.ofNat 34600495879310, Int.negSucc 44054438465468, Int.ofNat 53239769460380,
    Int.negSucc 62085964654631, Int.ofNat 64932100737810, Int.negSucc 53944765075468, Int.ofNat 14747508406450, Int.ofNat 48816636380831, Int.negSucc 99053436961714, Int.ofNat 87213339809313, Int.negSucc 12544374980348,
    Int.negSucc 53453365215294, Int.ofNat 47757700559178, Int.ofNat 10410218176743, Int.negSucc 37414378679391, Int.negSucc 625276226396, Int.ofNat 48670266113356, Int.negSucc 38480040519543, Int.negSucc 25792773540704,
    Int.ofNat 63768041328568, Int.negSucc 24835071860386, Int.negSucc 44036992147305, Int.ofNat 53140370948992, Int.ofNat 8284645934557, Int.negSucc 48180758861689, Int.ofNat 14777710460293, Int.ofNat 29950258013429,
    Int.negSucc 21099417386430, Int.negSucc 14918405685183, Int.ofNat 17917612378588, Int.ofNat 6843382415714, Int.negSucc 11989966591890, Int.negSucc 3362240070739, Int.ofNat 6828673956442, Int.ofNat 1871797651650,
    Int.negSucc 3444527657651, Int.negSucc 1091020771039, Int.ofNat 1590560769700, Int.ofNat 614383570887, Int.negSucc 695166151075, Int.negSucc 332564578746, Int.ofNat 301051862951, Int.ofNat 185998145672,
    Int.negSucc 151142911418, Int.negSucc 104714178530, Int.ofNat 106893406739, Int.ofNat 33138508496, Int.negSucc 74127364920, Int.ofNat 22299949443, Int.ofNat 22933026024, Int.negSucc 28741530407,
    Int.ofNat 8114196210, Int.ofNat 5690387331, Int.negSucc 4936787646, Int.ofNat 3812403631, Int.negSucc 755779650, Int.negSucc 500880118, Int.ofNat 96132044, Int.negSucc 381403335,
    Int.ofNat 5841354, Int.negSucc 68382711, Int.negSucc 3889183, Int.negSucc 6363892, Int.negSucc 626753, Int.negSucc 344770, Int.negSucc 46085, Int.negSucc 8967,
    Int.negSucc 3505, Int.ofNat 292, Int.negSucc 416, Int.ofNat 50, Int.negSucc 38, Int.ofNat 3, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 27238230807901, Int.negSucc 53793681920739, Int.ofNat 53166917334804, Int.negSucc 50724227163522, Int.ofNat 47640108181175, Int.negSucc 41278835353621, Int.ofNat 32510403305125, Int.negSucc 18086122765609,
    Int.negSucc 88661214442, Int.ofNat 23867701544007, Int.negSucc 47763029786802, Int.ofNat 66210360121463, Int.negSucc 63166237796661, Int.ofNat 31001545159494, Int.ofNat 18299399738176, Int.negSucc 47080675514985,
    Int.ofNat 27526661634599, Int.ofNat 17490387622253, Int.negSucc 35295242871005, Int.negSucc 625276226396, Int.ofNat 46485169682104, Int.negSucc 43967845856826, Int.negSucc 12313428410875, Int.ofNat 62169886718334,
    Int.negSucc 43482464058325, Int.negSucc 24523814332324, Int.ofNat 61760827092810, Int.negSucc 21638010147388, Int.negSucc 40826033301099, Int.ofNat 39718208211588, Int.ofNat 12505641230667, Int.negSucc 34611135029909,
    Int.ofNat 3902538437662, Int.ofNat 23067496764783, Int.negSucc 8117645661987, Int.negSucc 13678548296973, Int.ofNat 6508833211849, Int.ofNat 7695632326594, Int.negSucc 3835076504944, Int.negSucc 4164028172348,
    Int.ofNat 1898327497028, Int.ofNat 2154769938284, Int.negSucc 843509523683, Int.negSucc 1065350893348, Int.ofNat 350776226564, Int.ofNat 513412568684, Int.negSucc 141184405651, Int.negSucc 259485422830,
    Int.ofNat 72455779077, Int.ofNat 143128279839, Int.negSucc 72303456960, Int.negSucc 61090634439, Int.ofNat 71305181361, Int.negSucc 4439478851, Int.negSucc 34679862753, Int.ofNat 21396865629,
    Int.negSucc 2130938276, Int.negSucc 5078560929, Int.ofNat 6718984445, Int.negSucc 1961802955, Int.ofNat 111405791, Int.ofNat 93791715, Int.negSucc 569775788, Int.ofNat 29061595,
    Int.negSucc 133857427, Int.negSucc 5449478, Int.negSucc 14651734, Int.negSucc 1343489, Int.negSucc 912264, Int.negSucc 111991, Int.negSucc 30080, Int.negSucc 7438,
    Int.ofNat 282, Int.negSucc 859, Int.ofNat 116, Int.negSucc 93, Int.ofNat 8, Int.negSucc 6, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1924075211104, Int.negSucc 4812498200513, Int.ofNat 7655131002931, Int.negSucc 12351764630121, Int.ofNat 18481970618159, Int.negSucc 25918323624890, Int.ofNat 33254603494574, Int.negSucc 39900414881242,
    Int.ofNat 42798596119410, Int.negSucc 41010940534100, Int.ofNat 30740552079442, Int.negSucc 13258324338747, Int.negSucc 9864721889116, Int.ofNat 26278313091882, Int.negSucc 24332689725657, Int.negSucc 241359118451,
    Int.ofNat 27260463706254, Int.negSucc 26150422388592, Int.negSucc 9718297210645, Int.ofNat 48670266113356, Int.negSucc 43967845856826, Int.negSucc 7328398737100, Int.ofNat 58008807276057, Int.negSucc 52896282799356,
    Int.negSucc 8476709546980, Int.ofNat 59359561060521, Int.negSucc 41817142774277, Int.negSucc 22849896009459, Int.ofNat 52110516190969, Int.negSucc 11400293667367, Int.negSucc 34775185034038, Int.ofNat 24399869114716,
    Int.ofNat 14949727485252, Int.negSucc 22203365745577, Int.negSucc 3697708245974, Int.ofNat 15201370343621, Int.negSucc 115421801018, Int.negSucc 8953542620358, Int.ofNat 586747378051, Int.ofNat 4812004832149,
    Int.negSucc 285128602335, Int.negSucc 2428502244557, Int.ofNat 57169897494, Int.ofNat 1169865315188, Int.ofNat 22453604393, Int.negSucc 551213748620, Int.negSucc 34990742055, Int.ofNat 276908862578,
    Int.ofNat 16612798027, Int.negSucc 163799580995, Int.ofNat 25205841027, Int.ofNat 89455621564, Int.negSucc 52338458925, Int.negSucc 17694406825, Int.ofNat 32502042499, Int.negSucc 16905557870,
    Int.negSucc 1341313274, Int.ofNat 8795623374, Int.negSucc 3862043517, Int.ofNat 1572546460, Int.negSucc 70581426, Int.negSucc 724218341, Int.ofNat 75251360, Int.negSucc 243016554,
    Int.negSucc 4943356, Int.negSucc 31704036, Int.negSucc 2644944, Int.negSucc 2262558, Int.negSucc 264548, Int.negSucc 89064, Int.negSucc 16213, Int.negSucc 414,
    Int.negSucc 1678, Int.ofNat 247, Int.negSucc 209, Int.ofNat 21, Int.negSucc 15, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 13210484881079, Int.ofNat 26152910274450, Int.negSucc 25995380176082, Int.ofNat 25063650143075, Int.negSucc 23584326541359, Int.ofNat 20766222727320, Int.negSucc 16426916092107, Int.ofNat 10545855108897,
    Int.negSucc 3003791053194, Int.negSucc 4267734549249, Int.ofNat 10517464223437, Int.negSucc 11308799273058, Int.ofNat 6022877706941, Int.ofNat 7630212500465, Int.negSucc 21480108577324, Int.ofNat 25149739289692,
    Int.negSucc 6478983907460, Int.negSucc 28189258216269, Int.ofNat 51995560381268, Int.negSucc 38480040519543, Int.negSucc 12313428410875, Int.ofNat 58008807276057, Int.negSucc 55810045015755, Int.ofNat 1465719184256,
    Int.ofNat 54741399319068, Int.negSucc 52529778243253, Int.negSucc 4639119002174, Int.ofNat 51416835714470, Int.negSucc 32238831544530, Int.negSucc 23199023709968, Int.ofNat 37565755178126, Int.negSucc 926516871680,
    Int.negSucc 26680834439405, Int.ofNat 11200946754002, Int.ofNat 14985279569576, Int.negSucc 11529176430000, Int.negSucc 7581532683805, Int.ofNat 8094160779580, Int.ofNat 3772199718809, Int.negSucc 4633499854095,
    Int.negSucc 1902938718242, Int.ofNat 2330093560148, Int.ofNat 955674256189, Int.negSucc 1082305362071, Int.negSucc 470647872071, Int.ofNat 486605207008, Int.ofNat 236871569026, Int.negSucc 236428521942,
    Int.negSucc 120354164985, Int.ofNat 146811012554, Int.ofNat 34063728114, Int.negSucc 93020640302, Int.ofNat 28033054511, Int.ofNat 29176568882, Int.negSucc 34373088159, Int.ofNat 8474857060,
    Int.ofNat 7507004691, Int.negSucc 6007251018, Int.ofNat 4103732459, Int.negSucc 612299499, Int.negSucc 692461889, Int.ofNat 143996445, Int.negSucc 406788086, Int.ofNat 2330022,
    Int.negSucc 64520507, Int.negSucc 4706914, Int.negSucc 5283991, Int.negSucc 597394, Int.negSucc 241038, Int.negSucc 36411, Int.negSucc 3485, Int.negSucc 3139,
    Int.ofNat 475, Int.negSucc 437, Int.ofNat 52, Int.negSucc 39, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1925004986507, Int.ofNat 4550472693185, Int.negSucc 4326730442185, Int.ofNat 5329295357845, Int.negSucc 5153880168495, Int.ofNat 5574282351820, Int.negSucc 4220077772973, Int.ofNat 2286549526769,
    Int.ofNat 2061224559504, Int.negSucc 7958983191221, Int.ofNat 15250209687062, Int.negSucc 22247497371740, Int.ofNat 24856799695678, Int.negSucc 20265202158413, Int.ofNat 3197995228840, Int.ofNat 21760290397349,
    Int.negSucc 46080657864443, Int.ofNat 49522517279174, Int.negSucc 22295920025758, Int.negSucc 25792773540704, Int.ofNat 62169886718334, Int.negSucc 52896282799356, Int.ofNat 1465719184256, Int.ofNat 52848576999171,
    Int.negSucc 57972582188865, Int.ofNat 7104704937828, Int.ofNat 46137684420719, Int.negSucc 45338550673601, Int.negSucc 6516230499661, Int.ofNat 41554910053268, Int.negSucc 18442013352626, Int.negSucc 21194484807403,
    Int.ofNat 23287358727909, Int.ofNat 5574043593743, Int.negSucc 18405435012094, Int.ofNat 1016516927210, Int.ofNat 11876617604836, Int.negSucc 2202674705289, Int.negSucc 6781898251970, Int.ofNat 1610644688171,
    Int.ofNat 3544847775498, Int.negSucc 894612355837, Int.negSucc 1730277157001, Int.ofNat 440119110032, Int.ofNat 806908888933, Int.negSucc 205315355194, Int.negSucc 380789481988, Int.ofNat 109696816870,
    Int.ofNat 192264251338, Int.negSucc 94469098378, Int.negSucc 80320086229, Int.ofNat 86854154519, Int.negSucc 639639655, Int.negSucc 43598843406, Int.ofNat 24068011756, Int.negSucc 153520730,
    Int.negSucc 7030712877, Int.ofNat 7482079706, Int.negSucc 1815682596, Int.negSucc 215864991, Int.ofNat 206727086, Int.negSucc 621188445, Int.ofNat 24982630, Int.negSucc 123494542,
    Int.negSucc 7362303, Int.negSucc 11654753, Int.negSucc 1275104, Int.negSucc 606663, Int.negSucc 83053, Int.negSucc 13322, Int.negSucc 5756, Int.ofNat 812,
    Int.negSucc 852, Int.ofNat 119, Int.negSucc 90, Int.ofNat 7, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def bx_LL_3_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 7617947518706, Int.ofNat 15188339483521, Int.negSucc 17038919532501, Int.ofNat 18722168908032, Int.negSucc 22175651326000, Int.ofNat 25061713746721, Int.negSucc 29029891921469, Int.ofNat 31184419915613,
    Int.negSucc 32459697617418, Int.ofNat 29437449665620, Int.negSucc 22346118391756, Int.ofNat 8777707108593, Int.ofNat 9822276865818, Int.negSucc 30689210787016, Int.ofNat 47561772050000, Int.negSucc 50410862120009,
    Int.ofNat 33429217235162, Int.ofNat 3990092977244, Int.negSucc 44240644555243, Int.ofNat 63768041328568, Int.negSucc 43482464058325, Int.negSucc 8476709546980, Int.ofNat 54741399319068, Int.negSucc 57972582188865,
    Int.ofNat 10903521926947, Int.ofNat 43251667037564, Int.negSucc 51031229735362, Int.ofNat 6563500782293, Int.ofNat 39137939766827, Int.negSucc 32657403214044, Int.negSucc 10542114215055, Int.ofNat 30033984994524,
    Int.negSucc 7440954651081, Int.negSucc 17857667064787, Int.ofNat 11902246824568, Int.ofNat 8370458146839, Int.negSucc 9638238449013, Int.negSucc 3504376104380, Int.ofNat 6080261456957, Int.ofNat 1456632418514,
    Int.negSucc 3343461518547, Int.negSucc 629122865400, Int.ofNat 1686598630356, Int.ofNat 274794150870, Int.negSucc 808034069803, Int.negSucc 120440627018, Int.ofNat 394377655059, Int.ofNat 44002028408,
    Int.negSucc 218183666042, Int.ofNat 18863262267, Int.ofNat 117472424447, Int.negSucc 57086321259, Int.negSucc 29667309955, Int.ofNat 39898757231, Int.negSucc 15868598871, Int.negSucc 4530064149,
    Int.ofNat 10643054870, Int.negSucc 3902940554, Int.ofNat 1051099217, Int.ofNat 176097495, Int.negSucc 847835879, Int.ofNat 75469846, Int.negSucc 222159703, Int.negSucc 9478445,
    Int.negSucc 24328083, Int.negSucc 2552982, Int.negSucc 1433899, Int.negSucc 188183, Int.negSucc 40349, Int.negSucc 10645, Int.ofNat 1159, Int.negSucc 1551,
    Int.ofNat 254, Int.negSucc 197, Int.ofNat 17, Int.negSucc 13, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 19686936763975, Int.negSucc 38722115188952, Int.ofNat 38079222651937, Int.negSucc 35764558990146, Int.ofNat 32883388863641, Int.negSucc 27326072506428, Int.ofNat 20270746902594, Int.negSucc 9472784287913,
    Int.negSucc 3179686190476, Int.ofNat 19010561410544, Int.negSucc 34333172449802, Int.ofNat 47938092281149, Int.negSucc 54077036095540, Int.ofNat 49407712027768, Int.negSucc 30610549913433, Int.negSucc 851797306390,
    Int.ofNat 35520774781439, Int.negSucc 60129052307281, Int.ofNat 57408011109339, Int.negSucc 24835071860386, Int.negSucc 24523814332324, Int.ofNat 59359561060521, Int.negSucc 52529778243253, Int.ofNat 7104704937828,
    Int.ofNat 43251667037564, Int.negSucc 52352656657989, Int.ofNat 12271684800470, Int.ofNat 34811822217233, Int.negSucc 40134148210808, Int.ofNat 440382619986, Int.ofNat 31711097214228, Int.negSucc 18793587080455,
    Int.negSucc 12631380316574, Int.ofNat 19641826485125, Int.ofNat 108535725525, Int.negSucc 13754101546103, Int.ofNat 3960061437356, Int.ofNat 7993109017502, Int.negSucc 3648629711194, Int.negSucc 4188569450600,
    Int.ofNat 2293394605149, Int.ofNat 2049813097179, Int.negSucc 1213753147703, Int.negSucc 952234024940, Int.ofNat 591326282812, Int.ofNat 435970898065, Int.negSucc 294993313938, Int.negSucc 203100453479,
    Int.ofNat 179694868267, Int.ofNat 69933884718, Int.negSucc 116775886321, Int.ofNat 17611926565, Int.ofNat 44122704263, Int.negSucc 37350370462, Int.ofNat 4321868920, Int.ofNat 11415200902,
    Int.negSucc 6761945622, Int.ofNat 3443361536, Int.negSucc 127804782, Int.negSucc 988313166, Int.ofNat 166476026, Int.negSucc 375020769, Int.negSucc 7900579, Int.negSucc 48130116,
    Int.negSucc 4765254, Int.negSucc 3201516, Int.negSucc 415177, Int.negSucc 107481, Int.negSucc 20393, Int.ofNat 1114, Int.negSucc 2638, Int.ofNat 506,
    Int.negSucc 401, Int.ofNat 41, Int.negSucc 31, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 8102648595535, Int.negSucc 17177932416840, Int.ofNat 19930532952564, Int.negSucc 24576445994432, Int.ofNat 30564889197238, Int.negSucc 38001496058511, Int.ofNat 45358808989011, Int.negSucc 52567126845354,
    Int.ofNat 56550757690260, Int.negSucc 57100012165842, Int.ofNat 49972708784757, Int.negSucc 36094710268084, Int.ofNat 12883984671275, Int.ofNat 14438647255497, Int.negSucc 42187351760999, Int.ofNat 59808012371444,
    Int.negSucc 59191493703729, Int.ofNat 36177205224157, Int.ofNat 4778772732110, Int.negSucc 44036992147305, Int.ofNat 61760827092810, Int.negSucc 41817142774277, Int.negSucc 4639119002174, Int.ofNat 46137684420719,
    Int.negSucc 51031229735362, Int.ofNat 12271684800470, Int.ofNat 32780769183121, Int.negSucc 41960418672593, Int.ofNat 8449154412142, Int.ofNat 29278153186849, Int.negSucc 26570422298757, Int.negSucc 5726077530316,
    Int.ofNat 22586712197028, Int.negSucc 8206215517742, Int.negSucc 12653582610158, Int.ofNat 11121547941004, Int.ofNat 5463991109045, Int.negSucc 8645383637185, Int.negSucc 1934000693110, Int.ofNat 5265622364889,
    Int.ofNat 555527573814, Int.negSucc 2767627592749, Int.negSucc 100334180429, Int.ofNat 1324258936054, Int.negSucc 19281272640, Int.negSucc 612840402991, Int.ofNat 47056268350, Int.ofNat 296495742348,
    Int.negSucc 75978281564, Int.negSucc 132397326809, Int.ofNat 91311445370, Int.ofNat 21785536870, Int.negSucc 56091491219, Int.ofNat 21124778296, Int.ofNat 6708054537, Int.negSucc 9568161669,
    Int.ofNat 7084198010, Int.negSucc 993229659, Int.negSucc 859105396, Int.ofNat 300792754, Int.negSucc 592297381, Int.ofNat 4004024, Int.negSucc 90348955, Int.negSucc 8234268,
    Int.negSucc 6777849, Int.negSucc 879875, Int.negSucc 261916, Int.negSucc 40875, Int.negSucc 424, Int.negSucc 4212, Int.ofNat 942, Int.negSucc 763,
    Int.ofNat 93, Int.negSucc 70, Int.ofNat 4, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29386277406697, Int.ofNat 58134014609900, Int.negSucc 58101453856768, Int.ofNat 56399861797024, Int.negSucc 54379436552869, Int.ofNat 49602310410793, Int.negSucc 42846986507059, Int.ofNat 32097310888153,
    Int.negSucc 17911563482059, Int.ofNat 7309016867, Int.ofNat 20280612484366, Int.negSucc 39726164714353, Int.ofNat 55411905205552, Int.negSucc 60734960836779, Int.ofNat 53646842444754, Int.negSucc 30325643340456,
    Int.negSucc 2879286832901, Int.ofNat 37707825771061, Int.negSucc 58456940649439, Int.ofNat 53140370948992, Int.negSucc 21638010147388, Int.negSucc 22849896009459, Int.ofNat 51416835714470, Int.negSucc 45338550673601,
    Int.ofNat 6563500782293, Int.ofNat 34811822217233, Int.negSucc 41960418672593, Int.ofNat 11381378363697, Int.ofNat 26015954230102, Int.negSucc 30956479258750, Int.ofNat 1374097259351, Int.ofNat 22434977335365,
    Int.negSucc 14646492431357, Int.negSucc 8123254272052, Int.ofNat 14888590135155, Int.negSucc 295332497551, Int.negSucc 10316055813558, Int.ofNat 2794520183555, Int.ofNat 5869427027066, Int.negSucc 2528883939317,
    Int.negSucc 2928217867316, Int.ofNat 1633900765219, Int.ofNat 1319319465365, Int.negSucc 903225289998, Int.negSucc 553323326624, Int.ofNat 474299255082, Int.ofNat 218979289948, Int.negSucc 271162119389,
    Int.negSucc 52622210859, Int.ofNat 158699862276, Int.negSucc 36600797208, Int.negSucc 57534668559, Int.ofNat 43792324976, Int.negSucc 6543046128, Int.negSucc 10456213284, Int.ofNat 11593014180,
    Int.negSucc 2780727189, Int.negSucc 179899666, Int.ofNat 452274230, Int.negSucc 870736753, Int.ofNat 37867577, Int.negSucc 161075539, Int.negSucc 13032767, Int.negSucc 13640453,
    Int.negSucc 1777532, Int.negSucc 595143, Int.negSucc 84662, Int.negSucc 6006, Int.negSucc 6375, Int.ofNat 1629, Int.negSucc 1357, Int.ofNat 195,
    Int.negSucc 151, Int.ofNat 10, Int.negSucc 7, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 258523302070, Int.ofNat 941793412079, Int.negSucc 3480530021261, Int.ofNat 8921709740654, Int.negSucc 15318582659821, Int.ofNat 24273734188867, Int.negSucc 33413688862870, Int.ofNat 43612361965356,
    Int.negSucc 51752998625327, Int.ofNat 57476515733437, Int.negSucc 57307670289540, Int.ofNat 50136644593008, Int.negSucc 34385806604183, Int.ofNat 10772747675376, Int.ofNat 16459189124767, Int.negSucc 41939020328336,
    Int.ofNat 55614985421957, Int.negSucc 52093186131520, Int.ofNat 27927590499005, Int.ofNat 8284645934557, Int.negSucc 40826033301099, Int.ofNat 52110516190969, Int.negSucc 32238831544530, Int.negSucc 6516230499661,
    Int.ofNat 39137939766827, Int.negSucc 40134148210808, Int.ofNat 8449154412142, Int.ofNat 26015954230102, Int.negSucc 32376636866647, Int.ofNat 6335734627873, Int.ofNat 21481888635947, Int.negSucc 19679494357708,
    Int.negSucc 3196795721729, Int.ofNat 15958852036677, Int.negSucc 6437291789231, Int.negSucc 8322036076575, Int.ofNat 7781380619875, Int.ofNat 3165644381649, Int.negSucc 5716419411993, Int.negSucc 825054869683,
    Int.ofNat 3365407249377, Int.ofNat 29531138528, Int.negSucc 1731343787355, Int.ofNat 148413462014, Int.ofNat 826017880022, Int.negSucc 149458833047, Int.negSucc 390497147100, Int.ofNat 140469348267,
    Int.ofNat 165819083122, Int.negSucc 123569200919, Int.negSucc 25455201280, Int.ofNat 64346601556, Int.negSucc 29615071880, Int.negSucc 6511269497, Int.ofNat 15776084692, Int.negSucc 5800195768,
    Int.ofNat 1407971691, Int.ofNat 538192065, Int.negSucc 1180701971, Int.ofNat 111149031, Int.negSucc 272949834, Int.negSucc 18525636, Int.negSucc 26143354, Int.negSucc 3410596,
    Int.negSucc 1274359, Int.negSucc 176683, Int.negSucc 20906, Int.negSucc 9327, Int.ofNat 2607, Int.negSucc 2249, Int.ofNat 389, Int.negSucc 304,
    Int.ofNat 23, Int.negSucc 17, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26652929846307, Int.negSucc 53798130901378, Int.ofNat 53617374743278, Int.negSucc 54088629496202, Int.ofNat 53084734584618, Int.negSucc 51730284326281, Int.ofNat 47399943116560, Int.negSucc 41259928161675,
    Int.ofNat 30612974706223, Int.negSucc 17273891716237, Int.negSucc 271026708835, Int.ofNat 18620397393826, Int.negSucc 36437187602254, Int.ofNat 48777337656345, Int.negSucc 51776693562672, Int.ofNat 42765176414299,
    Int.negSucc 20649076988473, Int.negSucc 7894942337329, Int.ofNat 35464131453347, Int.negSucc 48180758861689, Int.ofNat 39718208211588, Int.negSucc 11400293667367, Int.negSucc 23199023709968, Int.ofNat 41554910053268,
    Int.negSucc 32657403214044, Int.ofNat 440382619986, Int.ofNat 29278153186849, Int.negSucc 30956479258750, Int.ofNat 6335734627873, Int.ofNat 21044855709271, Int.negSucc 22906783127192, Int.ofNat 144552754237,
    Int.ofNat 16537060663729, Int.negSucc 10872766086902, Int.negSucc 5107435369875, Int.ofNat 11079605429733, Int.negSucc 1381193234939, Int.negSucc 7420031191913, Int.ofNat 2928911789242, Int.ofNat 3991401868846,
    Int.negSucc 2330007661567, Int.negSucc 1846807259866, Int.ofNat 1398574347689, Int.ofNat 762033470154, Int.negSucc 742878423481, Int.negSucc 282643428460, Int.ofNat 395457313358, Int.ofNat 60260315636,
    Int.negSucc 206644697885, Int.ofNat 49400271189, Int.ofNat 68632052178, Int.negSucc 59818519084, Int.ofNat 5638086716, Int.ofNat 17437187532, Int.negSucc 10087508388, Int.ofNat 4278338471,
    Int.ofNat 388466727, Int.negSucc 1451528834, Int.ofNat 246115524, Int.negSucc 439939129, Int.negSucc 22647267, Int.negSucc 47787318, Int.negSucc 6206620, Int.negSucc 2587566,
    Int.negSucc 362695, Int.negSucc 55194, Int.negSucc 13662, Int.ofNat 3819, Int.negSucc 3460, Int.ofNat 729, Int.negSucc 579, Int.ofNat 51,
    Int.negSucc 39, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5402303132504, Int.ofNat 9975729881315, Int.negSucc 7692759646212, Int.ofNat 3772854873610, Int.ofNat 1779419822108, Int.negSucc 8698056325871, Int.ofNat 17193032599390, Int.negSucc 25933650020324,
    Int.ofNat 35196383489384, Int.negSucc 42038599937306, Int.ofNat 46785768129646, Int.negSucc 45210506853278, Int.ofNat 38493465696903, Int.negSucc 23446150236324, Int.ofNat 4005426551957, Int.ofNat 18241038381781,
    Int.negSucc 36206479815370, Int.ofNat 43629345916291, Int.negSucc 36977336123574, Int.ofNat 14777710460293, Int.ofNat 12505641230667, Int.negSucc 34775185034038, Int.ofNat 37565755178126, Int.negSucc 18442013352626,
    Int.negSucc 10542114215055, Int.ofNat 31711097214228, Int.negSucc 26570422298757, Int.ofNat 1374097259351, Int.ofNat 21481888635947, Int.negSucc 22906783127192, Int.ofNat 1278262446080, Int.ofNat 17219585317670,
    Int.negSucc 13181240921512, Int.negSucc 3062068720127, Int.ofNat 12286789798487, Int.negSucc 5234578307627, Int.negSucc 7121104436451, Int.ofNat 6543834806008, Int.ofNat 2992305818586, Int.negSucc 4735533435670,
    Int.negSucc 867294368939, Int.ofNat 2666820852393, Int.ofNat 69998621468, Int.negSucc 1295822127845, Int.ofNat 137480833207, Int.ofNat 584135308471, Int.negSucc 174318699734, Int.negSucc 231040403350,
    Int.ofNat 159257806268, Int.ofNat 39349691975, Int.negSucc 88802099639, Int.ofNat 28526503548, Int.ofNat 13469841425, Int.negSucc 15115840403, Int.ofNat 8709295381, Int.negSucc 276499798,
    Int.negSucc 1559281019, Int.ofNat 465767769, Int.negSucc 674907118, Int.negSucc 20954713, Int.negSucc 83409792, Int.negSucc 10709590, Int.negSucc 5001534, Int.negSucc 720536,
    Int.negSucc 126877, Int.negSucc 20961, Int.ofNat 5024, Int.negSucc 4911, Int.ofNat 1289, Int.negSucc 1038, Int.ofNat 108, Int.negSucc 84,
    Int.ofNat 3, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19376646605177, Int.ofNat 39557267662520, Int.negSucc 39425750372291, Int.ofNat 40633165187006, Int.negSucc 40447099411496, Int.ofNat 40751392337411, Int.negSucc 38778025355705, Int.ofNat 35897289938300,
    Int.negSucc 29780587482458, Int.ofNat 21357390417966, Int.negSucc 9786747456751, Int.negSucc 3994972877289, Int.ofNat 17973703940130, Int.negSucc 30810444985837, Int.ofNat 37552996333270, Int.negSucc 37658636320356,
    Int.ofNat 26953999638731, Int.negSucc 9255276998866, Int.negSucc 12621927639981, Int.ofNat 29950258013429, Int.negSucc 34611135029909, Int.ofNat 24399869114716, Int.negSucc 926516871680, Int.negSucc 21194484807403,
    Int.ofNat 30033984994524, Int.negSucc 18793587080455, Int.negSucc 5726077530316, Int.ofNat 22434977335365, Int.negSucc 19679494357708, Int.ofNat 144552754237, Int.ofNat 17219585317670, Int.negSucc 13848515020852,
    Int.negSucc 2476989996705, Int.ofNat 12279989113098, Int.negSucc 7024355594140, Int.negSucc 5555732485928, Int.ofNat 8434151026423, Int.ofNat 780031177036, Int.negSucc 5975852612083, Int.ofNat 1022478647672,
    Int.ofNat 3221758054480, Int.negSucc 1160983120543, Int.negSucc 1431884923909, Int.ofNat 809114082996, Int.ofNat 538910737643, Int.negSucc 490509783755, Int.negSucc 136179020439, Int.ofNat 273181489681,
    Int.negSucc 37650888306, Int.negSucc 102473140591, Int.ofNat 62138139122, Int.ofNat 341446247, Int.negSucc 19540188640, Int.ofNat 14742538828, Int.negSucc 1843430274, Int.negSucc 1322703202,
    Int.ofNat 786110067, Int.negSucc 986068886, Int.negSucc 5637483, Int.negSucc 139177777, Int.negSucc 17524705, Int.negSucc 9225880, Int.negSucc 1373206, Int.negSucc 266301,
    Int.negSucc 34769, Int.ofNat 5683, Int.negSucc 6367, Int.ofNat 2147, Int.negSucc 1751, Int.ofNat 215, Int.negSucc 170, Int.ofNat 7,
    Int.negSucc 5, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r2_e0_p4 : List (List Int) := [
  [
    Int.ofNat 5509370700368, Int.negSucc 10870442138685, Int.ofNat 8983651983316, Int.negSucc 6781085198179, Int.ofNat 2695680237750, Int.ofNat 1650202820032, Int.negSucc 7886496462685, Int.ofNat 13912146275483,
    Int.negSucc 21145727151907, Int.ofNat 26829071262352, Int.negSucc 31806558085648, Int.ofNat 33023492537933, Int.negSucc 30779837250177, Int.ofNat 23242931624240, Int.negSucc 11158425688763, Int.negSucc 3663554786932,
    Int.ofNat 18825028870016, Int.negSucc 28538521474303, Int.ofNat 30543307508713, Int.negSucc 21099417386430, Int.ofNat 3902538437662, Int.ofNat 14949727485252, Int.negSucc 26680834439405, Int.ofNat 23287358727909,
    Int.negSucc 7440954651081, Int.negSucc 12631380316574, Int.ofNat 22586712197028, Int.negSucc 14646492431357, Int.negSucc 3196795721729, Int.ofNat 16537060663729, Int.negSucc 13181240921512, Int.negSucc 2476989996705,
    Int.ofNat 12130747458252, Int.negSucc 7333836402566, Int.negSucc 3975191659447, Int.ofNat 8457241842015, Int.negSucc 1665307948898, Int.negSucc 5529411485713, Int.ofNat 3190091913052, Int.ofNat 2575387863392,
    Int.negSucc 2559477239306, Int.negSucc 851787253218, Int.ofNat 1524117985985, Int.ofNat 124984046762, Int.negSucc 778163254731, Int.ofNat 119073475125, Int.ofNat 340342810625, Int.negSucc 166053763007,
    Int.negSucc 83352475782, Int.ofNat 102481525654, Int.negSucc 25057055799, Int.negSucc 21121107444, Int.ofNat 22055108156, Int.negSucc 4764906264, Int.negSucc 513343561, Int.ofNat 1205604757,
    Int.negSucc 1372929880, Int.ofNat 35168223, Int.negSucc 222258422, Int.negSucc 27200542, Int.negSucc 16267979, Int.negSucc 2501451, Int.negSucc 521745, Int.negSucc 61940,
    Int.ofNat 4864, Int.negSucc 7415, Int.ofNat 3363, Int.negSucc 2775, Int.ofNat 409, Int.negSucc 327, Int.ofNat 15, Int.negSucc 12,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12736164740363, Int.negSucc 25565593694924, Int.ofNat 26003960675805, Int.negSucc 26438533432365, Int.ofNat 27003204734196, Int.negSucc 26974538545381, Int.ofNat 26619006406701, Int.negSucc 24716336069572,
    Int.ofNat 21887112465014, Int.negSucc 16547786235332, Int.ofNat 10035400625107, Int.negSucc 1008148628647, Int.negSucc 8107791829715, Int.ofNat 17488414242258, Int.negSucc 23947544035125, Int.ofNat 26306066738373,
    Int.negSucc 22795933736011, Int.ofNat 12802659262210, Int.ofNat 603146294015, Int.negSucc 14918405685183, Int.ofNat 23067496764783, Int.negSucc 22203365745577, Int.ofNat 11200946754002, Int.ofNat 5574043593743,
    Int.negSucc 17857667064787, Int.ofNat 19641826485125, Int.negSucc 8206215517742, Int.negSucc 8123254272052, Int.ofNat 15958852036677, Int.negSucc 10872766086902, Int.negSucc 3062068720127, Int.ofNat 12279989113098,
    Int.negSucc 7333836402566, Int.negSucc 3337891243459, Int.ofNat 7837835694877, Int.negSucc 3443838807711, Int.negSucc 3998429709335, Int.ofNat 4979295922507, Int.ofNat 849241576638, Int.negSucc 3695116554263,
    Int.ofNat 480017961191, Int.ofNat 2026213152855, Int.negSucc 687678219162, Int.negSucc 904211491490, Int.ofNat 534612140089, Int.ofNat 304872307164, Int.negSucc 334528403488, Int.negSucc 15291896808,
    Int.ofNat 141372637468, Int.negSucc 64402662234, Int.negSucc 16967546061, Int.ofNat 29902019709, Int.negSucc 9474834068, Int.ofNat 1116303828, Int.ofNat 1694650331, Int.negSucc 1822826151,
    Int.ofNat 117289190, Int.negSucc 340077892, Int.negSucc 40047837, Int.negSucc 27454146, Int.negSucc 4351857, Int.negSucc 965560, Int.negSucc 114103, Int.ofNat 1183,
    Int.negSucc 7507, Int.ofNat 4944, Int.negSucc 4118, Int.ofNat 736, Int.negSucc 599, Int.ofNat 33, Int.negSucc 25, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3306653664456, Int.ofNat 6673387298896, Int.negSucc 5419853684466, Int.ofNat 4210599444121, Int.negSucc 1726361944632, Int.negSucc 885506141437, Int.ofNat 4533617154265, Int.negSucc 8395353735323,
    Int.ofNat 12549540914332, Int.negSucc 16627205483974, Int.ofNat 19474246016412, Int.negSucc 21406084826537, Int.ofNat 20085710644814, Int.negSucc 16965670127952, Int.ofNat 9626040909221, Int.negSucc 1130012128881,
    Int.negSucc 9025749049569, Int.ofNat 16883222113394, Int.negSucc 20278644894842, Int.ofNat 17917612378588, Int.negSucc 8117645661987, Int.negSucc 3697708245974, Int.ofNat 14985279569576, Int.negSucc 18405435012094,
    Int.ofNat 11902246824568, Int.ofNat 108535725525, Int.negSucc 12653582610158, Int.ofNat 14888590135155, Int.negSucc 6437291789231, Int.negSucc 5107435369875, Int.ofNat 12286789798487, Int.negSucc 7024355594140,
    Int.negSucc 3975191659447, Int.ofNat 7837835694877, Int.negSucc 4078023118868, Int.negSucc 2702665539099, Int.ofNat 6055898887135, Int.negSucc 1205812771197, Int.negSucc 4342950500985, Int.ofNat 2262967881091,
    Int.ofNat 2160619769066, Int.negSucc 1791640276429, Int.negSucc 778358520286, Int.ofNat 1063020834095, Int.ofNat 128649594260, Int.negSucc 518296256831, Int.ofNat 110659794731, Int.ofNat 168089521068,
    Int.negSucc 117116127012, Int.negSucc 4155740803, Int.ofNat 37184034284, Int.negSucc 16272882037, Int.ofNat 3787250001, Int.ofNat 2189678361, Int.negSucc 2309478549, Int.ofNat 259188073,
    Int.negSucc 499167513, Int.negSucc 55921634, Int.negSucc 44386291, Int.negSucc 7234994, Int.negSucc 1699256, Int.negSucc 208896, Int.negSucc 7188, Int.negSucc 6103,
    Int.ofNat 6804, Int.negSucc 5694, Int.ofNat 1259, Int.negSucc 1042, Int.ofNat 67, Int.negSucc 53, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7801906471624, Int.ofNat 15011830216267, Int.negSucc 15863432855362, Int.ofNat 15421039619087, Int.negSucc 16313692743055, Int.ofNat 15593319327123, Int.negSucc 15936796625322, Int.ofNat 14218150765037,
    Int.negSucc 13098257466750, Int.ofNat 9612210816969, Int.negSucc 6212789139605, Int.ofNat 881832950049, Int.ofNat 4473383149606, Int.negSucc 9867645066214, Int.ofNat 14510482534047, Int.negSucc 15971323834885,
    Int.ofNat 15482189028825, Int.negSucc 9703132428336, Int.ofNat 2556994572714, Int.ofNat 6843382415714, Int.negSucc 13678548296973, Int.ofNat 15201370343621, Int.negSucc 11529176430000, Int.ofNat 1016516927210,
    Int.ofNat 8370458146839, Int.negSucc 13754101546103, Int.ofNat 11121547941004, Int.negSucc 295332497551, Int.negSucc 8322036076575, Int.ofNat 11079605429733, Int.negSucc 5234578307627, Int.negSucc 5555732485928,
    Int.ofNat 8457241842015, Int.negSucc 3443838807711, Int.negSucc 2702665539099, Int.ofNat 6400542569550, Int.negSucc 2584735428538, Int.negSucc 4576403515225, Int.ofNat 3952887423422, Int.ofNat 1974662655525,
    Int.negSucc 2966398972701, Int.negSucc 410988355388, Int.ofNat 1623237917929, Int.negSucc 187042284640, Int.negSucc 687314702899, Int.ofNat 291280014187, Int.ofNat 172800214959, Int.negSucc 180065967858,
    Int.ofNat 19365576975, Int.ofNat 42662755807, Int.negSucc 25207202099, Int.ofNat 7637496854, Int.ofNat 2596840039, Int.negSucc 2794805052, Int.ofNat 479156446, Int.negSucc 703724783,
    Int.negSucc 74027417, Int.negSucc 68804882, Int.negSucc 11507393, Int.negSucc 2854838, Int.negSucc 370402, Int.negSucc 22440, Int.negSucc 2895, Int.ofNat 8734,
    Int.negSucc 7290, Int.ofNat 2044, Int.negSucc 1721, Int.ofNat 131, Int.negSucc 105, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1190582378214, Int.negSucc 2413309625096, Int.ofNat 1741310864883, Int.negSucc 1042432578963, Int.negSucc 218914499313, Int.ofNat 1752766682697, Int.negSucc 3488199457904, Int.ofNat 5797342057537,
    Int.negSucc 7601446358466, Int.ofNat 10149615788255, Int.negSucc 11082076517806, Int.ofNat 12595372457317, Int.negSucc 11266933569289, Int.ofNat 10057289753236, Int.negSucc 5633156012455, Int.ofNat 1137303025600,
    Int.ofNat 4685919652256, Int.negSucc 9727472355068, Int.ofNat 11895133968589, Int.negSucc 11989966591890, Int.ofNat 6508833211849, Int.negSucc 115421801018, Int.negSucc 7581532683805, Int.ofNat 11876617604836,
    Int.negSucc 9638238449013, Int.ofNat 3960061437356, Int.ofNat 5463991109045, Int.negSucc 10316055813558, Int.ofNat 7781380619875, Int.negSucc 1381193234939, Int.negSucc 7121104436451, Int.ofNat 8434151026423,
    Int.negSucc 1665307948898, Int.negSucc 3998429709335, Int.ofNat 6055898887135, Int.negSucc 2584735428538, Int.negSucc 4616132028617, Int.ofNat 4978425061739, Int.ofNat 1690926235232, Int.negSucc 3946648115430,
    Int.ofNat 73175134517, Int.ofNat 2126342435084, Int.negSucc 591736794662, Int.negSucc 817661531695, Int.ofNat 509133241054, Int.ofNat 150682012613, Int.negSucc 247973017694, Int.ofNat 53829684272,
    Int.ofNat 45290233993, Int.negSucc 35993440143, Int.ofNat 12666353016, Int.ofNat 2808323352, Int.negSucc 3234491667, Int.ofNat 791208064, Int.negSucc 954148745, Int.negSucc 92838022,
    Int.negSucc 102342575, Int.negSucc 17532145, Int.negSucc 4588851, Int.negSucc 628304, Int.negSucc 47024, Int.ofNat 1968, Int.ofNat 10410, Int.negSucc 8545,
    Int.ofNat 3145, Int.negSucc 2696, Int.ofNat 245, Int.negSucc 198, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4373157157120, Int.negSucc 8022909879339, Int.ofNat 8812353975045, Int.negSucc 8101664751275, Int.ofNat 8843100611888, Int.negSucc 7945532374732, Int.ofNat 8330655623716, Int.negSucc 6935690437855,
    Int.ofNat 6486974321481, Int.negSucc 4310309820389, Int.ofNat 2591934869017, Int.ofNat 276846236107, Int.negSucc 3140864962636, Int.ofNat 5733585091170, Int.negSucc 8426626194160, Int.ofNat 8794457760423,
    Int.negSucc 8963555577679, Int.ofNat 5563439065074, Int.negSucc 1967993900927, Int.negSucc 3362240070739, Int.ofNat 7695632326594, Int.negSucc 8953542620358, Int.ofNat 8094160779580, Int.negSucc 2202674705289,
    Int.negSucc 3504376104380, Int.ofNat 7993109017502, Int.negSucc 8645383637185, Int.ofNat 2794520183555, Int.ofNat 3165644381649, Int.negSucc 7420031191913, Int.ofNat 6543834806008, Int.ofNat 780031177036,
    Int.negSucc 5529411485713, Int.ofNat 4979295922507, Int.negSucc 1205812771197, Int.negSucc 4576403515225, Int.ofNat 4978425061739, Int.ofNat 1560193714466, Int.negSucc 4502445060211, Int.ofNat 481353947172,
    Int.ofNat 2499292522761, Int.negSucc 994813463936, Int.negSucc 900194053596, Int.ofNat 734616349914, Int.ofNat 104966378808, Int.negSucc 314404992811, Int.ofNat 97002740604, Int.ofNat 44561203647,
    Int.negSucc 48001766336, Int.ofNat 18694190192, Int.ofNat 2730067616, Int.negSucc 3586628804, Int.ofNat 1200375609, Int.negSucc 1245892879, Int.negSucc 110207611, Int.negSucc 146178926,
    Int.negSucc 25616497, Int.negSucc 7065688, Int.negSucc 1015353, Int.negSucc 83554, Int.ofNat 7761, Int.ofNat 11455, Int.negSucc 8999, Int.ofNat 4583,
    Int.negSucc 3999, Int.ofNat 437, Int.negSucc 359, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14402908443, Int.ofNat 30157824653, Int.ofNat 284345734078, Int.negSucc 663224057893, Int.ofNat 1225309983704, Int.negSucc 2039326229773, Int.ofNat 2739159152840, Int.negSucc 3947830539994,
    Int.ofNat 4540938997310, Int.negSucc 5863324182983, Int.ofNat 5890400891232, Int.negSucc 6687681521881, Int.ofNat 5558011233823, Int.negSucc 4986799905716, Int.ofNat 2456293184854, Int.negSucc 187122787081,
    Int.negSucc 2785811080736, Int.ofNat 5498161882567, Int.negSucc 6452095366139, Int.ofNat 6828673956442, Int.negSucc 3835076504944, Int.ofNat 586747378051, Int.ofNat 3772199718809, Int.negSucc 6781898251970,
    Int.ofNat 6080261456957, Int.negSucc 3648629711194, Int.negSucc 1934000693110, Int.ofNat 5869427027066, Int.negSucc 5716419411993, Int.ofNat 2928911789242, Int.ofNat 2992305818586, Int.negSucc 5975852612083,
    Int.ofNat 3190091913052, Int.ofNat 849241576638, Int.negSucc 4342950500985, Int.ofNat 3952887423422, Int.ofNat 1690926235232, Int.negSucc 4502445060211, Int.ofNat 640476988130, Int.ofNat 2696026001749,
    Int.negSucc 1292279720759, Int.negSucc 941486914311, Int.ofNat 931808517538, Int.ofNat 47243956652, Int.negSucc 372998342601, Int.ofNat 144134132313, Int.ofNat 40760662066, Int.negSucc 60322799915,
    Int.ofNat 25351077788, Int.ofNat 2314271208, Int.negSucc 3821453041, Int.ofNat 1698546797, Int.negSucc 1568968028, Int.negSucc 123727391, Int.negSucc 200641036, Int.negSucc 35931272,
    Int.negSucc 10428471, Int.negSucc 1562982, Int.negSucc 134731, Int.ofNat 13310, Int.ofNat 11565, Int.negSucc 8198, Int.ofNat 6309, Int.negSucc 5609,
    Int.ofNat 749, Int.negSucc 623, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2190050234144, Int.ofNat 3876849057344, Int.negSucc 4361901793332, Int.ofNat 3817215743995, Int.negSucc 4229870020976, Int.ofNat 3559721310699, Int.negSucc 3756538341017, Int.ofNat 2845400146409,
    Int.negSucc 2611620482715, Int.ofNat 1387418176171, Int.negSucc 540623018795, Int.negSucc 871408944033, Int.ofNat 2245260155221, Int.negSucc 3332975359663, Int.ofNat 4601068842134, Int.negSucc 4485539712406,
    Int.ofNat 4538995512735, Int.negSucc 2631784631709, Int.ofNat 840864921698, Int.ofNat 1871797651650, Int.negSucc 4164028172348, Int.ofNat 4812004832149, Int.negSucc 4633499854095, Int.ofNat 1610644688171,
    Int.ofNat 1456632418514, Int.negSucc 4188569450600, Int.ofNat 5265622364889, Int.negSucc 2528883939317, Int.negSucc 825054869683, Int.ofNat 3991401868846, Int.negSucc 4735533435670, Int.ofNat 1022478647672,
    Int.ofNat 2575387863392, Int.negSucc 3695116554263, Int.ofNat 2262967881091, Int.ofNat 1974662655525, Int.negSucc 3946648115430, Int.ofNat 481353947172, Int.ofNat 2696026001749, Int.negSucc 1401844897385,
    Int.negSucc 956344747496, Int.ofNat 1066536610583, Int.negSucc 5628027485, Int.negSucc 418468782302, Int.ofNat 188644257787, Int.ofNat 34991500018, Int.negSucc 71896464279, Int.ofNat 32102390826,
    Int.ofNat 1585914970, Int.negSucc 3929405145, Int.ofNat 2262117064, Int.negSucc 1908306638, Int.negSucc 131286297, Int.negSucc 264828244, Int.negSucc 48425157, Int.negSucc 14759335,
    Int.negSucc 2295157, Int.negSucc 203194, Int.ofNat 17389, Int.ofNat 10670, Int.negSucc 5860, Int.ofNat 8181, Int.negSucc 7412, Int.ofNat 1229,
    Int.negSucc 1039, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 369704048145, Int.ofNat 739906147945, Int.negSucc 878503876224, Int.ofNat 1053188982740, Int.negSucc 1285260740937, Int.ofNat 1652660873901, Int.negSucc 1903928415045, Int.ofNat 2430997527690,
    Int.negSucc 2566723107597, Int.ofNat 3110998160671, Int.negSucc 2919024877566, Int.ofNat 3189540640541, Int.negSucc 2442079616973, Int.ofNat 2080626155022, Int.negSucc 754421797787, Int.negSucc 348513443517,
    Int.ofNat 1732716928462, Int.negSucc 2985784767460, Int.ofNat 3305666247806, Int.negSucc 3444527657651, Int.ofNat 1898327497028, Int.negSucc 285128602335, Int.negSucc 1902938718242, Int.ofNat 3544847775498,
    Int.negSucc 3343461518547, Int.ofNat 2293394605149, Int.ofNat 555527573814, Int.negSucc 2928217867316, Int.ofNat 3365407249377, Int.negSucc 2330007661567, Int.negSucc 867294368939, Int.ofNat 3221758054480,
    Int.negSucc 2559477239306, Int.ofNat 480017961191, Int.ofNat 2160619769066, Int.negSucc 2966398972701, Int.ofNat 73175134517, Int.ofNat 2499292522761, Int.negSucc 1292279720759, Int.negSucc 956344747496,
    Int.ofNat 1114392249510, Int.negSucc 37146619667, Int.negSucc 447125061569, Int.ofNat 223444401435, Int.ofNat 28932362183, Int.negSucc 81667826811, Int.ofNat 38311199925, Int.ofNat 651940313,
    Int.negSucc 3924756438, Int.ofNat 2852472875, Int.negSucc 2244996205, Int.negSucc 131702832, Int.negSucc 336359232, Int.negSucc 62754099, Int.negSucc 20035714, Int.negSucc 3220909,
    Int.negSucc 291159, Int.ofNat 19286, Int.ofNat 9074, Int.negSucc 2058, Int.ofNat 9947, Int.negSucc 9190, Int.ofNat 1936, Int.negSucc 1663,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 969678545282, Int.negSucc 1686982140015, Int.ofNat 1903754902578, Int.negSucc 1606209118845, Int.ofNat 1764848890628, Int.negSucc 1389620082161, Int.ofNat 1432372684245, Int.negSucc 941998096744,
    Int.ofNat 788382682186, Int.negSucc 178367468138, Int.negSucc 226453099314, Int.ofNat 862937458124, Int.negSucc 1451121463173, Int.ofNat 1859817930139, Int.negSucc 2339330010837, Int.ofNat 2146830224260,
    Int.negSucc 2054182797121, Int.ofNat 1069272590276, Int.negSucc 178563723171, Int.negSucc 1091020771039, Int.ofNat 2154769938284, Int.negSucc 2428502244557, Int.ofNat 2330093560148, Int.negSucc 894612355837,
    Int.negSucc 629122865400, Int.ofNat 2049813097179, Int.negSucc 2767627592749, Int.ofNat 1633900765219, Int.ofNat 29531138528, Int.negSucc 1846807259866, Int.ofNat 2666820852393, Int.negSucc 1160983120543,
    Int.negSucc 851787253218, Int.ofNat 2026213152855, Int.negSucc 1791640276429, Int.negSucc 410988355388, Int.ofNat 2126342435084, Int.negSucc 994813463936, Int.negSucc 941486914311, Int.ofNat 1066536610583,
    Int.negSucc 37146619667, Int.negSucc 456894912422, Int.ofNat 242553897374, Int.ofNat 24375332816, Int.negSucc 88730495164, Int.ofNat 43328244678, Int.negSucc 314058083, Int.negSucc 3843103951,
    Int.ofNat 3419692105, Int.negSucc 2558172301, Int.negSucc 125223502, Int.negSucc 411336463, Int.negSucc 78248811, Int.negSucc 26093513, Int.negSucc 4326497, Int.negSucc 399659,
    Int.ofNat 19267, Int.ofNat 7495, Int.ofNat 2668, Int.ofNat 11262, Int.negSucc 10615, Int.ofNat 2928, Int.negSucc 2556, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 360759753319, Int.negSucc 719783559547, Int.ofNat 777343057768, Int.negSucc 845193180574, Int.ofNat 934776885067, Int.negSucc 1073644018440, Int.ofNat 1154821818637, Int.negSucc 1340943912940,
    Int.ofNat 1346883864009, Int.negSucc 1512142621721, Int.ofNat 1350325320113, Int.negSucc 1375132352023, Int.ofNat 963928662410, Int.negSucc 720646956840, Int.ofNat 86114206423, Int.ofNat 430888940639,
    Int.negSucc 1028524508621, Int.ofNat 1537767116771, Int.negSucc 1615001964078, Int.ofNat 1590560769700, Int.negSucc 843509523683, Int.ofNat 57169897494, Int.ofNat 955674256189, Int.negSucc 1730277157001,
    Int.ofNat 1686598630356, Int.negSucc 1213753147703, Int.negSucc 100334180429, Int.ofNat 1319319465365, Int.negSucc 1731343787355, Int.ofNat 1398574347689, Int.ofNat 69998621468, Int.negSucc 1431884923909,
    Int.ofNat 1524117985985, Int.negSucc 687678219162, Int.negSucc 778358520286, Int.ofNat 1623237917929, Int.negSucc 591736794662, Int.negSucc 900194053596, Int.ofNat 931808517538, Int.negSucc 5628027485,
    Int.negSucc 447125061569, Int.ofNat 242553897374, Int.ofNat 22686368306, Int.negSucc 92431414706, Int.ofNat 46593030054, Int.negSucc 1110628582, Int.negSucc 3732828200, Int.ofNat 3909041542,
    Int.negSucc 2827210654, Int.negSucc 113681000, Int.negSucc 484590818, Int.negSucc 93938865, Int.negSucc 32609983, Int.negSucc 5568913, Int.negSucc 527417, Int.ofNat 18661,
    Int.ofNat 6936, Int.ofNat 7346, Int.ofNat 11737, Int.negSucc 11289, Int.ofNat 4252, Int.negSucc 3774, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 378946331270, Int.ofNat 657607007459, Int.negSucc 729847139001, Int.ofNat 597864463336, Int.negSucc 633884906958, Int.ofNat 458757359827, Int.negSucc 438726577259, Int.ofNat 210374175483,
    Int.negSucc 110410538910, Int.negSucc 162307339651, Int.ofNat 348990033414, Int.negSucc 612395234924, Int.ofNat 839577419967, Int.negSucc 976198004586, Int.ofNat 1115277681602, Int.negSucc 974158177866,
    Int.ofNat 851372415226, Int.negSucc 379671711440, Int.negSucc 55378533005, Int.ofNat 614383570887, Int.negSucc 1065350893348, Int.ofNat 1169865315188, Int.negSucc 1082305362071, Int.ofNat 440119110032,
    Int.ofNat 274794150870, Int.negSucc 952234024940, Int.ofNat 1324258936054, Int.negSucc 903225289998, Int.ofNat 148413462014, Int.ofNat 762033470154, Int.negSucc 1295822127845, Int.ofNat 809114082996,
    Int.ofNat 124984046762, Int.negSucc 904211491490, Int.ofNat 1063020834095, Int.negSucc 187042284640, Int.negSucc 817661531695, Int.ofNat 734616349914, Int.ofNat 47243956652, Int.negSucc 418468782302,
    Int.ofNat 223444401435, Int.ofNat 24375332816, Int.negSucc 92431414706, Int.ofNat 47726025687, Int.negSucc 1560653864, Int.negSucc 3642556360, Int.ofNat 4269118986, Int.negSucc 3033828697,
    Int.negSucc 100190119, Int.negSucc 550212441, Int.negSucc 108640108, Int.negSucc 39116952, Int.negSucc 6873081, Int.negSucc 669593, Int.ofNat 19394, Int.ofNat 8392,
    Int.ofNat 10781, Int.ofNat 11032, Int.negSucc 10826, Int.ofNat 5934, Int.negSucc 5354, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 243562617596, Int.ofNat 486173952623, Int.negSucc 507121640876, Int.ofNat 530265478709, Int.negSucc 560624477654, Int.ofNat 604717616963, Int.negSucc 625257669158, Int.ofNat 675854608351,
    Int.negSucc 656279279842, Int.ofNat 682771223829, Int.negSucc 585052629561, Int.ofNat 542618340863, Int.negSucc 339697928876, Int.ofNat 191284677797, Int.ofNat 92379388491, Int.negSucc 325639489637,
    Int.ofNat 569157869896, Int.negSucc 755779399343, Int.ofNat 759685654815, Int.negSucc 695166151075, Int.ofNat 350776226564, Int.ofNat 22453604393, Int.negSucc 470647872071, Int.ofNat 806908888933,
    Int.negSucc 808034069803, Int.ofNat 591326282812, Int.negSucc 19281272640, Int.negSucc 553323326624, Int.ofNat 826017880022, Int.negSucc 742878423481, Int.ofNat 137480833207, Int.ofNat 538910737643,
    Int.negSucc 778163254731, Int.ofNat 534612140089, Int.ofNat 128649594260, Int.negSucc 687314702899, Int.ofNat 509133241054, Int.ofNat 104966378808, Int.negSucc 372998342601, Int.ofNat 188644257787,
    Int.ofNat 28932362183, Int.negSucc 88730495164, Int.ofNat 46593030054, Int.negSucc 1560653864, Int.negSucc 3608084218, Int.ofNat 4460043253, Int.negSucc 3163800168, Int.negSucc 88411469,
    Int.negSucc 602304425, Int.negSucc 121096297, Int.negSucc 45048697, Int.negSucc 8135292, Int.negSucc 816975, Int.ofNat 23094, Int.ofNat 12459, Int.ofNat 11928,
    Int.ofNat 8963, Int.negSucc 8954, Int.ofNat 7957, Int.negSucc 7301, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 128628368111, Int.negSucc 222234842638, Int.ofNat 240166434902, Int.negSucc 186843809408, Int.ofNat 185088613833, Int.negSucc 110014725408, Int.ofNat 82944692917, Int.ofNat 15381194038,
    Int.negSucc 72369153778, Int.ofNat 185911839499, Int.negSucc 267682651637, Int.ofNat 369023567816, Int.negSucc 448646011273, Int.ofNat 486217531122, Int.negSucc 509341130339, Int.ofNat 424392034255,
    Int.negSucc 331512336465, Int.ofNat 113459025996, Int.ofNat 92787184984, Int.negSucc 332564578746, Int.ofNat 513412568684, Int.negSucc 551213748620, Int.ofNat 486605207008, Int.negSucc 205315355194,
    Int.negSucc 120440627018, Int.ofNat 435970898065, Int.negSucc 612840402991, Int.ofNat 474299255082, Int.negSucc 149458833047, Int.negSucc 282643428460, Int.ofNat 584135308471, Int.negSucc 490509783755,
    Int.ofNat 119073475125, Int.ofNat 304872307164, Int.negSucc 518296256831, Int.ofNat 291280014187, Int.ofNat 150682012613, Int.negSucc 314404992811, Int.ofNat 144134132313, Int.ofNat 34991500018,
    Int.negSucc 81667826811, Int.ofNat 43328244678, Int.negSucc 1110628582, Int.negSucc 3642556360, Int.ofNat 4460043253, Int.negSucc 3208145288, Int.negSucc 81576835, Int.negSucc 635832683,
    Int.negSucc 130151211, Int.negSucc 49819542, Int.negSucc 9234424, Int.negSucc 956250, Int.ofNat 30169, Int.ofNat 18994, Int.ofNat 10295, Int.ofNat 5595,
    Int.negSucc 5626, Int.ofNat 10255, Int.negSucc 9573, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 141572587082, Int.negSucc 282889606806, Int.ofNat 289176606805, Int.negSucc 295901837333, Int.ofNat 303702717349, Int.negSucc 314577671278, Int.ofNat 315211726687, Int.negSucc 322591548976,
    Int.ofNat 302955600879, Int.negSucc 293796265466, Int.ofNat 238950147861, Int.negSucc 197686312191, Int.ofNat 99779433523, Int.negSucc 18813811276, Int.negSucc 106345422868, Int.ofNat 207846891984,
    Int.negSucc 305341215829, Int.ofNat 367366392728, Int.negSucc 355373357041, Int.ofNat 301051862951, Int.negSucc 141184405651, Int.negSucc 34990742055, Int.ofNat 236871569026, Int.negSucc 380789481988,
    Int.ofNat 394377655059, Int.negSucc 294993313938, Int.ofNat 47056268350, Int.ofNat 218979289948, Int.negSucc 390497147100, Int.ofNat 395457313358, Int.negSucc 174318699734, Int.negSucc 136179020439,
    Int.ofNat 340342810625, Int.negSucc 334528403488, Int.ofNat 110659794731, Int.ofNat 172800214959, Int.negSucc 247973017694, Int.ofNat 97002740604, Int.ofNat 40760662066, Int.negSucc 71896464279,
    Int.ofNat 38311199925, Int.negSucc 314058083, Int.negSucc 3732828200, Int.ofNat 4269118986, Int.negSucc 3163800168, Int.negSucc 81576835, Int.negSucc 647407402, Int.negSucc 134918850,
    Int.negSucc 52917106, Int.negSucc 10050269, Int.negSucc 1071734, Int.ofNat 39349, Int.ofNat 26987, Int.ofNat 6220, Int.ofNat 1294, Int.negSucc 1098,
    Int.ofNat 12708, Int.negSucc 12070, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 34296308931, Int.ofNat 55211058836, Int.negSucc 59114867207, Int.ofNat 35889885598, Int.negSucc 29683476544, Int.negSucc 4131839494, Int.ofNat 21504963903, Int.negSucc 65159061277,
    Int.ofNat 93203726401, Int.negSucc 141227142592, Int.ofNat 174423133427, Int.negSucc 212963055775, Int.ofNat 237031908901, Int.negSucc 243147345343, Int.ofNat 235401180376, Int.negSucc 185861730825,
    Int.ofNat 127106228172, Int.negSucc 21922061988, Int.negSucc 76683280000, Int.ofNat 185998145672, Int.negSucc 259485422830, Int.ofNat 276908862578, Int.negSucc 236428521942, Int.ofNat 109696816870,
    Int.ofNat 44002028408, Int.negSucc 203100453479, Int.ofNat 296495742348, Int.negSucc 271162119389, Int.ofNat 140469348267, Int.ofNat 60260315636, Int.negSucc 231040403350, Int.ofNat 273181489681,
    Int.negSucc 166053763007, Int.negSucc 15291896808, Int.ofNat 168089521068, Int.negSucc 180065967858, Int.ofNat 53829684272, Int.ofNat 44561203647, Int.negSucc 60322799915, Int.ofNat 32102390826,
    Int.ofNat 651940313, Int.negSucc 3843103951, Int.ofNat 3909041542, Int.negSucc 3033828697, Int.negSucc 88411469, Int.negSucc 635832683, Int.negSucc 134918850, Int.negSucc 53991117,
    Int.negSucc 10485486, Int.negSucc 1148377, Int.ofNat 48024, Int.ofNat 34753, Int.ofNat 863, Int.negSucc 3305, Int.ofNat 4060, Int.ofNat 15141,
    Int.negSucc 14638, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 81836833788, Int.ofNat 162564674039, Int.negSucc 164870964286, Int.ofNat 165189949721, Int.negSucc 166552552491, Int.ofNat 166593668925, Int.negSucc 162834843944, Int.ofNat 158814427797,
    Int.negSucc 143944376845, Int.ofNat 130349526782, Int.negSucc 98208644102, Int.ofNat 69823910285, Int.negSucc 18442367284, Int.negSucc 24709522095, Int.ofNat 85970568729, Int.negSucc 131477291588,
    Int.ofNat 176231561377, Int.negSucc 196051659279, Int.ofNat 187529407408, Int.negSucc 151142911418, Int.ofNat 72455779077, Int.ofNat 16612798027, Int.negSucc 120354164985, Int.ofNat 192264251338,
    Int.negSucc 218183666042, Int.ofNat 179694868267, Int.negSucc 75978281564, Int.negSucc 52622210859, Int.ofNat 165819083122, Int.negSucc 206644697885, Int.ofNat 159257806268, Int.negSucc 37650888306,
    Int.negSucc 83352475782, Int.ofNat 141372637468, Int.negSucc 117116127012, Int.ofNat 19365576975, Int.ofNat 45290233993, Int.negSucc 48001766336, Int.ofNat 25351077788, Int.ofNat 1585914970,
    Int.negSucc 3924756438, Int.ofNat 3419692105, Int.negSucc 2827210654, Int.negSucc 100190119, Int.negSucc 602304425, Int.negSucc 130151211, Int.negSucc 52917106, Int.negSucc 10485486,
    Int.negSucc 1175257, Int.ofNat 53302, Int.ofNat 40407, Int.negSucc 4112, Int.negSucc 7411, Int.ofNat 9056, Int.ofNat 17350, Int.negSucc 17078,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4703121789, Int.negSucc 2259183259, Int.ofNat 3891749154, Int.ofNat 8984474313, Int.negSucc 12838846088, Int.ofNat 31558162554, Int.negSucc 40728965119, Int.ofNat 64375570261,
    Int.negSucc 77585679693, Int.ofNat 102696765371, Int.negSucc 116099825757, Int.ofNat 135107970341, Int.negSucc 141101820621, Int.ofNat 142377341474, Int.negSucc 130659743600, Int.ofNat 102973445648,
    Int.negSucc 66616874898, Int.ofNat 9977738569, Int.ofNat 43073380962, Int.negSucc 104714178530, Int.ofNat 143128279839, Int.negSucc 163799580995, Int.ofNat 146811012554, Int.negSucc 94469098378,
    Int.ofNat 18863262267, Int.ofNat 69933884718, Int.negSucc 132397326809, Int.ofNat 158699862276, Int.negSucc 123569200919, Int.ofNat 49400271189, Int.ofNat 39349691975, Int.negSucc 102473140591,
    Int.ofNat 102481525654, Int.negSucc 64402662234, Int.negSucc 4155740803, Int.ofNat 42662755807, Int.negSucc 35993440143, Int.ofNat 18694190192, Int.ofNat 2314271208, Int.negSucc 3929405145,
    Int.ofNat 2852472875, Int.negSucc 2558172301, Int.negSucc 113681000, Int.negSucc 550212441, Int.negSucc 121096297, Int.negSucc 49819542, Int.negSucc 10050269, Int.negSucc 1148377,
    Int.ofNat 53302, Int.ofNat 42478, Int.negSucc 7094, Int.negSucc 10253, Int.ofNat 13018, Int.ofNat 19120, Int.negSucc 19169, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 55215948605, Int.negSucc 107645552753, Int.ofNat 110598646263, Int.negSucc 108076439249, Int.ofNat 109975128457, Int.negSucc 106729497579, Int.ofNat 105173985663, Int.negSucc 99182574220,
    Int.ofNat 90772943201, Int.negSucc 79338601785, Int.ofNat 60606260249, Int.negSucc 41548612292, Int.ofNat 11240898178, Int.ofNat 14649075906, Int.negSucc 51943066663, Int.ofNat 77729412838,
    Int.negSucc 108567791551, Int.ofNat 120114372320, Int.negSucc 124687478030, Int.ofNat 106893406739, Int.negSucc 72303456960, Int.ofNat 25205841027, Int.ofNat 34063728114, Int.negSucc 80320086229,
    Int.ofNat 117472424447, Int.negSucc 116775886321, Int.ofNat 91311445370, Int.negSucc 36600797208, Int.negSucc 25455201280, Int.ofNat 68632052178, Int.negSucc 88802099639, Int.ofNat 62138139122,
    Int.negSucc 25057055799, Int.negSucc 16967546061, Int.ofNat 37184034284, Int.negSucc 25207202099, Int.ofNat 12666353016, Int.ofNat 2730067616, Int.negSucc 3821453041, Int.ofNat 2262117064,
    Int.negSucc 2244996205, Int.negSucc 125223502, Int.negSucc 484590818, Int.negSucc 108640108, Int.negSucc 45048697, Int.negSucc 9234424, Int.negSucc 1071734, Int.ofNat 48024,
    Int.ofNat 40407, Int.negSucc 7094, Int.negSucc 11269, Int.ofNat 15212, Int.ofNat 20267, Int.negSucc 20703, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5234262579, Int.ofNat 6078269315, Int.negSucc 6880413245, Int.negSucc 1407489107, Int.ofNat 3997924793, Int.negSucc 16453265391, Int.ofNat 22162062866, Int.negSucc 38489018752,
    Int.ofNat 46439148027, Int.negSucc 64895917693, Int.ofNat 72850121705, Int.negSucc 89280039073, Int.ofNat 93055213542, Int.negSucc 100637907914, Int.ofNat 94627174012, Int.negSucc 85775637312,
    Int.ofNat 65836123482, Int.negSucc 37433104017, Int.ofNat 6348476571, Int.ofNat 33138508496, Int.negSucc 61090634439, Int.ofNat 89455621564, Int.negSucc 93020640302, Int.ofNat 86854154519,
    Int.negSucc 57086321259, Int.ofNat 17611926565, Int.ofNat 21785536870, Int.negSucc 57534668559, Int.ofNat 64346601556, Int.negSucc 59818519084, Int.ofNat 28526503548, Int.ofNat 341446247,
    Int.negSucc 21121107444, Int.ofNat 29902019709, Int.negSucc 16272882037, Int.ofNat 7637496854, Int.ofNat 2808323352, Int.negSucc 3586628804, Int.ofNat 1698546797, Int.negSucc 1908306638,
    Int.negSucc 131702832, Int.negSucc 411336463, Int.negSucc 93938865, Int.negSucc 39116952, Int.negSucc 8135292, Int.negSucc 956250, Int.ofNat 39349, Int.ofNat 34753,
    Int.negSucc 4112, Int.negSucc 10253, Int.ofNat 15212, Int.ofNat 20665, Int.negSucc 21514, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 39767406233, Int.ofNat 75348154818, Int.negSucc 80288193520, Int.ofNat 76855307403, Int.negSucc 81858519168, Int.ofNat 78544710771, Int.negSucc 82129917905, Int.ofNat 77693331952,
    Int.negSucc 77571037544, Int.ofNat 70323582388, Int.negSucc 63752758790, Int.ofNat 52129540769, Int.negSucc 37030044395, Int.ofNat 20815997748, Int.ofNat 2198061959, Int.negSucc 20160158963,
    Int.ofNat 45524033328, Int.negSucc 58348568412, Int.ofNat 75265424092, Int.negSucc 74127364920, Int.ofNat 71305181361, Int.negSucc 52338458925, Int.ofNat 28033054511, Int.negSucc 639639655,
    Int.negSucc 29667309955, Int.ofNat 44122704263, Int.negSucc 56091491219, Int.ofNat 43792324976, Int.negSucc 29615071880, Int.ofNat 5638086716, Int.ofNat 13469841425, Int.negSucc 19540188640,
    Int.ofNat 22055108156, Int.negSucc 9474834068, Int.ofNat 3787250001, Int.ofNat 2596840039, Int.negSucc 3234491667, Int.ofNat 1200375609, Int.negSucc 1568968028, Int.negSucc 131286297,
    Int.negSucc 336359232, Int.negSucc 78248811, Int.negSucc 32609983, Int.negSucc 6873081, Int.negSucc 816975, Int.ofNat 30169, Int.ofNat 26987, Int.ofNat 863,
    Int.negSucc 7411, Int.ofNat 13018, Int.ofNat 20267, Int.negSucc 21514, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17171255540, Int.negSucc 33097545525, Int.ofNat 32305553967, Int.negSucc 28626466990, Int.ofNat 25960168574, Int.negSucc 19275812258, Int.ofNat 14783446437, Int.negSucc 4623050358,
    Int.negSucc 1464224141, Int.ofNat 14943026215, Int.negSucc 21758894711, Int.ofNat 37045519887, Int.negSucc 42636806212, Int.ofNat 56274517502, Int.negSucc 57569979491, Int.ofNat 64421063433,
    Int.negSucc 58276207227, Int.ofNat 53540561849, Int.negSucc 39234713341, Int.ofNat 22299949443, Int.negSucc 4439478851, Int.negSucc 17694406825, Int.ofNat 29176568882, Int.negSucc 43598843406,
    Int.ofNat 39898757231, Int.negSucc 37350370462, Int.ofNat 21124778296, Int.negSucc 6543046128, Int.negSucc 6511269497, Int.ofNat 17437187532, Int.negSucc 15115840403, Int.ofNat 14742538828,
    Int.negSucc 4764906264, Int.ofNat 1116303828, Int.ofNat 2189678361, Int.negSucc 2794805052, Int.ofNat 791208064, Int.negSucc 1245892879, Int.negSucc 123727391, Int.negSucc 264828244,
    Int.negSucc 62754099, Int.negSucc 26093513, Int.negSucc 5568913, Int.negSucc 669593, Int.ofNat 23094, Int.ofNat 18994, Int.ofNat 6220, Int.negSucc 3305,
    Int.ofNat 9056, Int.ofNat 19120, Int.negSucc 20703, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18404644026, Int.negSucc 32610572227, Int.ofNat 38195387663, Int.negSucc 35246501205, Int.ofNat 42037656035, Int.negSucc 39928543887, Int.ofNat 47302812205, Int.negSucc 45324745288,
    Int.ofNat 52054219763, Int.negSucc 49189477630, Int.ofNat 53390457666, Int.negSucc 48464032830, Int.ofNat 47898028407, Int.negSucc 40065401000, Int.ofNat 33038557268, Int.negSucc 22655496964,
    Int.ofNat 9482371829, Int.ofNat 1016088995, Int.negSucc 16720823546, Int.ofNat 22933026024, Int.negSucc 34679862753, Int.ofNat 32502042499, Int.negSucc 34373088159, Int.ofNat 24068011756,
    Int.negSucc 15868598871, Int.ofNat 4321868920, Int.ofNat 6708054537, Int.negSucc 10456213284, Int.ofNat 15776084692, Int.negSucc 10087508388, Int.ofNat 8709295381, Int.negSucc 1843430274,
    Int.negSucc 513343561, Int.ofNat 1694650331, Int.negSucc 2309478549, Int.ofNat 479156446, Int.negSucc 954148745, Int.negSucc 110207611, Int.negSucc 200641036, Int.negSucc 48425157,
    Int.negSucc 20035714, Int.negSucc 4326497, Int.negSucc 527417, Int.ofNat 19394, Int.ofNat 12459, Int.ofNat 10295, Int.ofNat 1294, Int.ofNat 4060,
    Int.ofNat 17350, Int.negSucc 19169, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19660418901, Int.ofNat 41751833449, Int.negSucc 38864528439, Int.ofNat 40534363698, Int.negSucc 37247407623, Int.ofNat 37587874385, Int.negSucc 33782366175, Int.ofNat 32030665087,
    Int.negSucc 27551167449, Int.ofNat 22960453634, Int.negSucc 17841492789, Int.ofNat 10082685340, Int.negSucc 4842962979, Int.negSucc 5449439533, Int.ofNat 9582507505, Int.negSucc 20381204148,
    Int.ofNat 21615395386, Int.negSucc 29693117578, Int.ofNat 26516097746, Int.negSucc 28741530407, Int.ofNat 21396865629, Int.negSucc 16905557870, Int.ofNat 8474857060, Int.negSucc 153520730,
    Int.negSucc 4530064149, Int.ofNat 11415200902, Int.negSucc 9568161669, Int.ofNat 11593014180, Int.negSucc 5800195768, Int.ofNat 4278338471, Int.negSucc 276499798, Int.negSucc 1322703202,
    Int.ofNat 1205604757, Int.negSucc 1822826151, Int.ofNat 259188073, Int.negSucc 703724783, Int.negSucc 92838022, Int.negSucc 146178926, Int.negSucc 35931272, Int.negSucc 14759335,
    Int.negSucc 3220909, Int.negSucc 399659, Int.ofNat 18661, Int.ofNat 8392, Int.ofNat 11928, Int.ofNat 5595, Int.negSucc 1098, Int.ofNat 15141,
    Int.negSucc 17078, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r2_e0_M : List (List Int) := bx_LL_3_r2_e0_p0 ++ bx_LL_3_r2_e0_p1 ++ bx_LL_3_r2_e0_p2 ++ bx_LL_3_r2_e0_p3 ++ bx_LL_3_r2_e0_p4 ++ bx_LL_3_r2_e0_p5 ++ bx_LL_3_r2_e0_p6
private def bx_LL_3_r2_e0 : List (List Int) × Nat := (bx_LL_3_r2_e0_M, 256998973457244)
private def bx_LL_3_r2 : List (List (List Int) × Nat) := [bx_LL_3_r2_e0]

private def bx_LL_3_r3_e0_p0 : List (List Int) := [
  [
    Int.ofNat 2013314746469883603, Int.negSucc 3828876825513877361, Int.ofNat 3056308182305058331, Int.negSucc 1597187074789479320, Int.negSucc 9150867268957795, Int.ofNat 843172230648743583, Int.negSucc 507473347130051730, Int.negSucc 477909856892420000,
    Int.ofNat 1239941925574204452, Int.negSucc 1340331895593273385, Int.ofNat 957191424030278258, Int.negSucc 493058514173593662, Int.ofNat 186871105358689423, Int.negSucc 51861979719680157, Int.ofNat 10361529947615485, Int.negSucc 1403006781926658,
    Int.ofNat 89469377989276, Int.negSucc 128845923157, Int.negSucc 4064032890437, Int.ofNat 11368964158029, Int.negSucc 6706282268925, Int.ofNat 3871712264935, Int.negSucc 2048771317212, Int.negSucc 1131417507797,
    Int.ofNat 2081761712061, Int.negSucc 6329652753665, Int.ofNat 7249550842163, Int.ofNat 5504831898136, Int.negSucc 12668983376321, Int.negSucc 761060382326, Int.ofNat 12203220200674, Int.negSucc 2339848698048,
    Int.negSucc 9552553819729, Int.ofNat 2751878920734, Int.ofNat 6856992422230, Int.negSucc 1740241425100, Int.negSucc 4558455347939, Int.ofNat 610294740709, Int.ofNat 2752124318253, Int.ofNat 66772307519,
    Int.negSucc 1506378880266, Int.negSucc 298498760141, Int.ofNat 767391988098, Int.ofNat 289772051759, Int.negSucc 386830338261, Int.negSucc 202991001876, Int.ofNat 209626309392, Int.ofNat 113462552300,
    Int.negSucc 124631429534, Int.negSucc 47865666179, Int.ofNat 76494999998, Int.ofNat 9137357042, Int.negSucc 44827396992, Int.ofNat 10296222685, Int.ofNat 20314487812, Int.negSucc 14975995328,
    Int.negSucc 1407097882, Int.ofNat 7372652254, Int.negSucc 5353488968, Int.ofNat 991076551, Int.ofNat 1763699440, Int.negSucc 1407592122, Int.ofNat 719957423, Int.negSucc 230586224,
    Int.negSucc 110219343, Int.ofNat 75194807, Int.negSucc 72135317, Int.ofNat 31842482, Int.negSucc 12624734, Int.ofNat 5462130, Int.negSucc 1160226, Int.ofNat 564894,
    Int.negSucc 61462, Int.ofNat 37604, Int.negSucc 1387, Int.ofNat 1321, Int.ofNat 93, Int.negSucc 38, Int.ofNat 14, Int.negSucc 9
],
  [
    Int.negSucc 3828876825513877361, Int.ofNat 7203859355521302541, Int.negSucc 5567374911958398820, Int.ofNat 2678511998487434505, Int.ofNat 336325688571378581, Int.negSucc 1747143541473481633, Int.ofNat 909406894037227838, Int.ofNat 1081141901504370674,
    Int.negSucc 2535903404349992359, Int.ofNat 2666385957456368399, Int.negSucc 1872345362719802935, Int.ofNat 950860480796674126, Int.negSucc 355062778623379980, Int.ofNat 96766569696302849, Int.negSucc 18857448872316188, Int.ofNat 2446320299346225,
    Int.negSucc 131471309359331, Int.negSucc 3386470925897, Int.ofNat 8591295257526, Int.negSucc 22835882110512, Int.ofNat 12884356706652, Int.negSucc 7174046811423, Int.ofNat 3543926818282, Int.ofNat 2762544239802,
    Int.negSucc 4197447336744, Int.ofNat 12564601820936, Int.negSucc 13760030954781, Int.negSucc 11826199306677, Int.ofNat 25223887481826, Int.ofNat 2106931439862, Int.negSucc 24997421049481, Int.ofNat 4656827383628,
    Int.ofNat 19448352118908, Int.negSucc 5550785919399, Int.negSucc 13379598819403, Int.ofNat 3365899549417, Int.ofNat 8433279506565, Int.negSucc 1060670807219, Int.negSucc 4903342432043, Int.negSucc 231325248445,
    Int.ofNat 2654763601940, Int.ofNat 634212105718, Int.negSucc 1372090329027, Int.negSucc 592252392855, Int.ofNat 713246455729, Int.ofNat 414691242139, Int.negSucc 399019537818, Int.negSucc 235831663758,
    Int.ofNat 241487608341, Int.ofNat 103599297351, Int.negSucc 148199638932, Int.negSucc 23767359230, Int.ofNat 85371506534, Int.negSucc 18132935914, Int.negSucc 36885247830, Int.ofNat 30483322311,
    Int.ofNat 686592740, Int.negSucc 16868138971, Int.ofNat 10508747187, Int.negSucc 838578835, Int.negSucc 2543201911, Int.ofNat 3174635741, Int.negSucc 1536620691, Int.ofNat 213138295,
    Int.ofNat 40852827, Int.negSucc 238160762, Int.ofNat 116358335, Int.negSucc 65967234, Int.ofNat 28214076, Int.negSucc 8125476, Int.ofNat 3678354, Int.negSucc 565676,
    Int.ofNat 305034, Int.negSucc 21559, Int.ofNat 15623, Int.ofNat 43, Int.ofNat 200, Int.ofNat 86, Int.negSucc 51, Int.ofNat 8
],
  [
    Int.ofNat 3056308182305058331, Int.negSucc 5567374911958398820, Int.ofNat 3849942686093182644, Int.negSucc 1226473949402366173, Int.negSucc 1124715619528144626, Int.ofNat 1800960702390657018, Int.negSucc 543565787097128075, Int.negSucc 1448006899268728600,
    Int.ofNat 2678039358142408620, Int.negSucc 2606935119894303501, Int.ofNat 1742830300394587088, Int.negSucc 848182247974785238, Int.ofNat 302567718125681239, Int.negSucc 77862010996970792, Int.ofNat 13985899224019784, Int.negSucc 1557615059656192,
    Int.ofNat 25832082836545, Int.ofNat 7981284895852, Int.negSucc 9208588624465, Int.ofNat 22963878918645, Int.negSucc 12629472772896, Int.ofNat 7298642154234, Int.negSucc 3645879404824, Int.negSucc 2599416500596,
    Int.ofNat 4571942490002, Int.negSucc 13041808852051, Int.ofNat 13560993948650, Int.ofNat 12453512627258, Int.negSucc 24840354940266, Int.negSucc 3253890024353, Int.ofNat 24491436932807, Int.negSucc 3245962777761,
    Int.negSucc 19424095555178, Int.ofNat 4508971449398, Int.ofNat 13976240299425, Int.negSucc 2857257755174, Int.negSucc 9239870983563, Int.ofNat 860140239835, Int.ofNat 5526073519631, Int.ofNat 327342205654,
    Int.negSucc 2991119326678, Int.negSucc 695213469818, Int.ofNat 1505582440516, Int.ofNat 628040307816, Int.negSucc 750775593909, Int.negSucc 430699025831, Int.ofNat 405110816482, Int.ofNat 240552916221,
    Int.negSucc 242191380712, Int.negSucc 103684133324, Int.ofNat 150442666865, Int.ofNat 22854540467, Int.negSucc 89546439690, Int.ofNat 18285714155, Int.ofNat 41529276702, Int.negSucc 29268866282,
    Int.negSucc 3659757573, Int.ofNat 14917623007, Int.negSucc 10430606210, Int.ofNat 1760933627, Int.ofNat 3594285791, Int.negSucc 2798682913, Int.ofNat 1392148758, Int.negSucc 436133187,
    Int.negSucc 227490233, Int.ofNat 151551239, Int.negSucc 141661643, Int.ofNat 62369379, Int.negSucc 24398854, Int.ofNat 10568671, Int.negSucc 2212454, Int.ofNat 1082277,
    Int.negSucc 115367, Int.ofNat 71244, Int.negSucc 2482, Int.ofNat 2436, Int.ofNat 187, Int.negSucc 80, Int.ofNat 28, Int.negSucc 19
],
  [
    Int.negSucc 1597187074789479320, Int.ofNat 2678511998487434505, Int.negSucc 1226473949402366173, Int.negSucc 637926871926783674, Int.ofNat 1850043014467890176, Int.negSucc 1514683608501075013, Int.negSucc 173582306515900701, Int.ofNat 2001600514429952587,
    Int.negSucc 2825635459506386084, Int.ofNat 2458561722401296948, Int.negSucc 1520594788335899282, Int.ofNat 688994556747782154, Int.negSucc 226676072460410906, Int.ofNat 52369366788354933, Int.negSucc 7956820881271245, Int.ofNat 584978013855127,
    Int.ofNat 64228233709673, Int.negSucc 7508902862487, Int.ofNat 10256027926726, Int.negSucc 23195975178768, Int.ofNat 11317833030211, Int.negSucc 6318466490655, Int.ofNat 2644103304206, Int.ofNat 3477137448048,
    Int.negSucc 5067646699366, Int.ofNat 13283725937628, Int.negSucc 11798852379449, Int.negSucc 14670743668819, Int.ofNat 24101930149568, Int.ofNat 5509123982832, Int.negSucc 24996892566375, Int.ofNat 1823567223113,
    Int.ofNat 19933035508106, Int.negSucc 3526523140332, Int.negSucc 13812906419672, Int.ofNat 2039264618961, Int.ofNat 8639801617399, Int.negSucc 262511644884, Int.negSucc 4931384433842, Int.negSucc 668104368769,
    Int.ofNat 2603635818166, Int.ofNat 853563411435, Int.negSucc 1309078244377, Int.negSucc 697199278177, Int.ofNat 665121940564, Int.ofNat 466063971490, Int.negSucc 369834670772, Int.negSucc 263376438107,
    Int.ofNat 227144397943, Int.ofNat 119625176844, Int.negSucc 143138091980, Int.negSucc 33178696742, Int.ofNat 85195782445, Int.negSucc 13186682465, Int.negSucc 38646528587, Int.ofNat 28840084701,
    Int.ofNat 2264681644, Int.negSucc 17105712608, Int.ofNat 10055068243, Int.negSucc 363158767, Int.negSucc 2695189129, Int.ofNat 3102434527, Int.negSucc 1460409409, Int.ofNat 161721184,
    Int.ofNat 59217965, Int.negSucc 235519882, Int.ofNat 113655855, Int.negSucc 62466852, Int.ofNat 26690525, Int.negSucc 7482392, Int.ofNat 3407314, Int.negSucc 506603,
    Int.ofNat 276950, Int.negSucc 18466, Int.ofNat 13764, Int.ofNat 114, Int.ofNat 134, Int.ofNat 82, Int.negSucc 49, Int.ofNat 8
],
  [
    Int.negSucc 9150867268957795, Int.ofNat 336325688571378581, Int.negSucc 1124715619528144626, Int.ofNat 1850043014467890176, Int.negSucc 1782283171958863130, Int.ofNat 586785509800382491, Int.ofNat 1214576274368385724, Int.negSucc 2584601107693222335,
    Int.ofNat 2849399811131662756, Int.negSucc 2171921562837474567, Int.ofNat 1211960150698532650, Int.negSucc 495295325463288408, Int.ofNat 143411420635824434, Int.negSucc 27388337555630870, Int.ofNat 2889244486626968, Int.ofNat 46594763339991,
    Int.negSucc 85259214048007, Int.negSucc 1543222007020, Int.negSucc 11823100677178, Int.ofNat 23131532356037, Int.negSucc 10097846469679, Int.ofNat 6059537907662, Int.negSucc 2310115231365, Int.negSucc 3605296935845,
    Int.ofNat 5797766051200, Int.negSucc 13849553533661, Int.ofNat 10335478224829, Int.ofNat 16442488463816, Int.negSucc 22678226263303, Int.negSucc 8333078581175, Int.ofNat 24122881256835, Int.ofNat 1102094777833,
    Int.negSucc 19925666526751, Int.ofNat 1441158546872, Int.ofNat 14467339219363, Int.negSucc 932739923425, Int.negSucc 9431685672217, Int.negSucc 240226196752, Int.ofNat 5494053041430, Int.ofNat 906959148116,
    Int.negSucc 2876994243163, Int.negSucc 981509620736, Int.ofNat 1394813676973, Int.ofNat 765775204439, Int.negSucc 671462190523, Int.negSucc 499696133254, Int.ofNat 357538615856, Int.ofNat 278657963160,
    Int.negSucc 218253779777, Int.negSucc 126354489850, Int.ofNat 141274434450, Int.ofNat 36285944845, Int.negSucc 88393054251, Int.ofNat 11275772021, Int.ofNat 43864097100, Int.negSucc 27037345724,
    Int.negSucc 6121139572, Int.ofNat 15327643354, Int.negSucc 9564612046, Int.ofNat 1112615455, Int.ofNat 3767565455, Int.negSucc 2737956042, Int.ofNat 1249856177, Int.negSucc 363769979,
    Int.negSucc 246110908, Int.ofNat 154063757, Int.negSucc 133795596, Int.ofNat 58475409, Int.negSucc 21973069, Int.ofNat 9556357, Int.negSucc 1913492, Int.ofNat 950008,
    Int.negSucc 95028, Int.ofNat 60428, Int.negSucc 1729, Int.ofNat 1891, Int.ofNat 185, Int.negSucc 88, Int.ofNat 26, Int.negSucc 17
],
  [
    Int.ofNat 843172230648743583, Int.negSucc 1747143541473481633, Int.ofNat 1800960702390657018, Int.negSucc 1514683608501075013, Int.ofNat 586785509800382491, Int.ofNat 882803948560724070, Int.negSucc 2287840051511637252, Int.ofNat 2935785392580396605,
    Int.negSucc 2619295687078512200, Int.ofNat 1730810762208794679, Int.negSucc 849944293386224818, Int.ofNat 300431382179524620, Int.negSucc 70707076491191727, Int.ofNat 9131774127063405, Int.negSucc 118268790136713, Int.negSucc 208222972991533,
    Int.ofNat 52193737372920, Int.ofNat 9770182636531, Int.ofNat 15739306674072, Int.negSucc 22832763766663, Int.ofNat 7903434140536, Int.negSucc 4835089111928, Int.ofNat 886860605387, Int.ofNat 4887203758059,
    Int.negSucc 6775022799002, Int.ofNat 14009759885408, Int.negSucc 7138538225991, Int.negSucc 19561662852246, Int.ofNat 20562563428855, Int.ofNat 11964449158024, Int.negSucc 23738869451840, Int.negSucc 3860116361865,
    Int.ofNat 19975418479236, Int.ofNat 642326041014, Int.negSucc 14092188592649, Int.negSucc 692052511505, Int.ofNat 8716747587029, Int.ofNat 1351081729563, Int.negSucc 4810628081751, Int.negSucc 1526673321035,
    Int.ofNat 2414788941281, Int.ofNat 1270325159741, Int.negSucc 1142670165789, Int.negSucc 889410986782, Int.ofNat 550079091682, Int.ofNat 557530709835, Int.negSucc 302151705866, Int.negSucc 312380046246,
    Int.ofNat 193393360192, Int.ofNat 148974418822, Int.negSucc 130126857205, Int.negSucc 51191833111, Int.ofNat 83271922997, Int.negSucc 3205010665, Int.negSucc 41484537309, Int.ofNat 25204794761,
    Int.ofNat 5290752292, Int.negSucc 17347359799, Int.ofNat 9074721492, Int.ofNat 540717673, Int.negSucc 2951893895, Int.ofNat 2937338837, Int.negSucc 1307236115, Int.ofNat 66739147,
    Int.ofNat 91582573, Int.negSucc 228608170, Int.ofNat 107862622, Int.negSucc 55790881, Int.ofNat 23812934, Int.negSucc 6319518, Int.ofNat 2915523, Int.negSucc 404154,
    Int.ofNat 227528, Int.negSucc 13354, Int.ofNat 10599, Int.ofNat 216, Int.ofNat 29, Int.ofNat 74, Int.negSucc 46, Int.ofNat 6
],
  [
    Int.negSucc 507473347130051730, Int.ofNat 909406894037227838, Int.negSucc 543565787097128075, Int.negSucc 173582306515900701, Int.ofNat 1214576274368385724, Int.negSucc 2287840051511637252, Int.ofNat 2925394144384779503, Int.negSucc 2821355133098133013,
    Int.ofNat 2096290667149411552, Int.negSucc 1188948566341759355, Int.ofNat 496770460683897621, Int.negSucc 141096590511000639, Int.ofNat 22036583947298928, Int.negSucc 238796132148173, Int.negSucc 446468763392651, Int.ofNat 103415605843202,
    Int.negSucc 17136352914237, Int.negSucc 12265113389034, Int.negSucc 20879474678066, Int.ofNat 21069460636686, Int.negSucc 5598427805995, Int.ofNat 4388925161198, Int.negSucc 100503215458, Int.negSucc 5270923762886,
    Int.ofNat 7698298577731, Int.negSucc 13922256619059, Int.ofNat 3879435390664, Int.ofNat 21572322103602, Int.negSucc 17048563404326, Int.negSucc 15971256664054, Int.ofNat 21485453670186, Int.ofNat 8152786379620,
    Int.negSucc 19222159901301, Int.negSucc 3720600100382, Int.ofNat 14271107079286, Int.ofNat 2325679530814, Int.negSucc 9147917027624, Int.negSucc 2068249935776, Int.ofNat 5115401061088, Int.ofNat 1833294663890,
    Int.negSucc 2527369433066, Int.negSucc 1415346097208, Int.ofNat 1137702230958, Int.ofNat 962606513448, Int.negSucc 507036997725, Int.negSucc 594388444093, Int.ofNat 262983098891, Int.ofNat 331375523379,
    Int.negSucc 170196022999, Int.negSucc 159366756931, Int.ofNat 121257809256, Int.ofNat 57207393884, Int.negSucc 83778936708, Int.negSucc 493705365, Int.ofNat 46494634640, Int.negSucc 22785046669,
    Int.negSucc 9920439086, Int.ofNat 15659570477, Int.negSucc 8022536402, Int.ofNat 93410761, Int.ofNat 3967283886, Int.negSucc 2603148027, Int.ofNat 1018356202, Int.negSucc 252752623,
    Int.negSucc 269184918, Int.ofNat 155316068, Int.negSucc 120703377, Int.ofNat 52203044, Int.negSucc 18335469, Int.ofNat 8042052, Int.negSucc 1490966, Int.ofNat 760713,
    Int.negSucc 67889, Int.ofNat 45570, Int.negSucc 812, Int.ofNat 1186, Int.ofNat 176, Int.negSucc 93, Int.ofNat 21, Int.negSucc 14
],
  [
    Int.negSucc 477909856892420000, Int.ofNat 1081141901504370674, Int.negSucc 1448006899268728600, Int.ofNat 2001600514429952587, Int.negSucc 2584601107693222335, Int.ofNat 2935785392580396605, Int.negSucc 2821355133098133013, Int.ofNat 2225125269235795504,
    Int.negSucc 1394990762011231957, Int.ofNat 664463957898452058, Int.negSucc 221233107887769589, Int.ofNat 41485631232288970, Int.negSucc 278179301765494, Int.negSucc 1245019431717324, Int.ofNat 28393383288161, Int.negSucc 36490008800167,
    Int.ofNat 8813467660831, Int.ofNat 8449080837532, Int.ofNat 26850831349312, Int.negSucc 18007170017588, Int.ofNat 2899273497890, Int.negSucc 3264253514632, Int.negSucc 1747643646635, Int.ofNat 6921673791065,
    Int.negSucc 8937856013045, Int.ofNat 13093232720512, Int.ofNat 1052518402314, Int.negSucc 24212329251133, Int.ofNat 12517510835785, Int.ofNat 19937004414820, Int.negSucc 18914060843106, Int.negSucc 11739009311186,
    Int.ofNat 17749158514235, Int.ofNat 6732010946575, Int.negSucc 13025198069496, Int.negSucc 4706742358404, Int.ofNat 7984426009264, Int.ofNat 3664052230435, Int.negSucc 4194594723908, Int.negSucc 2702484166289,
    Int.ofNat 1927492827116, Int.ofNat 1806677110574, Int.negSucc 802962649981, Int.negSucc 1118909483808, Int.ofNat 337761597472, Int.ofNat 660200056051, Int.negSucc 181399884022, Int.negSucc 367679508615,
    Int.ofNat 132050575153, Int.ofNat 184662643180, Int.negSucc 104137959107, Int.negSucc 75313803225, Int.ofNat 76614103853, Int.ofNat 11542940807, Int.negSucc 43961353009, Int.ofNat 19050423082,
    Int.ofNat 9409818415, Int.negSucc 17147580569, Int.ofNat 7464429107, Int.ofNat 1760021431, Int.negSucc 3221549774, Int.ofNat 2647280376, Int.negSucc 1079778495, Int.negSucc 55883816,
    Int.ofNat 129839013, Int.negSucc 214902182, Int.ofNat 98488710, Int.negSucc 46623605, Int.ofNat 19916376, Int.negSucc 4854779, Int.ofNat 2291408, Int.negSucc 283894,
    Int.ofNat 167933, Int.negSucc 7841, Int.ofNat 7001, Int.ofNat 295, Int.negSucc 71, Int.ofNat 62, Int.negSucc 40, Int.ofNat 5
]
]

private def bx_LL_3_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 1239941925574204452, Int.negSucc 2535903404349992359, Int.ofNat 2678039358142408620, Int.negSucc 2825635459506386084, Int.ofNat 2849399811131662756, Int.negSucc 2619295687078512200, Int.ofNat 2096290667149411552, Int.negSucc 1394990762011231957,
    Int.ofNat 730712019729236037, Int.negSucc 276025946467955291, Int.ofNat 60685632017583459, Int.negSucc 488908683543487, Int.negSucc 2889628940038076, Int.negSucc 73718532503897, Int.ofNat 157795948065926, Int.ofNat 94278311883782,
    Int.ofNat 2524498802256, Int.negSucc 4837963634954, Int.negSucc 31168016677280, Int.ofNat 12245202480898, Int.negSucc 438407029961, Int.ofNat 2839952779689, Int.ofNat 3140473654536, Int.negSucc 7459249265706,
    Int.ofNat 9498336598820, Int.negSucc 11124951782758, Int.negSucc 6164369755547, Int.ofNat 24544727549317, Int.negSucc 6011229987838, Int.negSucc 23558187758958, Int.ofNat 14094383800785, Int.ofNat 16431577847407,
    Int.negSucc 15181624219916, Int.negSucc 10248493921174, Int.ofNat 11916069634143, Int.ofNat 6527604346566, Int.negSucc 7520262524238, Int.negSucc 4372388993403, Int.ofNat 3942618040639, Int.ofNat 2932130890997,
    Int.negSucc 1738266209614, Int.negSucc 1881521422566, Int.ofNat 650104465228, Int.ofNat 1148305809545, Int.negSucc 223996843657, Int.negSucc 675146896770, Int.ofNat 106566643398, Int.ofNat 378059634321,
    Int.negSucc 89646125862, Int.negSucc 193107976112, Int.ofNat 84861106760, Int.ofNat 82016500565, Int.negSucc 72086682703, Int.negSucc 16418765706, Int.ofNat 47467826786, Int.negSucc 15992352124,
    Int.negSucc 14445189542, Int.ofNat 15420663018, Int.negSucc 5740584436, Int.negSucc 1174417241, Int.ofNat 4070797429, Int.negSucc 2357370995, Int.ofNat 713160245, Int.negSucc 118350677,
    Int.negSucc 286577551, Int.ofNat 151939882, Int.negSucc 102855649, Int.ofNat 43993994, Int.negSucc 14035737, Int.ofNat 6254012, Int.negSucc 1033878, Int.ofNat 551356,
    Int.negSucc 41050, Int.ofNat 30138, Int.negSucc 42, Int.ofNat 526, Int.ofNat 154, Int.negSucc 90, Int.ofNat 16, Int.negSucc 11
],
  [
    Int.negSucc 1340331895593273385, Int.ofNat 2666385957456368399, Int.negSucc 2606935119894303501, Int.ofNat 2458561722401296948, Int.negSucc 2171921562837474567, Int.ofNat 1730810762208794679, Int.negSucc 1188948566341759355, Int.ofNat 664463957898452058,
    Int.negSucc 276025946467955291, Int.ofNat 68884946599205322, Int.negSucc 803477660240146, Int.negSucc 4750922191435783, Int.negSucc 1385867739100, Int.ofNat 630318960962062, Int.ofNat 124391580081121, Int.negSucc 119301448407457,
    Int.negSucc 40744670098536, Int.negSucc 7406220564602, Int.ofNat 34443349623025, Int.negSucc 5068387008191, Int.negSucc 862826382593, Int.negSucc 1900870396728, Int.negSucc 5492808026779, Int.ofNat 9133104380381,
    Int.negSucc 10159756852062, Int.ofNat 8081166687115, Int.ofNat 12027804350645, Int.negSucc 24166954505145, Int.negSucc 1226179252293, Int.ofNat 25483380632371, Int.negSucc 8250123348075, Int.negSucc 19294108155238,
    Int.ofNat 11079140572090, Int.ofNat 13301148850590, Int.negSucc 9077880830028, Int.negSucc 9149332566034, Int.ofNat 5562205267048, Int.ofNat 6142512893112, Int.negSucc 2656801064035, Int.negSucc 3867793756085,
    Int.ofNat 964762364404, Int.ofNat 2272700656885, Int.negSucc 225852701007, Int.negSucc 1281532983135, Int.ofNat 6224741778, Int.ofNat 718966898194, Int.ofNat 1766469210, Int.negSucc 401077426787,
    Int.ofNat 36855973414, Int.ofNat 213153619935, Int.negSucc 60118042838, Int.negSucc 99933064317, Int.ofNat 61470216734, Int.ofNat 29588904504, Int.negSucc 43898180627, Int.ofNat 10044893434,
    Int.ofNat 13897392007, Int.negSucc 15925881607, Int.ofNat 5175452520, Int.ofNat 3090378294, Int.negSucc 3379276941, Int.ofNat 2206934516, Int.negSucc 790872647, Int.negSucc 182834647,
    Int.ofNat 163625333, Int.negSucc 192290256, Int.ofNat 85404360, Int.negSucc 36018243, Int.ofNat 15476378, Int.negSucc 3347317, Int.ofNat 1639676, Int.negSucc 172026,
    Int.ofNat 110020, Int.negSucc 3347, Int.ofNat 3800, Int.ofNat 316, Int.negSucc 136, Int.ofNat 47, Int.negSucc 32, Int.ofNat 3
],
  [
    Int.ofNat 957191424030278258, Int.negSucc 1872345362719802935, Int.ofNat 1742830300394587088, Int.negSucc 1520594788335899282, Int.ofNat 1211960150698532650, Int.negSucc 849944293386224818, Int.ofNat 496770460683897621, Int.negSucc 221233107887769589,
    Int.ofNat 60685632017583459, Int.negSucc 803477660240146, Int.negSucc 5586649893993535, Int.ofNat 167348237593731, Int.ofNat 1146301924260307, Int.ofNat 13358162140871, Int.negSucc 324102886528765, Int.negSucc 4803438224012,
    Int.ofNat 65465564463863, Int.ofNat 34967458570578, Int.negSucc 29999099899074, Int.negSucc 4478775627025, Int.ofNat 986975445197, Int.ofNat 855674932180, Int.ofNat 7654372426990, Int.negSucc 9285446632121,
    Int.ofNat 9103859963845, Int.negSucc 3137429749783, Int.negSucc 17327180937484, Int.ofNat 20126733015004, Int.ofNat 9947806306363, Int.negSucc 25738032478339, Int.ofNat 661137164502, Int.ofNat 22043299630681,
    Int.negSucc 6014208187026, Int.negSucc 15745863394479, Int.ofNat 5973295141507, Int.ofNat 10292197914386, Int.negSucc 3697301159452, Int.negSucc 6371606749613, Int.ofNat 1571755939513, Int.ofNat 3767876297560,
    Int.negSucc 356654966696, Int.negSucc 2142875949120, Int.negSucc 111517029062, Int.ofNat 1196880158035, Int.ofNat 185196313887, Int.negSucc 676038551283, Int.negSucc 112572463663, Int.ofNat 384778901083,
    Int.ofNat 25522195398, Int.negSucc 210919530117, Int.ofNat 28505503594, Int.ofNat 103473252254, Int.negSucc 49669418869, Int.negSucc 34311512427, Int.ofNat 44210491608, Int.negSucc 6534894784,
    Int.negSucc 18619064103, Int.ofNat 14043514678, Int.negSucc 2789785486, Int.negSucc 2479375972, Int.ofNat 3938280863, Int.negSucc 1975475279, Int.ofNat 366258270, Int.ofNat 18006176,
    Int.negSucc 287907246, Int.ofNat 141109285, Int.negSucc 81545829, Int.ofNat 34600683, Int.negSucc 9711644, Int.ofNat 4449225, Int.negSucc 625626, Int.ofNat 357456,
    Int.negSucc 19966, Int.ofNat 17042, Int.ofNat 403, Int.ofNat 54, Int.ofNat 123, Int.negSucc 78, Int.ofNat 11, Int.negSucc 8
],
  [
    Int.negSucc 493058514173593662, Int.ofNat 950860480796674126, Int.negSucc 848182247974785238, Int.ofNat 688994556747782154, Int.negSucc 495295325463288408, Int.ofNat 300431382179524620, Int.negSucc 141096590511000639, Int.ofNat 41485631232288970,
    Int.negSucc 488908683543487, Int.negSucc 4750922191435783, Int.ofNat 167348237593731, Int.ofNat 1369943097885892, Int.negSucc 129710930616483, Int.negSucc 500761662721839, Int.ofNat 111419008391918, Int.ofNat 140410852254294,
    Int.negSucc 15887859601917, Int.negSucc 63561905483977, Int.ofNat 12528775068800, Int.ofNat 11240073699320, Int.ofNat 1804398897009, Int.ofNat 1274080546982, Int.negSucc 10102408737826, Int.ofNat 9763316352927,
    Int.negSucc 7598083151088, Int.negSucc 2491249673416, Int.ofNat 20975559260179, Int.negSucc 14065107377794, Int.negSucc 17606452642773, Int.ofNat 22281080928281, Int.ofNat 7676987354931, Int.negSucc 21447445365408,
    Int.negSucc 729972873272, Int.ofNat 16933725616813, Int.negSucc 1419627503891, Int.negSucc 11912360080594, Int.ofNat 933370638159, Int.ofNat 7566582379319, Int.ofNat 11483948379, Int.negSucc 4362258091011,
    Int.negSucc 512925697266, Int.ofNat 2332490397771, Int.ofNat 569327324505, Int.negSucc 1212529880123, Int.negSucc 419438601248, Int.ofNat 652796058738, Int.ofNat 232378958856, Int.negSucc 371695584434,
    Int.negSucc 87247866418, Int.ofNat 213762458342, Int.ofNat 2760513635, Int.negSucc 115261480486, Int.ofNat 34973146603, Int.ofNat 47302095160, Int.negSucc 38754362545, Int.negSucc 1378662149,
    Int.ofNat 17572107982, Int.negSucc 13148815183, Int.ofNat 2326678270, Int.ofNat 4230728523, Int.negSucc 3295293493, Int.ofNat 1621357041, Int.negSucc 469343380, Int.negSucc 286670444,
    Int.ofNat 182860194, Int.negSucc 160542345, Int.ofNat 69266693, Int.negSucc 25296722, Int.ofNat 11042340, Int.negSucc 2030503, Int.ofNat 1055138, Int.negSucc 86722,
    Int.ofNat 62740, Int.negSucc 557, Int.ofNat 1504, Int.ofNat 279, Int.negSucc 153, Int.ofNat 33, Int.negSucc 23, Int.ofNat 2
],
  [
    Int.ofNat 186871105358689423, Int.negSucc 355062778623379980, Int.ofNat 302567718125681239, Int.negSucc 226676072460410906, Int.ofNat 143411420635824434, Int.negSucc 70707076491191727, Int.ofNat 22036583947298928, Int.negSucc 278179301765494,
    Int.negSucc 2889628940038076, Int.negSucc 1385867739100, Int.ofNat 1146301924260307, Int.negSucc 129710930616483, Int.negSucc 568510772963446, Int.ofNat 217391187455673, Int.ofNat 179675518095340, Int.negSucc 98161808086158,
    Int.negSucc 74765706481198, Int.ofNat 53354692769278, Int.ofNat 15713220712940, Int.negSucc 10687624989641, Int.negSucc 4494320788588, Int.negSucc 5381224305114, Int.ofNat 11898990329962, Int.negSucc 8087725699334,
    Int.ofNat 3487183868437, Int.ofNat 9434972911174, Int.negSucc 22223813043182, Int.ofNat 4408135573060, Int.ofNat 24226665998036, Int.negSucc 16147762134382, Int.negSucc 15372655809850, Int.ofNat 19060184710995,
    Int.ofNat 7179319338111, Int.negSucc 15975748271352, Int.negSucc 3359261995888, Int.ofNat 11031711616174, Int.ofNat 2254597925521, Int.negSucc 6645681170899, Int.negSucc 1881329459792, Int.ofNat 3619965884685,
    Int.ofNat 1484400867718, Int.negSucc 1852515382303, Int.negSucc 1039974720891, Int.ofNat 943940037493, Int.ofNat 651527798603, Int.negSucc 516705369924, Int.negSucc 357559595726, Int.ofNat 309972622827,
    Int.ofNat 159689663534, Int.negSucc 190713567248, Int.negSucc 43879762947, Int.ofNat 110421075051, Int.negSucc 15280970174, Int.negSucc 49613448288, Int.ofNat 34294041044, Int.ofNat 4730399320,
    Int.negSucc 20931058449, Int.ofNat 11101414207, Int.ofNat 506334871, Int.negSucc 3527540199, Int.ofNat 3459896091, Int.negSucc 1465877718, Int.ofNat 27737264, Int.ofNat 131882991,
    Int.negSucc 266228979, Int.ofNat 121885770, Int.negSucc 59004892, Int.ofNat 25041461, Int.negSucc 5947990, Int.ofNat 2857062, Int.negSucc 320175, Int.ofNat 203704,
    Int.negSucc 6801, Int.ofNat 7815, Int.ofNat 527, Int.negSucc 188, Int.ofNat 87, Int.negSucc 59, Int.ofNat 7, Int.negSucc 5
],
  [
    Int.negSucc 51861979719680157, Int.ofNat 96766569696302849, Int.negSucc 77862010996970792, Int.ofNat 52369366788354933, Int.negSucc 27388337555630870, Int.ofNat 9131774127063405, Int.negSucc 238796132148173, Int.negSucc 1245019431717324,
    Int.negSucc 73718532503897, Int.ofNat 630318960962062, Int.ofNat 13358162140871, Int.negSucc 500761662721839, Int.ofNat 217391187455673, Int.ofNat 189871836717040, Int.negSucc 159054987786794, Int.negSucc 63142127406936,
    Int.ofNat 97749516039660, Int.ofNat 305572535415, Int.negSucc 30166103437145, Int.negSucc 1522584091119, Int.ofNat 4988239307726, Int.ofNat 10641686900440, Int.negSucc 11578682225582, Int.ofNat 5374547764305,
    Int.ofNat 1163266154165, Int.negSucc 14832528190994, Int.ofNat 18655480488742, Int.ofNat 6579549973858, Int.negSucc 26416123088820, Int.ofNat 5895154662948, Int.ofNat 21760166093083, Int.negSucc 12717648533939,
    Int.negSucc 13868447741652, Int.ofNat 13101514222631, Int.ofNat 8112417162294, Int.negSucc 9987608107539, Int.negSucc 4959093624198, Int.ofNat 6225200524622, Int.ofNat 3253267229090, Int.negSucc 3326648759469,
    Int.negSucc 2154670077363, Int.ofNat 1593648762080, Int.ofNat 1368314587304, Int.negSucc 740482665381, Int.negSucc 817796439635, Int.ofNat 383706086917, Int.ofNat 448034087400, Int.negSucc 239631943772,
    Int.negSucc 212419413937, Int.ofNat 163908721244, Int.ofNat 75032827787, Int.negSucc 108532352775, Int.negSucc 1957897244, Int.ofNat 58526626003, Int.negSucc 26677951965, Int.negSucc 13427774766,
    Int.ofNat 18937325458, Int.negSucc 8635679747, Int.negSucc 700001952, Int.ofNat 4831452838, Int.negSucc 2882960996, Int.ofNat 946178256, Int.negSucc 160099372, Int.negSucc 342664014,
    Int.ofNat 180985715, Int.negSucc 122285591, Int.ofNat 51658637, Int.negSucc 15793994, Int.ofNat 7127446, Int.negSucc 1051752, Int.ofNat 600276, Int.negSucc 33757,
    Int.ofNat 30092, Int.ofNat 647, Int.ofNat 206, Int.ofNat 209, Int.negSucc 133, Int.ofNat 20, Int.negSucc 14, Int.ofNat 1
],
  [
    Int.ofNat 10361529947615485, Int.negSucc 18857448872316188, Int.ofNat 13985899224019784, Int.negSucc 7956820881271245, Int.ofNat 2889244486626968, Int.negSucc 118268790136713, Int.negSucc 446468763392651, Int.ofNat 28393383288161,
    Int.ofNat 157795948065926, Int.ofNat 124391580081121, Int.negSucc 324102886528765, Int.ofNat 111419008391918, Int.ofNat 179675518095340, Int.negSucc 159054987786794, Int.negSucc 55266020019781, Int.ofNat 124402095230102,
    Int.negSucc 23214450278037, Int.negSucc 44463133889455, Int.ofNat 14392885371554, Int.ofNat 13365346362112, Int.ofNat 3412455355925, Int.negSucc 15636937635257, Int.ofNat 8786589931337, Int.negSucc 885754875998,
    Int.negSucc 7458315607349, Int.ofNat 18530924365154, Int.negSucc 11517773960756, Int.negSucc 17293006890210, Int.ofNat 23908911032257, Int.ofNat 5448505429918, Int.negSucc 23438203861835, Int.ofNat 4119153102880,
    Int.ofNat 17668354207968, Int.negSucc 7316619672827, Int.negSucc 12187455828012, Int.ofNat 6176579038333, Int.ofNat 8109223264913, Int.negSucc 3760257087311, Int.negSucc 5149067372771, Int.ofNat 1817320115868,
    Int.ofNat 3083497562222, Int.negSucc 735471464238, Int.negSucc 1762443972249, Int.ofNat 283022750279, Int.ofNat 983674475418, Int.negSucc 151020995447, Int.negSucc 533720343529, Int.ofNat 127293994798,
    Int.ofNat 268981926976, Int.negSucc 114450727606, Int.negSucc 114714442193, Int.ofNat 90795988278, Int.ofNat 26483774520, Int.negSucc 55676857937, Int.ofNat 16971685304, Int.ofNat 15512192166,
    Int.negSucc 19818607819, Int.ofNat 6622725499, Int.ofNat 3524830106, Int.negSucc 4008531175, Int.ofNat 2618086598, Int.negSucc 885595733, Int.negSucc 242503856, Int.ofNat 202265628,
    Int.negSucc 221464612, Int.ofNat 96020354, Int.negSucc 38029274, Int.ofNat 16401080, Int.negSucc 3129621, Int.ofNat 1627305, Int.negSucc 131118, Int.ofNat 99305,
    Int.negSucc 589, Int.ofNat 2493, Int.ofNat 450, Int.negSucc 247, Int.ofNat 55, Int.negSucc 39, Int.ofNat 3, Int.negSucc 2
],
  [
    Int.negSucc 1403006781926658, Int.ofNat 2446320299346225, Int.negSucc 1557615059656192, Int.ofNat 584978013855127, Int.ofNat 46594763339991, Int.negSucc 208222972991533, Int.ofNat 103415605843202, Int.negSucc 36490008800167,
    Int.ofNat 94278311883782, Int.negSucc 119301448407457, Int.negSucc 4803438224012, Int.ofNat 140410852254294, Int.negSucc 98161808086158, Int.negSucc 63142127406936, Int.ofNat 124402095230102, Int.negSucc 33227328981309,
    Int.negSucc 50007559439953, Int.ofNat 31276319540961, Int.ofNat 14811603425185, Int.negSucc 9613427260530, Int.negSucc 15313359490433, Int.ofNat 14224443284048, Int.negSucc 2191565924235, Int.negSucc 4513655607069,
    Int.ofNat 12489662378171, Int.negSucc 17105824868901, Int.negSucc 634328648761, Int.ofNat 24948942192457, Int.negSucc 15045366928755, Int.negSucc 16962073216957, Int.ofNat 21139801673798, Int.ofNat 5846603497585,
    Int.negSucc 18871598331025, Int.ofNat 435412995245, Int.ofNat 13668440161008, Int.negSucc 1868936470369, Int.negSucc 8823418784171, Int.ofNat 1208550013066, Int.ofNat 5308164093419, Int.negSucc 371369039214,
    Int.negSucc 3048147130400, Int.negSucc 61062981397, Int.ofNat 1707812658810, Int.ofNat 153602410603, Int.negSucc 955901267821, Int.negSucc 88372301199, Int.ofNat 532738649648, Int.negSucc 529139791,
    Int.negSucc 282928291305, Int.ofNat 54281187196, Int.ofNat 132501908235, Int.negSucc 69772057991, Int.negSucc 41392894302, Int.ofNat 56013998662, Int.negSucc 8221531567, Int.negSucc 22792576652,
    Int.ofNat 16714958791, Int.negSucc 2902203765, Int.negSucc 3266167356, Int.ofNat 4616293362, Int.negSucc 2154276060, Int.ofNat 289649299, Int.ofNat 85546741, Int.negSucc 337988626,
    Int.ofNat 157744561, Int.negSucc 82776441, Int.ofNat 34769700, Int.negSucc 8501529, Int.ofNat 4085787, Int.negSucc 443361, Int.ofNat 294676, Int.negSucc 8019,
    Int.ofNat 11268, Int.ofNat 847, Int.negSucc 312, Int.ofNat 135, Int.negSucc 94, Int.ofNat 11, Int.negSucc 8, Int.ofNat 0
]
]

private def bx_LL_3_r3_e0_p2 : List (List Int) := [
  [
    Int.ofNat 89469377989276, Int.negSucc 131471309359331, Int.ofNat 25832082836545, Int.ofNat 64228233709673, Int.negSucc 85259214048007, Int.ofNat 52193737372920, Int.negSucc 17136352914237, Int.ofNat 8813467660831,
    Int.ofNat 2524498802256, Int.negSucc 40744670098536, Int.ofNat 65465564463863, Int.negSucc 15887859601917, Int.negSucc 74765706481198, Int.ofNat 97749516039660, Int.negSucc 23214450278037, Int.negSucc 50007559439953,
    Int.ofNat 37257720211591, Int.ofNat 12730245109196, Int.negSucc 19681903629688, Int.negSucc 10417519097586, Int.ofNat 21290858264359, Int.negSucc 6264227945116, Int.negSucc 3989386585333, Int.ofNat 8688959234267,
    Int.negSucc 15328421395995, Int.ofNat 10656529748994, Int.ofNat 12744591651566, Int.negSucc 25299139267984, Int.ofNat 1456581348641, Int.ofNat 24164971948481, Int.negSucc 12033865504564, Int.negSucc 15241201738162,
    Int.ofNat 15131858659996, Int.ofNat 7474306914460, Int.negSucc 13204080592254, Int.negSucc 3462789081028, Int.ofNat 9391509299678, Int.ofNat 1968762998198, Int.negSucc 5772719630250, Int.negSucc 1396645739447,
    Int.ofNat 3199862333903, Int.ofNat 1004513824497, Int.negSucc 1685777760820, Int.negSucc 646179782266, Int.ofNat 901183096394, Int.ofNat 345192310375, Int.negSucc 505075834375, Int.negSucc 133025241676,
    Int.ofNat 286110154160, Int.ofNat 12721782456, Int.negSucc 151930415749, Int.ofNat 39650458120, Int.ofNat 62768213939, Int.negSucc 46288736408, Int.negSucc 4919030061, Int.ofNat 22313053173,
    Int.negSucc 14490829367, Int.ofNat 1364534407, Int.ofNat 5469269018, Int.negSucc 3725846947, Int.ofNat 1536425582, Int.negSucc 334819634, Int.negSucc 394351742, Int.ofNat 219455585,
    Int.negSucc 161649256, Int.ofNat 67641540, Int.negSucc 21148612, Int.ofNat 9531548, Int.negSucc 1352084, Int.ofNat 803151, Int.negSucc 37831, Int.ofNat 39429,
    Int.ofNat 1257, Int.ofNat 113, Int.ofNat 306, Int.negSucc 204, Int.ofNat 30, Int.negSucc 22, Int.ofNat 1, Int.negSucc 1
],
  [
    Int.negSucc 128845923157, Int.negSucc 3386470925897, Int.ofNat 7981284895852, Int.negSucc 7508902862487, Int.negSucc 1543222007020, Int.ofNat 9770182636531, Int.negSucc 12265113389034, Int.ofNat 8449080837532,
    Int.negSucc 4837963634954, Int.negSucc 7406220564602, Int.ofNat 34967458570578, Int.negSucc 63561905483977, Int.ofNat 53354692769278, Int.ofNat 305572535415, Int.negSucc 44463133889455, Int.ofNat 31276319540961,
    Int.ofNat 12730245109196, Int.negSucc 22313914662595, Int.negSucc 5764186980843, Int.ofNat 24889951176563, Int.negSucc 11990726568457, Int.negSucc 5036695649050, Int.ofNat 8683479297134, Int.negSucc 12401679823181,
    Int.ofNat 13801376054656, Int.ofNat 860903481537, Int.negSucc 22760894197671, Int.ofNat 18259750901835, Int.ofNat 13219839480653, Int.negSucc 24405078377347, Int.ofNat 123175707588, Int.ofNat 19867622421229,
    Int.negSucc 7513844004713, Int.negSucc 13303224217967, Int.ofNat 8521571457248, Int.ofNat 8460476051657, Int.negSucc 6409395637848, Int.negSucc 5348954389065, Int.ofNat 3891149888095, Int.ofNat 3309690228130,
    Int.negSucc 2087683304822, Int.negSucc 1967654237875, Int.ofNat 1078976999091, Int.ofNat 1116192497009, Int.negSucc 595402325042, Int.negSucc 588375476584, Int.ofNat 366402109804, Int.ofNat 268810771199,
    Int.negSucc 234345949927, Int.negSucc 88752468284, Int.ofNat 141119084448, Int.negSucc 2415625147, Int.negSucc 67835723388, Int.ofNat 35580113681, Int.ofNat 12104924604, Int.negSucc 25577100087,
    Int.ofNat 10729667715, Int.ofNat 2700630869, Int.negSucc 4670410489, Int.ofNat 3549759549, Int.negSucc 1250002109, Int.negSucc 216784097, Int.ofNat 228585508, Int.negSucc 278889583,
    Int.ofNat 119791050, Int.negSucc 48191667, Int.ofNat 20682429, Int.negSucc 3773999, Int.ofNat 2032046, Int.negSucc 138606, Int.ofNat 120111, Int.ofNat 788,
    Int.ofNat 2531, Int.ofNat 638, Int.negSucc 380, Int.ofNat 76, Int.negSucc 56, Int.ofNat 5, Int.negSucc 3, Int.ofNat 0
],
  [
    Int.negSucc 4064032890437, Int.ofNat 8591295257526, Int.negSucc 9208588624465, Int.ofNat 10256027926726, Int.negSucc 11823100677178, Int.ofNat 15739306674072, Int.negSucc 20879474678066, Int.ofNat 26850831349312,
    Int.negSucc 31168016677280, Int.ofNat 34443349623025, Int.negSucc 29999099899074, Int.ofNat 12528775068800, Int.ofNat 15713220712940, Int.negSucc 30166103437145, Int.ofNat 14392885371554, Int.ofNat 14811603425185,
    Int.negSucc 19681903629688, Int.negSucc 5764186980843, Int.ofNat 24899525218405, Int.negSucc 15988633465451, Int.negSucc 4146791537412, Int.ofNat 10472033946077, Int.negSucc 9680510719889, Int.ofNat 12471752489826,
    Int.negSucc 5934091555152, Int.negSucc 14205814022588, Int.ofNat 24120761118684, Int.negSucc 2644603248298, Int.negSucc 24447064999433, Int.ofNat 16487617322891, Int.ofNat 13053998281296, Int.negSucc 19429244806199,
    Int.negSucc 2490153617076, Int.ofNat 15734975485774, Int.negSucc 2322230457442, Int.negSucc 10714973098647, Int.ofNat 2870389369337, Int.ofNat 6701446077685, Int.negSucc 1899115459400, Int.negSucc 4002803797898,
    Int.ofNat 956990935851, Int.ofNat 2317519316364, Int.negSucc 437554082414, Int.negSucc 1308143701110, Int.ofNat 242600015688, Int.ofNat 708540652428, Int.negSucc 188289612368, Int.negSucc 350317093069,
    Int.ofNat 159473173509, Int.ofNat 142985161730, Int.negSucc 122575889083, Int.negSucc 30001144491, Int.ofNat 75189897787, Int.negSucc 20647396486, Int.negSucc 24172226988, Int.ofNat 21887973771,
    Int.negSucc 5906518184, Int.negSucc 3228471372, Int.ofNat 5718151563, Int.negSucc 2740305550, Int.ofNat 469238216, Int.ofNat 77245767, Int.negSucc 411380665, Int.ofNat 190098351,
    Int.negSucc 100370122, Int.ofNat 41720824, Int.negSucc 9707698, Int.ofNat 4799361, Int.negSucc 443235, Int.ofNat 332094, Int.negSucc 3978, Int.ofNat 11276,
    Int.ofNat 1221, Int.negSucc 564, Int.ofNat 176, Int.negSucc 130, Int.ofNat 14, Int.negSucc 11, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 11368964158029, Int.negSucc 22835882110512, Int.ofNat 22963878918645, Int.negSucc 23195975178768, Int.ofNat 23131532356037, Int.negSucc 22832763766663, Int.ofNat 21069460636686, Int.negSucc 18007170017588,
    Int.ofNat 12245202480898, Int.negSucc 5068387008191, Int.negSucc 4478775627025, Int.ofNat 11240073699320, Int.negSucc 10687624989641, Int.negSucc 1522584091119, Int.ofNat 13365346362112, Int.negSucc 9613427260530,
    Int.negSucc 10417519097586, Int.ofNat 24889951176563, Int.negSucc 15988633465451, Int.negSucc 2627612065790, Int.ofNat 11823874101918, Int.negSucc 9779883519745, Int.ofNat 10319612651111, Int.negSucc 9469699607300,
    Int.negSucc 6206798829655, Int.ofNat 22500397406700, Int.negSucc 14756979046240, Int.negSucc 14118799843576, Int.ofNat 25519124133561, Int.negSucc 1128556341032, Int.negSucc 21426941569866, Int.ofNat 10841985835077,
    Int.ofNat 12266029909521, Int.negSucc 13211629767257, Int.negSucc 5481342499209, Int.ofNat 11130966248286, Int.ofNat 2298813950318, Int.negSucc 7669254035477, Int.negSucc 1179284263497, Int.ofNat 4627893179785,
    Int.ofNat 756462096595, Int.negSucc 2579893514187, Int.negSucc 474878579826, Int.ofNat 1400908165982, Int.ofNat 229604910496, Int.negSucc 760731327807, Int.negSucc 47933529738, Int.ofNat 401996518982,
    Int.negSucc 49357604378, Int.negSucc 192362328012, Int.ofNat 78844014208, Int.ofNat 67384064335, Int.negSucc 64597887540, Int.ofNat 1834486399, Int.ofNat 26283381357, Int.negSucc 19599231751,
    Int.ofNat 2656524633, Int.ofNat 6371579210, Int.negSucc 4518910751, Int.ofNat 1948396155, Int.negSucc 404736714, Int.negSucc 476638849, Int.ofNat 261349161, Int.negSucc 190029428,
    Int.ofNat 78059870, Int.negSucc 23085150, Int.ofNat 10612939, Int.negSucc 1285039, Int.ofNat 849534, Int.negSucc 24017, Int.ofNat 37615, Int.ofNat 2107,
    Int.negSucc 429, Int.ofNat 380, Int.negSucc 275, Int.ofNat 37, Int.negSucc 28, Int.ofNat 2, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.negSucc 6706282268925, Int.ofNat 12884356706652, Int.negSucc 12629472772896, Int.ofNat 11317833030211, Int.negSucc 10097846469679, Int.ofNat 7903434140536, Int.negSucc 5598427805995, Int.ofNat 2899273497890,
    Int.negSucc 438407029961, Int.negSucc 862826382593, Int.ofNat 986975445197, Int.ofNat 1804398897009, Int.negSucc 4494320788588, Int.ofNat 4988239307726, Int.ofNat 3412455355925, Int.negSucc 15313359490433,
    Int.ofNat 21290858264359, Int.negSucc 11990726568457, Int.negSucc 4146791537412, Int.ofNat 11823874101918, Int.negSucc 10941449418669, Int.ofNat 9111035490585, Int.negSucc 9412624613686, Int.negSucc 1180500472545,
    Int.ofNat 19375568580931, Int.negSucc 20703950987193, Int.negSucc 2639421487287, Int.ofNat 25697839730080, Int.negSucc 15632256908421, Int.negSucc 14270149862112, Int.ofNat 20635341659498, Int.ofNat 1221286100522,
    Int.negSucc 16771987880963, Int.ofNat 5516791371656, Int.ofNat 11280984963008, Int.negSucc 6491459597475, Int.negSucc 7051949113760, Int.ofNat 4915395643564, Int.ofNat 4249458148231, Int.negSucc 3059747878878,
    Int.negSucc 2466707743785, Int.ofNat 1746898027290, Int.ofNat 1363284772900, Int.negSucc 996860298409, Int.negSucc 690835220266, Int.ofNat 591357755440, Int.ofNat 291967541740, Int.negSucc 350892782817,
    Int.negSucc 75793870092, Int.ofNat 192695993427, Int.negSucc 23872259990, Int.negSucc 83440284358, Int.ofNat 51239090464, Int.ofNat 11932681043, Int.negSucc 31713720411, Int.ofNat 13725968721,
    Int.ofNat 2905006963, Int.negSucc 5620283167, Int.ofNat 4269177803, Int.negSucc 1415402047, Int.negSucc 298689535, Int.ofNat 284715138, Int.negSucc 323548746, Int.ofNat 134820628,
    Int.negSucc 50808540, Int.ofNat 22005567, Int.negSucc 3431909, Int.ofNat 2030634, Int.negSucc 90891, Int.ofNat 108522, Int.ofNat 3112, Int.ofNat 1095,
    Int.ofNat 766, Int.negSucc 524, Int.ofNat 88, Int.negSucc 68, Int.ofNat 6, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 3871712264935, Int.negSucc 7174046811423, Int.ofNat 7298642154234, Int.negSucc 6318466490655, Int.ofNat 6059537907662, Int.negSucc 4835089111928, Int.ofNat 4388925161198, Int.negSucc 3264253514632,
    Int.ofNat 2839952779689, Int.negSucc 1900870396728, Int.ofNat 855674932180, Int.ofNat 1274080546982, Int.negSucc 5381224305114, Int.ofNat 10641686900440, Int.negSucc 15636937635257, Int.ofNat 14224443284048,
    Int.negSucc 6264227945116, Int.negSucc 5036695649050, Int.ofNat 10472033946077, Int.negSucc 9779883519745, Int.ofNat 9111035490585, Int.negSucc 8323859895952, Int.ofNat 963670866446, Int.ofNat 15563511866280,
    Int.negSucc 22476340925194, Int.ofNat 4888405352125, Int.ofNat 20936706120893, Int.negSucc 23743122377750, Int.negSucc 3029439860862, Int.ofNat 23883580602361, Int.negSucc 11099317594776, Int.negSucc 13291775158769,
    Int.ofNat 14950720703980, Int.ofNat 3790171956362, Int.negSucc 12545019539875, Int.ofNat 655003918703, Int.ofNat 8635955750895, Int.negSucc 1560385245211, Int.negSucc 5376728222677, Int.ofNat 1183705542853,
    Int.ofNat 3159785049680, Int.negSucc 711604481657, Int.negSucc 1781430163492, Int.ofNat 445503517998, Int.ofNat 951522207701, Int.negSucc 323930100248, Int.negSucc 457607676807, Int.ofNat 245502301181,
    Int.ofNat 177137719057, Int.negSucc 171169834093, Int.negSucc 31610496906, Int.ofNat 96839495887, Int.negSucc 27915977770, Int.negSucc 29468461101, Int.ofNat 26947561979, Int.negSucc 7010603614,
    Int.negSucc 4252851040, Int.ofNat 6850235645, Int.negSucc 3068951744, Int.ofNat 399966548, Int.ofNat 161969014, Int.negSucc 484789410, Int.ofNat 212996093, Int.negSucc 103445235,
    Int.ofNat 42805164, Int.negSucc 8507725, Int.ofNat 4559929, Int.negSucc 287721, Int.ofNat 284207, Int.ofNat 3229, Int.ofNat 6922, Int.ofNat 1446,
    Int.negSucc 879, Int.ofNat 195, Int.negSucc 151, Int.ofNat 15, Int.negSucc 11, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2048771317212, Int.ofNat 3543926818282, Int.negSucc 3645879404824, Int.ofNat 2644103304206, Int.negSucc 2310115231365, Int.ofNat 886860605387, Int.negSucc 100503215458, Int.negSucc 1747643646635,
    Int.ofNat 3140473654536, Int.negSucc 5492808026779, Int.ofNat 7654372426990, Int.negSucc 10102408737826, Int.ofNat 11898990329962, Int.negSucc 11578682225582, Int.ofNat 8786589931337, Int.negSucc 2191565924235,
    Int.negSucc 3989386585333, Int.ofNat 8683479297134, Int.negSucc 9680510719889, Int.ofNat 10319612651111, Int.negSucc 9412624613686, Int.ofNat 963670866446, Int.ofNat 13388957522990, Int.negSucc 22582250369262,
    Int.ofNat 10034850381045, Int.ofNat 15763008531520, Int.negSucc 25764886192186, Int.ofNat 7057503966492, Int.ofNat 20087770326662, Int.negSucc 20113854428050, Int.negSucc 5387407373292, Int.ofNat 18868086238389,
    Int.negSucc 5561960086658, Int.negSucc 11980497874433, Int.ofNat 9344557645631, Int.ofNat 6217125576987, Int.negSucc 8344259459378, Int.negSucc 3037749314409, Int.ofNat 5765929373214, Int.ofNat 1536836190852,
    Int.negSucc 3461745506653, Int.negSucc 783968301408, Int.ofNat 1941838772728, Int.ofNat 337837371243, Int.negSucc 1058064901702, Int.negSucc 66236190662, Int.ofNat 551925811958, Int.negSucc 67283137856,
    Int.negSucc 258087929274, Int.ofNat 103232472299, Int.ofNat 88691658600, Int.negSucc 81919011773, Int.ofNat 230107834, Int.ofNat 33671064717, Int.negSucc 22980109166, Int.ofNat 1813083750,
    Int.ofNat 8102821686, Int.negSucc 5184109742, Int.ofNat 1933735544, Int.negSucc 265413302, Int.negSucc 608354121, Int.ofNat 302281838, Int.negSucc 194383783, Int.ofNat 78090319,
    Int.negSucc 19657169, Int.ofNat 9649414, Int.negSucc 816453, Int.ofNat 690482, Int.negSucc 1038, Int.ofNat 24131, Int.ofNat 2577, Int.negSucc 1211,
    Int.ofNat 401, Int.negSucc 315, Int.ofNat 37, Int.negSucc 28, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1131417507797, Int.ofNat 2762544239802, Int.negSucc 2599416500596, Int.ofNat 3477137448048, Int.negSucc 3605296935845, Int.ofNat 4887203758059, Int.negSucc 5270923762886, Int.ofNat 6921673791065,
    Int.negSucc 7459249265706, Int.ofNat 9133104380381, Int.negSucc 9285446632121, Int.ofNat 9763316352927, Int.negSucc 8087725699334, Int.ofNat 5374547764305, Int.negSucc 885754875998, Int.negSucc 4513655607069,
    Int.ofNat 8688959234267, Int.negSucc 12401679823181, Int.ofNat 12471752489826, Int.negSucc 9469699607300, Int.negSucc 1180500472545, Int.ofNat 15563511866280, Int.negSucc 22582250369262, Int.ofNat 12355235469637,
    Int.ofNat 12673479733856, Int.negSucc 26615362832318, Int.ofNat 13570509950484, Int.ofNat 13618301452422, Int.negSucc 24378364313717, Int.ofNat 4557583726533, Int.ofNat 17487438893946, Int.negSucc 13415651277932,
    Int.negSucc 6257680873585, Int.ofNat 13727850444555, Int.negSucc 770086718367, Int.negSucc 10463681118731, Int.ofNat 2980198872819, Int.ofNat 6829456763357, Int.negSucc 2728283982789, Int.negSucc 4021649517585,
    Int.ofNat 1883342578937, Int.ofNat 2187879765815, Int.negSucc 1193817668294, Int.negSucc 1089330920082, Int.ofNat 749485426747, Int.ofNat 463176470874, Int.negSucc 458108390682, Int.negSucc 133653067055,
    Int.ofNat 255290707045, Int.negSucc 15472876271, Int.negSucc 113077149898, Int.ofNat 58679611242, Int.ofNat 20987516129, Int.negSucc 39102890800, Int.ofNat 13968384548, Int.ofNat 5422568726,
    Int.negSucc 7001748484, Int.ofNat 4469184854, Int.negSucc 1203239301, Int.negSucc 547931292, Int.ofNat 370123899, Int.negSucc 335488633, Int.ofNat 133444264, Int.negSucc 42429592,
    Int.ofNat 19278603, Int.negSucc 2130867, Int.ofNat 1573619, Int.negSucc 19973, Int.ofNat 68623, Int.ofNat 4382, Int.negSucc 1042, Int.ofNat 771,
    Int.negSucc 605, Int.ofNat 85, Int.negSucc 66, Int.ofNat 5, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def bx_LL_3_r3_e0_p3 : List (List Int) := [
  [
    Int.ofNat 2081761712061, Int.negSucc 4197447336744, Int.ofNat 4571942490002, Int.negSucc 5067646699366, Int.ofNat 5797766051200, Int.negSucc 6775022799002, Int.ofNat 7698298577731, Int.negSucc 8937856013045,
    Int.ofNat 9498336598820, Int.negSucc 10159756852062, Int.ofNat 9103859963845, Int.negSucc 7598083151088, Int.ofNat 3487183868437, Int.ofNat 1163266154165, Int.negSucc 7458315607349, Int.ofNat 12489662378171,
    Int.negSucc 15328421395995, Int.ofNat 13801376054656, Int.negSucc 5934091555152, Int.negSucc 6206798829655, Int.ofNat 19375568580931, Int.negSucc 22476340925194, Int.ofNat 10034850381045, Int.ofNat 12673479733856,
    Int.negSucc 27311972991662, Int.ofNat 16588276330818, Int.ofNat 9826432213546, Int.negSucc 25269314851161, Int.ofNat 12645037908967, Int.ofNat 13090058460786, Int.negSucc 19166887543382, Int.ofNat 1250739314091,
    Int.ofNat 13947431776379, Int.negSucc 8155811038978, Int.negSucc 7020301941297, Int.ofNat 8681598965481, Int.ofNat 2704134187511, Int.negSucc 6586265684112, Int.negSucc 801845481039, Int.ofNat 4256513393921,
    Int.ofNat 108733831301, Int.negSucc 2510180147416, Int.ofNat 147175778069, Int.ofNat 1377278561614, Int.negSucc 246526947338, Int.negSucc 683450808460, Int.ofNat 253511042993, Int.ofNat 281827058903,
    Int.negSucc 201459921190, Int.negSucc 69674889122, Int.ofNat 122801802857, Int.negSucc 21458476113, Int.negSucc 43019844992, Int.ofNat 30625026483, Int.negSucc 4015561590, Int.negSucc 6956244608,
    Int.ofNat 7711253310, Int.negSucc 2844360422, Int.negSucc 55810513, Int.ofNat 347931673, Int.negSucc 526917768, Int.ofNat 213041976, Int.negSucc 85668333, Int.ofNat 36410792,
    Int.negSucc 5174815, Int.ofNat 3384574, Int.negSucc 80838, Int.ofNat 173842, Int.ofNat 7199, Int.ofNat 909, Int.ofNat 1391, Int.negSucc 1070,
    Int.ofNat 182, Int.negSucc 145, Int.ofNat 12, Int.negSucc 9, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 6329652753665, Int.ofNat 12564601820936, Int.negSucc 13041808852051, Int.ofNat 13283725937628, Int.negSucc 13849553533661, Int.ofNat 14009759885408, Int.negSucc 13922256619059, Int.ofNat 13093232720512,
    Int.negSucc 11124951782758, Int.ofNat 8081166687115, Int.negSucc 3137429749783, Int.negSucc 2491249673416, Int.ofNat 9434972911174, Int.negSucc 14832528190994, Int.ofNat 18530924365154, Int.negSucc 17105824868901,
    Int.ofNat 10656529748994, Int.ofNat 860903481537, Int.negSucc 14205814022588, Int.ofNat 22500397406700, Int.negSucc 20703950987193, Int.ofNat 4888405352125, Int.ofNat 15763008531520, Int.negSucc 26615362832318,
    Int.ofNat 16588276330818, Int.ofNat 9037506164681, Int.negSucc 25067266525189, Int.ofNat 16123728737241, Int.ofNat 8501098525094, Int.negSucc 21769526992652, Int.ofNat 8015983576590, Int.ofNat 12221241098657,
    Int.negSucc 13312593638388, Int.negSucc 1521410441027, Int.ofNat 11115143873016, Int.negSucc 3795496344690, Int.negSucc 7198377560243, Int.ofNat 4555307789161, Int.ofNat 4119787013864, Int.negSucc 3461293017682,
    Int.negSucc 2176673545865, Int.ofNat 2210382368801, Int.ofNat 1027587308294, Int.negSucc 1309071976124, Int.negSucc 374548775111, Int.ofNat 729863399051, Int.ofNat 45514844464, Int.negSucc 365978665787,
    Int.ofNat 79539733032, Int.ofNat 143349192650, Int.negSucc 89933271654, Int.negSucc 19354105392, Int.ofNat 45026055790, Int.negSucc 21440573788, Int.negSucc 2734402604, Int.ofNat 10539724319,
    Int.negSucc 5239512404, Int.ofNat 1198842191, Int.ofNat 117709152, Int.negSucc 739568141, Int.ofNat 316168019, Int.negSucc 161882297, Int.ofNat 65070902, Int.negSucc 11765395,
    Int.ofNat 6893771, Int.negSucc 250014, Int.ofNat 406080, Int.ofNat 11562, Int.ofNat 7588, Int.ofNat 2362, Int.negSucc 1721, Int.ofNat 363,
    Int.negSucc 297, Int.ofNat 29, Int.negSucc 22, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 7249550842163, Int.negSucc 13760030954781, Int.ofNat 13560993948650, Int.negSucc 11798852379449, Int.ofNat 10335478224829, Int.negSucc 7138538225991, Int.ofNat 3879435390664, Int.ofNat 1052518402314,
    Int.negSucc 6164369755547, Int.ofNat 12027804350645, Int.negSucc 17327180937484, Int.ofNat 20975559260179, Int.negSucc 22223813043182, Int.ofNat 18655480488742, Int.negSucc 11517773960756, Int.negSucc 634328648761,
    Int.ofNat 12744591651566, Int.negSucc 22760894197671, Int.ofNat 24120761118684, Int.negSucc 14756979046240, Int.negSucc 2639421487287, Int.ofNat 20936706120893, Int.negSucc 25764886192186, Int.ofNat 13570509950484,
    Int.ofNat 9826432213546, Int.negSucc 25067266525189, Int.ofNat 16640107764084, Int.ofNat 5812504639842, Int.negSucc 21188226135580, Int.ofNat 12671855918972, Int.ofNat 9158752532709, Int.negSucc 15949726181858,
    Int.ofNat 3210985261000, Int.ofNat 10350050712085, Int.negSucc 8692423929284, Int.negSucc 4399487772560, Int.ofNat 8503303724909, Int.ofNat 1061142811906, Int.negSucc 6075924959226, Int.ofNat 220320727428,
    Int.ofNat 3653530947854, Int.negSucc 556362553415, Int.negSucc 1947737522481, Int.ofNat 562083164285, Int.ofNat 911959061284, Int.negSucc 450082130918, Int.negSucc 342055296593, Int.ofNat 299925403886,
    Int.ofNat 63815005078, Int.negSucc 156140707840, Int.ofNat 41450153836, Int.ofNat 44698056947, Int.negSucc 44022954797, Int.ofNat 8096508373, Int.ofNat 10790131977, Int.negSucc 8094930881,
    Int.ofNat 3541216645, Int.negSucc 494701845, Int.negSucc 891332209, Int.ofNat 432024414, Int.negSucc 286215333, Int.ofNat 110133321, Int.negSucc 25137324, Int.ofNat 13324628,
    Int.negSucc 676619, Int.ofNat 889308, Int.ofNat 18243, Int.ofNat 25151, Int.ofNat 3816, Int.negSucc 2463, Int.ofNat 677, Int.negSucc 568,
    Int.ofNat 66, Int.negSucc 51, Int.ofNat 2, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5504831898136, Int.negSucc 11826199306677, Int.ofNat 12453512627258, Int.negSucc 14670743668819, Int.ofNat 16442488463816, Int.negSucc 19561662852246, Int.ofNat 21572322103602, Int.negSucc 24212329251133,
    Int.ofNat 24544727549317, Int.negSucc 24166954505145, Int.ofNat 20126733015004, Int.negSucc 14065107377794, Int.ofNat 4408135573060, Int.ofNat 6579549973858, Int.negSucc 17293006890210, Int.ofNat 24948942192457,
    Int.negSucc 25299139267984, Int.ofNat 18259750901835, Int.negSucc 2644603248298, Int.negSucc 14118799843576, Int.ofNat 25697839730080, Int.negSucc 23743122377750, Int.ofNat 7057503966492, Int.ofNat 13618301452422,
    Int.negSucc 25269314851161, Int.ofNat 16123728737241, Int.ofNat 5812504639842, Int.negSucc 20303555758732, Int.ofNat 14870496141429, Int.ofNat 5438109054779, Int.negSucc 16789387577463, Int.ofNat 7232791128837,
    Int.ofNat 8055975087941, Int.negSucc 10899854045494, Int.negSucc 163914968183, Int.ofNat 8978472769853, Int.negSucc 3254588804794, Int.negSucc 5689555610501, Int.ofNat 3544487692905, Int.ofNat 3025010920371,
    Int.negSucc 2681517678414, Int.negSucc 1341641539216, Int.ofNat 1719958466871, Int.ofNat 420046888478, Int.negSucc 972646449550, Int.ofNat 5321770055, Int.ofNat 469432146745, Int.negSucc 141454669118,
    Int.negSucc 167496077486, Int.ofNat 131482128725, Int.ofNat 14502886035, Int.negSucc 62928631362, Int.ofNat 26725281503, Int.ofNat 5448865007, Int.negSucc 10530280763, Int.ofNat 7112964344,
    Int.negSucc 1710834637, Int.negSucc 823022198, Int.ofNat 533138165, Int.negSucc 472906467, Int.ofNat 176681879, Int.negSucc 50603146, Int.ofNat 24473709, Int.negSucc 1670501,
    Int.ofNat 1841922, Int.ofNat 27930, Int.ofNat 65655, Int.ofNat 5964, Int.negSucc 2970, Int.ofNat 1179, Int.negSucc 1017, Int.ofNat 139,
    Int.negSucc 110, Int.ofNat 7, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12668983376321, Int.ofNat 25223887481826, Int.negSucc 24840354940266, Int.ofNat 24101930149568, Int.negSucc 22678226263303, Int.ofNat 20562563428855, Int.negSucc 17048563404326, Int.ofNat 12517510835785,
    Int.negSucc 6011229987838, Int.negSucc 1226179252293, Int.ofNat 9947806306363, Int.negSucc 17606452642773, Int.ofNat 24226665998036, Int.negSucc 26416123088820, Int.ofNat 23908911032257, Int.negSucc 15045366928755,
    Int.ofNat 1456581348641, Int.ofNat 13219839480653, Int.negSucc 24447064999433, Int.ofNat 25519124133561, Int.negSucc 15632256908421, Int.negSucc 3029439860862, Int.ofNat 20087770326662, Int.negSucc 24378364313717,
    Int.ofNat 12645037908967, Int.ofNat 8501098525094, Int.negSucc 21188226135580, Int.ofNat 14870496141429, Int.ofNat 3634093506020, Int.negSucc 16804587543445, Int.ofNat 10773966399360, Int.ofNat 5689783236397,
    Int.negSucc 12088434104842, Int.ofNat 3624686120710, Int.ofNat 7093306188785, Int.negSucc 6783721875089, Int.negSucc 2497717560357, Int.ofNat 6022631066984, Int.ofNat 116003891656, Int.negSucc 4089990683485,
    Int.ofNat 706040537632, Int.ofNat 2342170517870, Int.negSucc 815223533249, Int.negSucc 1128622248351, Int.ofNat 657468647706, Int.ofNat 415165026858, Int.negSucc 428206684803, Int.negSucc 65969533437,
    Int.ofNat 217341953865, Int.negSucc 55855564675, Int.negSucc 63531656611, Int.ofNat 51168736900, Int.negSucc 8519254759, Int.negSucc 10882740328, Int.ofNat 11622181646, Int.negSucc 3765384601,
    Int.negSucc 285062580, Int.ofNat 568232640, Int.negSucc 728347299, Int.ofNat 268900351, Int.negSucc 96178838, Int.ofNat 42762491, Int.negSucc 3827946, Int.ofNat 3625291,
    Int.ofNat 39906, Int.ofNat 151474, Int.ofNat 9257, Int.negSucc 2503, Int.ofNat 1917, Int.negSucc 1699, Int.ofNat 275, Int.negSucc 223,
    Int.ofNat 16, Int.negSucc 12, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 761060382326, Int.ofNat 2106931439862, Int.negSucc 3253890024353, Int.ofNat 5509123982832, Int.negSucc 8333078581175, Int.ofNat 11964449158024, Int.negSucc 15971256664054, Int.ofNat 19937004414820,
    Int.negSucc 23558187758958, Int.ofNat 25483380632371, Int.negSucc 25738032478339, Int.ofNat 22281080928281, Int.negSucc 16147762134382, Int.ofNat 5895154662948, Int.ofNat 5448505429918, Int.negSucc 16962073216957,
    Int.ofNat 24164971948481, Int.negSucc 24405078377347, Int.ofNat 16487617322891, Int.negSucc 1128556341032, Int.negSucc 14270149862112, Int.ofNat 23883580602361, Int.negSucc 20113854428050, Int.ofNat 4557583726533,
    Int.ofNat 13090058460786, Int.negSucc 21769526992652, Int.ofNat 12671855918972, Int.ofNat 5438109054779, Int.negSucc 16804587543445, Int.ofNat 12331779434556, Int.ofNat 4205358483722, Int.negSucc 13417119003991,
    Int.ofNat 6249015111715, Int.ofNat 5375561961220, Int.negSucc 8735545082371, Int.ofNat 1305653770539, Int.ofNat 6705907927929, Int.negSucc 3711604241409, Int.negSucc 3906917807441, Int.ofNat 3448626973892,
    Int.ofNat 1820995162534, Int.negSucc 2380553587623, Int.negSucc 593903377275, Int.ofNat 1379009238867, Int.ofNat 9763634674, Int.negSucc 670209547951, Int.ofNat 176567631782, Int.ofNat 243127498600,
    Int.negSucc 161596262375, Int.negSucc 29017077261, Int.ofNat 74436494918, Int.negSucc 32725744071, Int.negSucc 6687052389, Int.ofNat 16089623863, Int.negSucc 6839800016, Int.ofNat 1051094556,
    Int.ofNat 455973983, Int.negSucc 1040776095, Int.ofNat 388632922, Int.negSucc 172894316, Int.ofNat 71150878, Int.negSucc 8212572, Int.ofNat 6798844, Int.ofNat 48544,
    Int.ofNat 322127, Int.ofNat 14728, Int.ofNat 331, Int.ofNat 2896, Int.negSucc 2639, Int.ofNat 513, Int.negSucc 427, Int.ofNat 37,
    Int.negSucc 28, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12203220200674, Int.negSucc 24997421049481, Int.ofNat 24491436932807, Int.negSucc 24996892566375, Int.ofNat 24122881256835, Int.negSucc 23738869451840, Int.ofNat 21485453670186, Int.negSucc 18914060843106,
    Int.ofNat 14094383800785, Int.negSucc 8250123348075, Int.ofNat 661137164502, Int.ofNat 7676987354931, Int.negSucc 15372655809850, Int.ofNat 21760166093083, Int.negSucc 23438203861835, Int.ofNat 21139801673798,
    Int.negSucc 12033865504564, Int.ofNat 123175707588, Int.ofNat 13053998281296, Int.negSucc 21426941569866, Int.ofNat 20635341659498, Int.negSucc 11099317594776, Int.negSucc 5387407373292, Int.ofNat 17487438893946,
    Int.negSucc 19166887543382, Int.ofNat 8015983576590, Int.ofNat 9158752532709, Int.negSucc 16789387577463, Int.ofNat 10773966399360, Int.ofNat 4205358483722, Int.negSucc 14116635424569, Int.ofNat 7601591049680,
    Int.ofNat 4942433019880, Int.negSucc 9543563746821, Int.ofNat 3621913908499, Int.ofNat 6010624904874, Int.negSucc 6539397625538, Int.negSucc 2295529644521, Int.ofNat 5580390871755, Int.ofNat 169226653162,
    Int.negSucc 3520115369466, Int.ofNat 634071550687, Int.ofNat 1780665085042, Int.negSucc 721497984478, Int.negSucc 693152825424, Int.ofNat 522660936106, Int.ofNat 147592757587, Int.negSucc 274623851109,
    Int.ofNat 52921272616, Int.ofNat 83837291681, Int.negSucc 65682683361, Int.ofNat 5039660980, Int.ofNat 18704700434, Int.negSucc 10966319219, Int.ofNat 3545934426, Int.ofNat 81478052,
    Int.negSucc 1368352739, Int.ofNat 533971399, Int.negSucc 294406410, Int.ofNat 112849855, Int.negSucc 16582662, Int.ofNat 12168902, Int.ofNat 36124, Int.ofNat 643945,
    Int.ofNat 24583, Int.ofNat 7903, Int.ofNat 4058, Int.negSucc 3789, Int.ofNat 900, Int.negSucc 769, Int.ofNat 78, Int.negSucc 60,
    Int.ofNat 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2339848698048, Int.ofNat 4656827383628, Int.negSucc 3245962777761, Int.ofNat 1823567223113, Int.ofNat 1102094777833, Int.negSucc 3860116361865, Int.ofNat 8152786379620, Int.negSucc 11739009311186,
    Int.ofNat 16431577847407, Int.negSucc 19294108155238, Int.ofNat 22043299630681, Int.negSucc 21447445365408, Int.ofNat 19060184710995, Int.negSucc 12717648533939, Int.ofNat 4119153102880, Int.ofNat 5846603497585,
    Int.negSucc 15241201738162, Int.ofNat 19867622421229, Int.negSucc 19429244806199, Int.ofNat 10841985835077, Int.ofNat 1221286100522, Int.negSucc 13291775158769, Int.ofNat 18868086238389, Int.negSucc 13415651277932,
    Int.ofNat 1250739314091, Int.ofNat 12221241098657, Int.negSucc 15949726181858, Int.ofNat 7232791128837, Int.ofNat 5689783236397, Int.negSucc 13417119003991, Int.ofNat 7601591049680, Int.ofNat 5027140780960,
    Int.negSucc 9824567510004, Int.ofNat 4175090041782, Int.ofNat 4988739022065, Int.negSucc 7404041830064, Int.negSucc 215887529900, Int.ofNat 6115251296936, Int.negSucc 1961057572426, Int.negSucc 3551762442432,
    Int.ofNat 2169628835677, Int.ofNat 1498066257139, Int.negSucc 1562167330965, Int.negSucc 346910233550, Int.ofNat 858053807799, Int.negSucc 109712492610, Int.negSucc 343400707706, Int.ofNat 182698891171,
    Int.ofNat 62441951869, Int.negSucc 101631744186, Int.ofNat 27157916497, Int.ofNat 16913893455, Int.negSucc 15921271735, Int.ofNat 7509190273, Int.negSucc 702134865, Int.negSucc 1629425715,
    Int.ofNat 698381133, Int.negSucc 475541185, Int.ofNat 170811434, Int.negSucc 31628004, Int.ofNat 20810401, Int.negSucc 39398, Int.ofNat 1222253, Int.ofNat 43048,
    Int.ofNat 23982, Int.ofNat 5255, Int.negSucc 4983, Int.ofNat 1482, Int.negSucc 1307, Int.ofNat 156, Int.negSucc 123, Int.ofNat 5,
    Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r3_e0_p4 : List (List Int) := [
  [
    Int.negSucc 9552553819729, Int.ofNat 19448352118908, Int.negSucc 19424095555178, Int.ofNat 19933035508106, Int.negSucc 19925666526751, Int.ofNat 19975418479236, Int.negSucc 19222159901301, Int.ofNat 17749158514235,
    Int.negSucc 15181624219916, Int.ofNat 11079140572090, Int.negSucc 6014208187026, Int.negSucc 729972873272, Int.ofNat 7179319338111, Int.negSucc 13868447741652, Int.ofNat 17668354207968, Int.negSucc 18871598331025,
    Int.ofNat 15131858659996, Int.negSucc 7513844004713, Int.negSucc 2490153617076, Int.ofNat 12266029909521, Int.negSucc 16771987880963, Int.ofNat 14950720703980, Int.negSucc 5561960086658, Int.negSucc 6257680873585,
    Int.ofNat 13947431776379, Int.negSucc 13312593638388, Int.ofNat 3210985261000, Int.ofNat 8055975087941, Int.negSucc 12088434104842, Int.ofNat 6249015111715, Int.ofNat 4942433019880, Int.negSucc 9824567510004,
    Int.ofNat 4117008866302, Int.ofNat 4371966631790, Int.negSucc 6935529857007, Int.ofNat 1400812815990, Int.ofNat 5102215900490, Int.negSucc 3757699139611, Int.negSucc 2305857178781, Int.ofNat 3452592772425,
    Int.ofNat 393501872701, Int.negSucc 2187530428969, Int.ofNat 418896722866, Int.ofNat 1023312603934, Int.negSucc 526036235216, Int.negSucc 305007730131, Int.ofNat 344652603179, Int.negSucc 6940394793,
    Int.negSucc 130708929386, Int.ofNat 61514738691, Int.ofNat 7815611976, Int.negSucc 21145727945, Int.ofNat 13098050460, Int.negSucc 2064559917, Int.negSucc 1700308086, Int.ofNat 870859797,
    Int.negSucc 729595231, Int.ofNat 247047527, Int.negSucc 57142468, Int.ofNat 34035753, Int.negSucc 261883, Int.ofNat 2214269, Int.ofNat 77348, Int.ofNat 54320,
    Int.ofNat 6277, Int.negSucc 5911, Int.ofNat 2286, Int.negSucc 2088, Int.ofNat 296, Int.negSucc 237, Int.ofNat 11, Int.negSucc 8,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2751878920734, Int.negSucc 5550785919399, Int.ofNat 4508971449398, Int.negSucc 3526523140332, Int.ofNat 1441158546872, Int.ofNat 642326041014, Int.negSucc 3720600100382, Int.ofNat 6732010946575,
    Int.negSucc 10248493921174, Int.ofNat 13301148850590, Int.negSucc 15745863394479, Int.ofNat 16933725616813, Int.negSucc 15975748271352, Int.ofNat 13101514222631, Int.negSucc 7316619672827, Int.ofNat 435412995245,
    Int.ofNat 7474306914460, Int.negSucc 13303224217967, Int.ofNat 15734975485774, Int.negSucc 13211629767257, Int.ofNat 5516791371656, Int.ofNat 3790171956362, Int.negSucc 11980497874433, Int.ofNat 13727850444555,
    Int.negSucc 8155811038978, Int.negSucc 1521410441027, Int.ofNat 10350050712085, Int.negSucc 10899854045494, Int.ofNat 3624686120710, Int.ofNat 5375561961220, Int.negSucc 9543563746821, Int.ofNat 4175090041782,
    Int.ofNat 4371966631790, Int.negSucc 6542523265670, Int.ofNat 2192358960135, Int.ofNat 3601897148219, Int.negSucc 4801231490435, Int.negSucc 291730825677, Int.ofNat 4110767195604, Int.negSucc 1336903733522,
    Int.negSucc 2342469725438, Int.ofNat 1517886628000, Int.ofNat 884189265533, Int.negSucc 1050116155844, Int.negSucc 107997344247, Int.ofNat 509444014693, Int.negSucc 136049517905, Int.negSucc 140951513978,
    Int.ofNat 108078707525, Int.negSucc 11166737582, Int.negSucc 25744782149, Int.ofNat 20228364661, Int.negSucc 4179014487, Int.negSucc 1425667717, Int.ofNat 1037373113, Int.negSucc 1064647327,
    Int.ofNat 341916979, Int.negSucc 98023845, Int.ofNat 53287696, Int.negSucc 777517, Int.ofNat 3838943, Int.ofNat 138558, Int.ofNat 107441, Int.ofNat 6949,
    Int.negSucc 6133, Int.ofNat 3290, Int.negSucc 3129, Int.ofNat 532, Int.negSucc 436, Int.ofNat 24, Int.negSucc 18, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6856992422230, Int.negSucc 13379598819403, Int.ofNat 13976240299425, Int.negSucc 13812906419672, Int.ofNat 14467339219363, Int.negSucc 14092188592649, Int.ofNat 14271107079286, Int.negSucc 13025198069496,
    Int.ofNat 11916069634143, Int.negSucc 9077880830028, Int.ofNat 5973295141507, Int.negSucc 1419627503891, Int.negSucc 3359261995888, Int.ofNat 8112417162294, Int.negSucc 12187455828012, Int.ofNat 13668440161008,
    Int.negSucc 13204080592254, Int.ofNat 8521571457248, Int.negSucc 2322230457442, Int.negSucc 5481342499209, Int.ofNat 11280984963008, Int.negSucc 12545019539875, Int.ofNat 9344557645631, Int.negSucc 770086718367,
    Int.negSucc 7020301941297, Int.ofNat 11115143873016, Int.negSucc 8692423929284, Int.negSucc 163914968183, Int.ofNat 7093306188785, Int.negSucc 8735545082371, Int.ofNat 3621913908499, Int.ofNat 4988739022065,
    Int.negSucc 6935529857007, Int.ofNat 2192358960135, Int.ofNat 2910525250591, Int.negSucc 5193143894548, Int.ofNat 1533056924418, Int.ofNat 4190840229018, Int.negSucc 3213507335595, Int.negSucc 2007838468456,
    Int.ofNat 2748703920957, Int.ofNat 409536563763, Int.negSucc 1598819750154, Int.ofNat 261867066195, Int.ofNat 643633892687, Int.negSucc 325579324147, Int.negSucc 121935493476, Int.ofNat 164468784765,
    Int.negSucc 41481895613, Int.negSucc 28611284967, Int.ofNat 28536379457, Int.negSucc 7191407693, Int.negSucc 643931625, Int.ofNat 1183379532, Int.negSucc 1479684514, Int.ofNat 453586116,
    Int.negSucc 159977822, Int.ofNat 79946364, Int.negSucc 1812661, Int.ofNat 6377976, Int.ofNat 241958, Int.ofNat 195587, Int.ofNat 7298, Int.negSucc 5170,
    Int.ofNat 4390, Int.negSucc 4386, Int.ofNat 907, Int.negSucc 761, Int.ofNat 49, Int.negSucc 37, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1740241425100, Int.ofNat 3365899549417, Int.negSucc 2857257755174, Int.ofNat 2039264618961, Int.negSucc 932739923425, Int.negSucc 692052511505, Int.ofNat 2325679530814, Int.negSucc 4706742358404,
    Int.ofNat 6527604346566, Int.negSucc 9149332566034, Int.ofNat 10292197914386, Int.negSucc 11912360080594, Int.ofNat 11031711616174, Int.negSucc 9987608107539, Int.ofNat 6176579038333, Int.negSucc 1868936470369,
    Int.negSucc 3462789081028, Int.ofNat 8460476051657, Int.negSucc 10714973098647, Int.ofNat 11130966248286, Int.negSucc 6491459597475, Int.ofNat 655003918703, Int.ofNat 6217125576987, Int.negSucc 10463681118731,
    Int.ofNat 8681598965481, Int.negSucc 3795496344690, Int.negSucc 4399487772560, Int.ofNat 8978472769853, Int.negSucc 6783721875089, Int.ofNat 1305653770539, Int.ofNat 6010624904874, Int.negSucc 7404041830064,
    Int.ofNat 1400812815990, Int.ofNat 3601897148219, Int.negSucc 5193143894548, Int.ofNat 2263785059937, Int.ofNat 4061420181822, Int.negSucc 4653438524067, Int.negSucc 1435419007400, Int.ofNat 3860921464497,
    Int.negSucc 287700948051, Int.negSucc 2087376904141, Int.ofNat 764647291311, Int.ofNat 722986724541, Int.negSucc 561933191330, Int.negSucc 68986188186, Int.ofNat 226159953898, Int.negSucc 82751038928,
    Int.negSucc 28686341868, Int.ofNat 37417371650, Int.negSucc 11179265603, Int.ofNat 774823939, Int.ofNat 1296807928, Int.negSucc 1961811080, Int.ofNat 577873555, Int.negSucc 248828645,
    Int.ofNat 115064272, Int.negSucc 3679714, Int.ofNat 10161400, Int.ofNat 406500, Int.ofNat 335589, Int.ofNat 7764, Int.negSucc 2652, Int.ofNat 5380,
    Int.negSucc 5716, Int.ofNat 1468, Int.negSucc 1262, Int.ofNat 96, Int.negSucc 74, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4558455347939, Int.ofNat 8433279506565, Int.negSucc 9239870983563, Int.ofNat 8639801617399, Int.negSucc 9431685672217, Int.ofNat 8716747587029, Int.negSucc 9147917027624, Int.ofNat 7984426009264,
    Int.negSucc 7520262524238, Int.ofNat 5562205267048, Int.negSucc 3697301159452, Int.ofNat 933370638159, Int.ofNat 2254597925521, Int.negSucc 4959093624198, Int.ofNat 8109223264913, Int.negSucc 8823418784171,
    Int.ofNat 9391509299678, Int.negSucc 6409395637848, Int.ofNat 2870389369337, Int.ofNat 2298813950318, Int.negSucc 7051949113760, Int.ofNat 8635955750895, Int.negSucc 8344259459378, Int.ofNat 2980198872819,
    Int.ofNat 2704134187511, Int.negSucc 7198377560243, Int.ofNat 8503303724909, Int.negSucc 3254588804794, Int.negSucc 2497717560357, Int.ofNat 6705907927929, Int.negSucc 6539397625538, Int.negSucc 215887529900,
    Int.ofNat 5102215900490, Int.negSucc 4801231490435, Int.ofNat 1533056924418, Int.ofNat 4061420181822, Int.negSucc 5192021560031, Int.negSucc 1008872517543, Int.ofNat 4628666338083, Int.negSucc 977835081861,
    Int.negSucc 2456057151601, Int.ofNat 1307882621756, Int.ofNat 743149940415, Int.negSucc 817907745257, Int.ofNat 13655439380, Int.ofNat 287382011031, Int.negSucc 132408749476, Int.negSucc 25310371657,
    Int.ofNat 46140903767, Int.negSucc 16106230492, Int.ofNat 2886596059, Int.ofNat 1370603554, Int.negSucc 2485897504, Int.ofNat 708611550, Int.negSucc 369418121, Int.ofNat 159071118,
    Int.negSucc 6759740, Int.ofNat 15532320, Int.ofNat 653157, Int.ofNat 549105, Int.ofNat 9362, Int.ofNat 1514, Int.ofNat 5952, Int.negSucc 6873,
    Int.ofNat 2251, Int.negSucc 1987, Int.ofNat 180, Int.negSucc 140, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 610294740709, Int.negSucc 1060670807219, Int.ofNat 860140239835, Int.negSucc 262511644884, Int.negSucc 240226196752, Int.ofNat 1351081729563, Int.negSucc 2068249935776, Int.ofNat 3664052230435,
    Int.negSucc 4372388993403, Int.ofNat 6142512893112, Int.negSucc 6371606749613, Int.ofNat 7566582379319, Int.negSucc 6645681170899, Int.ofNat 6225200524622, Int.negSucc 3760257087311, Int.ofNat 1208550013066,
    Int.ofNat 1968762998198, Int.negSucc 5348954389065, Int.ofNat 6701446077685, Int.negSucc 7669254035477, Int.ofNat 4915395643564, Int.negSucc 1560385245211, Int.negSucc 3037749314409, Int.ofNat 6829456763357,
    Int.negSucc 6586265684112, Int.ofNat 4555307789161, Int.ofNat 1061142811906, Int.negSucc 5689555610501, Int.ofNat 6022631066984, Int.negSucc 3711604241409, Int.negSucc 2295529644521, Int.ofNat 6115251296936,
    Int.negSucc 3757699139611, Int.negSucc 291730825677, Int.ofNat 4190840229018, Int.negSucc 4653438524067, Int.negSucc 1008872517543, Int.ofNat 4901825376800, Int.negSucc 1406015120965, Int.negSucc 2678823295211,
    Int.ofNat 1769444985204, Int.ofNat 721682981531, Int.negSucc 1057458737557, Int.ofNat 112247142280, Int.ofNat 342394791087, Int.negSucc 185837539272, Int.negSucc 18555823857, Int.ofNat 54010397598,
    Int.negSucc 21783235994, Int.ofNat 5638696599, Int.ofNat 1404054910, Int.negSucc 3017524458, Int.ofNat 838505772, Int.negSucc 524202443, Int.ofNat 211513267, Int.negSucc 11452250,
    Int.ofNat 22789330, Int.ofNat 1002116, Int.ofNat 861474, Int.ofNat 13676, Int.ofNat 7034, Int.ofNat 5751, Int.negSucc 7522, Int.ofNat 3265,
    Int.negSucc 2968, Int.ofNat 321, Int.negSucc 255, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2752124318253, Int.negSucc 4903342432043, Int.ofNat 5526073519631, Int.negSucc 4931384433842, Int.ofNat 5494053041430, Int.negSucc 4810628081751, Int.ofNat 5115401061088, Int.negSucc 4194594723908,
    Int.ofNat 3942618040639, Int.negSucc 2656801064035, Int.ofNat 1571755939513, Int.ofNat 11483948379, Int.negSucc 1881329459792, Int.ofNat 3253267229090, Int.negSucc 5149067372771, Int.ofNat 5308164093419,
    Int.negSucc 5772719630250, Int.ofNat 3891149888095, Int.negSucc 1899115459400, Int.negSucc 1179284263497, Int.ofNat 4249458148231, Int.negSucc 5376728222677, Int.ofNat 5765929373214, Int.negSucc 2728283982789,
    Int.negSucc 801845481039, Int.ofNat 4119787013864, Int.negSucc 6075924959226, Int.ofNat 3544487692905, Int.ofNat 116003891656, Int.negSucc 3906917807441, Int.ofNat 5580390871755, Int.negSucc 1961057572426,
    Int.negSucc 2305857178781, Int.ofNat 4110767195604, Int.negSucc 3213507335595, Int.negSucc 1435419007400, Int.ofNat 4628666338083, Int.negSucc 1406015120965, Int.negSucc 2752491579402, Int.ofNat 2034780916299,
    Int.ofNat 689411154385, Int.negSucc 1243225615858, Int.ofNat 206265986789, Int.ofNat 386617384041, Int.negSucc 237006679197, Int.negSucc 9399605700, Int.ofNat 60512417137, Int.negSucc 27851100361,
    Int.ofNat 8854384247, Int.ofNat 1402540190, Int.negSucc 3519007523, Int.ofNat 960303198, Int.negSucc 711802993, Int.ofNat 270899801, Int.negSucc 18089285, Int.ofNat 32111378,
    Int.ofNat 1469037, Int.ofNat 1298448, Int.ofNat 22601, Int.ofNat 13270, Int.ofNat 4475, Int.negSucc 7315, Int.ofNat 4468, Int.negSucc 4198,
    Int.ofNat 549, Int.negSucc 443, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 66772307519, Int.negSucc 231325248445, Int.ofNat 327342205654, Int.negSucc 668104368769, Int.ofNat 906959148116, Int.negSucc 1526673321035, Int.ofNat 1833294663890, Int.negSucc 2702484166289,
    Int.ofNat 2932130890997, Int.negSucc 3867793756085, Int.ofNat 3767876297560, Int.negSucc 4362258091011, Int.ofNat 3619965884685, Int.negSucc 3326648759469, Int.ofNat 1817320115868, Int.negSucc 371369039214,
    Int.negSucc 1396645739447, Int.ofNat 3309690228130, Int.negSucc 4002803797898, Int.ofNat 4627893179785, Int.negSucc 3059747878878, Int.ofNat 1183705542853, Int.ofNat 1536836190852, Int.negSucc 4021649517585,
    Int.ofNat 4256513393921, Int.negSucc 3461293017682, Int.ofNat 220320727428, Int.ofNat 3025010920371, Int.negSucc 4089990683485, Int.ofNat 3448626973892, Int.ofNat 169226653162, Int.negSucc 3551762442432,
    Int.ofNat 3452592772425, Int.negSucc 1336903733522, Int.negSucc 2007838468456, Int.ofNat 3860921464497, Int.negSucc 977835081861, Int.negSucc 2678823295211, Int.ofNat 2034780916299, Int.ofNat 674825522325,
    Int.negSucc 1344661220345, Int.ofNat 273889899368, Int.ofNat 417161119494, Int.negSucc 279482190451, Int.ofNat 380118128, Int.ofNat 65400808743, Int.negSucc 33798362924, Int.ofNat 12244328453,
    Int.ofNat 1375896108, Int.negSucc 3956994978, Int.ofNat 1067954796, Int.negSucc 925881867, Int.ofNat 334710981, Int.negSucc 26822803, Int.ofNat 43476970, Int.ofNat 2060773,
    Int.ofNat 1880556, Int.ofNat 37825, Int.ofNat 19461, Int.ofNat 2002, Int.negSucc 6003, Int.ofNat 5747, Int.negSucc 5612, Int.ofNat 901,
    Int.negSucc 738, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 1506378880266, Int.ofNat 2654763601940, Int.negSucc 2991119326678, Int.ofNat 2603635818166, Int.negSucc 2876994243163, Int.ofNat 2414788941281, Int.negSucc 2527369433066, Int.ofNat 1927492827116,
    Int.negSucc 1738266209614, Int.ofNat 964762364404, Int.negSucc 356654966696, Int.negSucc 512925697266, Int.ofNat 1484400867718, Int.negSucc 2154670077363, Int.ofNat 3083497562222, Int.negSucc 3048147130400,
    Int.ofNat 3199862333903, Int.negSucc 2087683304822, Int.ofNat 956990935851, Int.ofNat 756462096595, Int.negSucc 2466707743785, Int.ofNat 3159785049680, Int.negSucc 3461745506653, Int.ofNat 1883342578937,
    Int.ofNat 108733831301, Int.negSucc 2176673545865, Int.ofNat 3653530947854, Int.negSucc 2681517678414, Int.ofNat 706040537632, Int.ofNat 1820995162534, Int.negSucc 3520115369466, Int.ofNat 2169628835677,
    Int.ofNat 393501872701, Int.negSucc 2342469725438, Int.ofNat 2748703920957, Int.negSucc 287700948051, Int.negSucc 2456057151601, Int.ofNat 1769444985204, Int.ofNat 689411154385, Int.negSucc 1344661220345,
    Int.ofNat 298498922003, Int.ofNat 432654170818, Int.negSucc 307579525187, Int.ofNat 8606708383, Int.ofNat 68685070089, Int.negSucc 39020955946, Int.ofNat 15444966456, Int.ofNat 1336050751,
    Int.negSucc 4309191040, Int.ofNat 1157444044, Int.negSucc 1154739297, Int.ofNat 399587340, Int.negSucc 37508695, Int.ofNat 56595528, Int.ofNat 2771075, Int.ofNat 2615740,
    Int.ofNat 60199, Int.ofNat 25067, Int.negSucc 1486, Int.negSucc 3561, Int.ofNat 6909, Int.negSucc 7065, Int.ofNat 1420, Int.negSucc 1182,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 298498760141, Int.ofNat 634212105718, Int.negSucc 695213469818, Int.ofNat 853563411435, Int.negSucc 981509620736, Int.ofNat 1270325159741, Int.negSucc 1415346097208, Int.ofNat 1806677110574,
    Int.negSucc 1881521422566, Int.ofNat 2272700656885, Int.negSucc 2142875949120, Int.ofNat 2332490397771, Int.negSucc 1852515382303, Int.ofNat 1593648762080, Int.negSucc 735471464238, Int.negSucc 61062981397,
    Int.ofNat 1004513824497, Int.negSucc 1967654237875, Int.ofNat 2317519316364, Int.negSucc 2579893514187, Int.ofNat 1746898027290, Int.negSucc 711604481657, Int.negSucc 783968301408, Int.ofNat 2187879765815,
    Int.negSucc 2510180147416, Int.ofNat 2210382368801, Int.negSucc 556362553415, Int.negSucc 1341641539216, Int.ofNat 2342170517870, Int.negSucc 2380553587623, Int.ofNat 634071550687, Int.ofNat 1498066257139,
    Int.negSucc 2187530428969, Int.ofNat 1517886628000, Int.ofNat 409536563763, Int.negSucc 2087376904141, Int.ofNat 1307882621756, Int.ofNat 721682981531, Int.negSucc 1243225615858, Int.ofNat 273889899368,
    Int.ofNat 432654170818, Int.negSucc 317406146670, Int.ofNat 13306393365, Int.ofNat 70531386549, Int.negSucc 42917758535, Int.ofNat 18076272181, Int.ofNat 1294686378, Int.negSucc 4567720480,
    Int.ofNat 1227057186, Int.negSucc 1381932330, Int.ofNat 461669433, Int.negSucc 49622571, Int.ofNat 70871126, Int.ofNat 3577023, Int.ofNat 3491941, Int.ofNat 89226,
    Int.ofNat 30075, Int.negSucc 5462, Int.negSucc 282, Int.ofNat 7694, Int.negSucc 8338, Int.ofNat 2147, Int.negSucc 1816, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 767391988098, Int.negSucc 1372090329027, Int.ofNat 1505582440516, Int.negSucc 1309078244377, Int.ofNat 1394813676973, Int.negSucc 1142670165789, Int.ofNat 1137702230958, Int.negSucc 802962649981,
    Int.ofNat 650104465228, Int.negSucc 225852701007, Int.negSucc 111517029062, Int.ofNat 569327324505, Int.negSucc 1039974720891, Int.ofNat 1368314587304, Int.negSucc 1762443972249, Int.ofNat 1707812658810,
    Int.negSucc 1685777760820, Int.ofNat 1078976999091, Int.negSucc 437554082414, Int.negSucc 474878579826, Int.ofNat 1363284772900, Int.negSucc 1781430163492, Int.ofNat 1941838772728, Int.negSucc 1193817668294,
    Int.ofNat 147175778069, Int.ofNat 1027587308294, Int.negSucc 1947737522481, Int.ofNat 1719958466871, Int.negSucc 815223533249, Int.negSucc 593903377275, Int.ofNat 1780665085042, Int.negSucc 1562167330965,
    Int.ofNat 418896722866, Int.ofNat 884189265533, Int.negSucc 1598819750154, Int.ofNat 764647291311, Int.ofNat 743149940415, Int.negSucc 1057458737557, Int.ofNat 206265986789, Int.ofNat 417161119494,
    Int.negSucc 307579525187, Int.ofNat 13306393365, Int.ofNat 71121400099, Int.negSucc 45002366685, Int.ofNat 19806440791, Int.ofNat 1261493863, Int.negSucc 4737722654, Int.ofNat 1277055073,
    Int.negSucc 1587996996, Int.ofNat 517017557, Int.negSucc 62245295, Int.ofNat 85416152, Int.ofNat 4437139, Int.ofNat 4472008, Int.ofNat 122933, Int.ofNat 35076,
    Int.negSucc 9127, Int.ofNat 3230, Int.ofNat 7814, Int.negSucc 9160, Int.ofNat 3119, Int.negSucc 2681, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 289772051759, Int.negSucc 592252392855, Int.ofNat 628040307816, Int.negSucc 697199278177, Int.ofNat 765775204439, Int.negSucc 889410986782, Int.ofNat 962606513448, Int.negSucc 1118909483808,
    Int.ofNat 1148305809545, Int.negSucc 1281532983135, Int.ofNat 1196880158035, Int.negSucc 1212529880123, Int.ofNat 943940037493, Int.negSucc 740482665381, Int.ofNat 283022750279, Int.ofNat 153602410603,
    Int.negSucc 646179782266, Int.ofNat 1116192497009, Int.negSucc 1308143701110, Int.ofNat 1400908165982, Int.negSucc 996860298409, Int.ofNat 445503517998, Int.ofNat 337837371243, Int.negSucc 1089330920082,
    Int.ofNat 1377278561614, Int.negSucc 1309071976124, Int.ofNat 562083164285, Int.ofNat 420046888478, Int.negSucc 1128622248351, Int.ofNat 1379009238867, Int.negSucc 721497984478, Int.negSucc 346910233550,
    Int.ofNat 1023312603934, Int.negSucc 1050116155844, Int.ofNat 261867066195, Int.ofNat 722986724541, Int.negSucc 817907745257, Int.ofNat 112247142280, Int.ofNat 386617384041, Int.negSucc 279482190451,
    Int.ofNat 8606708383, Int.ofNat 70531386549, Int.negSucc 45002366685, Int.ofNat 20409798388, Int.ofNat 1243199261, Int.negSucc 4831613701, Int.ofNat 1308894439, Int.negSucc 1753072019,
    Int.ofNat 562024359, Int.negSucc 74145158, Int.ofNat 99124253, Int.ofNat 5292374, Int.ofNat 5493163, Int.ofNat 158219, Int.ofNat 40994, Int.negSucc 11619,
    Int.ofNat 6191, Int.ofNat 7020, Int.negSucc 9255, Int.ofNat 4352, Int.negSucc 3803, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 386830338261, Int.ofNat 713246455729, Int.negSucc 750775593909, Int.ofNat 665121940564, Int.negSucc 671462190523, Int.ofNat 550079091682, Int.negSucc 507036997725, Int.ofNat 337761597472,
    Int.negSucc 223996843657, Int.ofNat 6224741778, Int.ofNat 185196313887, Int.negSucc 419438601248, Int.ofNat 651527798603, Int.negSucc 817796439635, Int.ofNat 983674475418, Int.negSucc 955901267821,
    Int.ofNat 901183096394, Int.negSucc 595402325042, Int.ofNat 242600015688, Int.ofNat 229604910496, Int.negSucc 690835220266, Int.ofNat 951522207701, Int.negSucc 1058064901702, Int.ofNat 749485426747,
    Int.negSucc 246526947338, Int.negSucc 374548775111, Int.ofNat 911959061284, Int.negSucc 972646449550, Int.ofNat 657468647706, Int.ofNat 9763634674, Int.negSucc 693152825424, Int.ofNat 858053807799,
    Int.negSucc 526036235216, Int.negSucc 107997344247, Int.ofNat 643633892687, Int.negSucc 561933191330, Int.ofNat 13655439380, Int.ofNat 342394791087, Int.negSucc 237006679197, Int.ofNat 380118128,
    Int.ofNat 68685070089, Int.negSucc 42917758535, Int.ofNat 19806440791, Int.ofNat 1243199261, Int.negSucc 4861302842, Int.ofNat 1324269255, Int.negSucc 1859955429, Int.ofNat 593748404,
    Int.negSucc 83958349, Int.ofNat 110799096, Int.ofNat 6070982, Int.ofNat 6472292, Int.ofNat 191587, Int.ofNat 48550, Int.negSucc 12308, Int.ofNat 7866,
    Int.ofNat 5185, Int.negSucc 8422, Int.ofNat 5836, Int.negSucc 5187, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 202991001876, Int.ofNat 414691242139, Int.negSucc 430699025831, Int.ofNat 466063971490, Int.negSucc 499696133254, Int.ofNat 557530709835, Int.negSucc 594388444093, Int.ofNat 660200056051,
    Int.negSucc 675146896770, Int.ofNat 718966898194, Int.negSucc 676038551283, Int.ofNat 652796058738, Int.negSucc 516705369924, Int.ofNat 383706086917, Int.negSucc 151020995447, Int.negSucc 88372301199,
    Int.ofNat 345192310375, Int.negSucc 588375476584, Int.ofNat 708540652428, Int.negSucc 760731327807, Int.ofNat 591357755440, Int.negSucc 323930100248, Int.negSucc 66236190662, Int.ofNat 463176470874,
    Int.negSucc 683450808460, Int.ofNat 729863399051, Int.negSucc 450082130918, Int.ofNat 5321770055, Int.ofNat 415165026858, Int.negSucc 670209547951, Int.ofNat 522660936106, Int.negSucc 109712492610,
    Int.negSucc 305007730131, Int.ofNat 509444014693, Int.negSucc 325579324147, Int.negSucc 68986188186, Int.ofNat 287382011031, Int.negSucc 185837539272, Int.negSucc 9399605700, Int.ofNat 65400808743,
    Int.negSucc 39020955946, Int.ofNat 18076272181, Int.ofNat 1261493863, Int.negSucc 4831613701, Int.ofNat 1324269255, Int.negSucc 1896962898, Int.ofNat 610135364, Int.negSucc 90436455,
    Int.ofNat 119320827, Int.ofNat 6697507, Int.ofNat 7316665, Int.ofNat 219955, Int.ofNat 57689, Int.negSucc 11053, Int.ofNat 7845, Int.ofNat 2375,
    Int.negSucc 6607, Int.ofNat 7522, Int.negSucc 6801, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 209626309392, Int.negSucc 399019537818, Int.ofNat 405110816482, Int.negSucc 369834670772, Int.ofNat 357538615856, Int.negSucc 302151705866, Int.ofNat 262983098891, Int.negSucc 181399884022,
    Int.ofNat 106566643398, Int.ofNat 1766469210, Int.negSucc 112572463663, Int.ofNat 232378958856, Int.negSucc 357559595726, Int.ofNat 448034087400, Int.negSucc 533720343529, Int.ofNat 532738649648,
    Int.negSucc 505075834375, Int.ofNat 366402109804, Int.negSucc 188289612368, Int.negSucc 47933529738, Int.ofNat 291967541740, Int.negSucc 457607676807, Int.ofNat 551925811958, Int.negSucc 458108390682,
    Int.ofNat 253511042993, Int.ofNat 45514844464, Int.negSucc 342055296593, Int.ofNat 469432146745, Int.negSucc 428206684803, Int.ofNat 176567631782, Int.ofNat 147592757587, Int.negSucc 343400707706,
    Int.ofNat 344652603179, Int.negSucc 136049517905, Int.negSucc 121935493476, Int.ofNat 226159953898, Int.negSucc 132408749476, Int.negSucc 18555823857, Int.ofNat 60512417137, Int.negSucc 33798362924,
    Int.ofNat 15444966456, Int.ofNat 1294686378, Int.negSucc 4737722654, Int.ofNat 1308894439, Int.negSucc 1859955429, Int.ofNat 610135364, Int.negSucc 92701300, Int.ofNat 123819592,
    Int.ofNat 7104740, Int.ofNat 7938132, Int.ofNat 241185, Int.ofNat 67313, Int.negSucc 8323, Int.ofNat 6229, Int.negSucc 1117, Int.negSucc 3957,
    Int.ofNat 9321, Int.negSucc 8575, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 113462552300, Int.negSucc 235831663758, Int.ofNat 240552916221, Int.negSucc 263376438107, Int.ofNat 278657963160, Int.negSucc 312380046246, Int.ofNat 331375523379, Int.negSucc 367679508615,
    Int.ofNat 378059634321, Int.negSucc 401077426787, Int.ofNat 384778901083, Int.negSucc 371695584434, Int.ofNat 309972622827, Int.negSucc 239631943772, Int.ofNat 127293994798, Int.negSucc 529139791,
    Int.negSucc 133025241676, Int.ofNat 268810771199, Int.negSucc 350317093069, Int.ofNat 401996518982, Int.negSucc 350892782817, Int.ofNat 245502301181, Int.negSucc 67283137856, Int.negSucc 133653067055,
    Int.ofNat 281827058903, Int.negSucc 365978665787, Int.ofNat 299925403886, Int.negSucc 141454669118, Int.negSucc 65969533437, Int.ofNat 243127498600, Int.negSucc 274623851109, Int.ofNat 182698891171,
    Int.negSucc 6940394793, Int.negSucc 140951513978, Int.ofNat 164468784765, Int.negSucc 82751038928, Int.negSucc 25310371657, Int.ofNat 54010397598, Int.negSucc 27851100361, Int.ofNat 12244328453,
    Int.ofNat 1336050751, Int.negSucc 4567720480, Int.ofNat 1277055073, Int.negSucc 1753072019, Int.ofNat 593748404, Int.negSucc 90436455, Int.ofNat 123819592, Int.ofNat 7246052,
    Int.ofNat 8267761, Int.ofNat 254170, Int.ofNat 75512, Int.negSucc 5092, Int.ofNat 3653, Int.negSucc 4799, Int.negSucc 833, Int.ofNat 11106,
    Int.negSucc 10399, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 124631429534, Int.ofNat 241487608341, Int.negSucc 242191380712, Int.ofNat 227144397943, Int.negSucc 218253779777, Int.ofNat 193393360192, Int.negSucc 170196022999, Int.ofNat 132050575153,
    Int.negSucc 89646125862, Int.ofNat 36855973414, Int.ofNat 25522195398, Int.negSucc 87247866418, Int.ofNat 159689663534, Int.negSucc 212419413937, Int.ofNat 268981926976, Int.negSucc 282928291305,
    Int.ofNat 286110154160, Int.negSucc 234345949927, Int.ofNat 159473173509, Int.negSucc 49357604378, Int.negSucc 75793870092, Int.ofNat 177137719057, Int.negSucc 258087929274, Int.ofNat 255290707045,
    Int.negSucc 201459921190, Int.ofNat 79539733032, Int.ofNat 63815005078, Int.negSucc 167496077486, Int.ofNat 217341953865, Int.negSucc 161596262375, Int.ofNat 52921272616, Int.ofNat 62441951869,
    Int.negSucc 130708929386, Int.ofNat 108078707525, Int.negSucc 41481895613, Int.negSucc 28686341868, Int.ofNat 46140903767, Int.negSucc 21783235994, Int.ofNat 8854384247, Int.ofNat 1375896108,
    Int.negSucc 4309191040, Int.ofNat 1227057186, Int.negSucc 1587996996, Int.ofNat 562024359, Int.negSucc 83958349, Int.ofNat 119320827, Int.ofNat 7104740, Int.ofNat 8267761,
    Int.ofNat 258521, Int.ofNat 80261, Int.negSucc 2521, Int.ofNat 1090, Int.negSucc 8058, Int.ofNat 2250, Int.ofNat 12726, Int.negSucc 12133,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 47865666179, Int.ofNat 103599297351, Int.negSucc 103684133324, Int.ofNat 119625176844, Int.negSucc 126354489850, Int.ofNat 148974418822, Int.negSucc 159366756931, Int.ofNat 184662643180,
    Int.negSucc 193107976112, Int.ofNat 213153619935, Int.negSucc 210919530117, Int.ofNat 213762458342, Int.negSucc 190713567248, Int.ofNat 163908721244, Int.negSucc 114450727606, Int.ofNat 54281187196,
    Int.ofNat 12721782456, Int.negSucc 88752468284, Int.ofNat 142985161730, Int.negSucc 192362328012, Int.ofNat 192695993427, Int.negSucc 171169834093, Int.ofNat 103232472299, Int.negSucc 15472876271,
    Int.negSucc 69674889122, Int.ofNat 143349192650, Int.negSucc 156140707840, Int.ofNat 131482128725, Int.negSucc 55855564675, Int.negSucc 29017077261, Int.ofNat 83837291681, Int.negSucc 101631744186,
    Int.ofNat 61514738691, Int.negSucc 11166737582, Int.negSucc 28611284967, Int.ofNat 37417371650, Int.negSucc 16106230492, Int.ofNat 5638696599, Int.ofNat 1402540190, Int.negSucc 3956994978,
    Int.ofNat 1157444044, Int.negSucc 1381932330, Int.ofNat 517017557, Int.negSucc 74145158, Int.ofNat 110799096, Int.ofNat 6697507, Int.ofNat 7938132, Int.ofNat 254170,
    Int.ofNat 80261, Int.negSucc 1545, Int.negSucc 491, Int.negSucc 10303, Int.ofNat 4724, Int.ofNat 14025, Int.negSucc 13618, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 76494999998, Int.negSucc 148199638932, Int.ofNat 150442666865, Int.negSucc 143138091980, Int.ofNat 141274434450, Int.negSucc 130126857205, Int.ofNat 121257809256, Int.negSucc 104137959107,
    Int.ofNat 84861106760, Int.negSucc 60118042838, Int.ofNat 28505503594, Int.ofNat 2760513635, Int.negSucc 43879762947, Int.ofNat 75032827787, Int.negSucc 114714442193, Int.ofNat 132501908235,
    Int.negSucc 151930415749, Int.ofNat 141119084448, Int.negSucc 122575889083, Int.ofNat 78844014208, Int.negSucc 23872259990, Int.negSucc 31610496906, Int.ofNat 88691658600, Int.negSucc 113077149898,
    Int.ofNat 122801802857, Int.negSucc 89933271654, Int.ofNat 41450153836, Int.ofNat 14502886035, Int.negSucc 63531656611, Int.ofNat 74436494918, Int.negSucc 65682683361, Int.ofNat 27157916497,
    Int.ofNat 7815611976, Int.negSucc 25744782149, Int.ofNat 28536379457, Int.negSucc 11179265603, Int.ofNat 2886596059, Int.ofNat 1404054910, Int.negSucc 3519007523, Int.ofNat 1067954796,
    Int.negSucc 1154739297, Int.ofNat 461669433, Int.negSucc 62245295, Int.ofNat 99124253, Int.ofNat 6070982, Int.ofNat 7316665, Int.ofNat 241185, Int.ofNat 75512,
    Int.negSucc 2521, Int.negSucc 491, Int.negSucc 11104, Int.ofNat 6101, Int.ofNat 14866, Int.negSucc 14708, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9137357042, Int.negSucc 23767359230, Int.ofNat 22854540467, Int.negSucc 33178696742, Int.ofNat 36285944845, Int.negSucc 51191833111, Int.ofNat 57207393884, Int.negSucc 75313803225,
    Int.ofNat 82016500565, Int.negSucc 99933064317, Int.ofNat 103473252254, Int.negSucc 115261480486, Int.ofNat 110421075051, Int.negSucc 108532352775, Int.ofNat 90795988278, Int.negSucc 69772057991,
    Int.ofNat 39650458120, Int.negSucc 2415625147, Int.negSucc 30001144491, Int.ofNat 67384064335, Int.negSucc 83440284358, Int.ofNat 96839495887, Int.negSucc 81919011773, Int.ofNat 58679611242,
    Int.negSucc 21458476113, Int.negSucc 19354105392, Int.ofNat 44698056947, Int.negSucc 62928631362, Int.ofNat 51168736900, Int.negSucc 32725744071, Int.ofNat 5039660980, Int.ofNat 16913893455,
    Int.negSucc 21145727945, Int.ofNat 20228364661, Int.negSucc 7191407693, Int.ofNat 774823939, Int.ofNat 1370603554, Int.negSucc 3017524458, Int.ofNat 960303198, Int.negSucc 925881867,
    Int.ofNat 399587340, Int.negSucc 49622571, Int.ofNat 85416152, Int.ofNat 5292374, Int.ofNat 6472292, Int.ofNat 219955, Int.ofNat 67313, Int.negSucc 5092,
    Int.ofNat 1090, Int.negSucc 10303, Int.ofNat 6101, Int.ofNat 15158, Int.negSucc 15285, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 44827396992, Int.ofNat 85371506534, Int.negSucc 89546439690, Int.ofNat 85195782445, Int.negSucc 88393054251, Int.ofNat 83271922997, Int.negSucc 83778936708, Int.ofNat 76614103853,
    Int.negSucc 72086682703, Int.ofNat 61470216734, Int.negSucc 49669418869, Int.ofNat 34973146603, Int.negSucc 15280970174, Int.negSucc 1957897244, Int.ofNat 26483774520, Int.negSucc 41392894302,
    Int.ofNat 62768213939, Int.negSucc 67835723388, Int.ofNat 75189897787, Int.negSucc 64597887540, Int.ofNat 51239090464, Int.negSucc 27915977770, Int.ofNat 230107834, Int.ofNat 20987516129,
    Int.negSucc 43019844992, Int.ofNat 45026055790, Int.negSucc 44022954797, Int.ofNat 26725281503, Int.negSucc 8519254759, Int.negSucc 6687052389, Int.ofNat 18704700434, Int.negSucc 15921271735,
    Int.ofNat 13098050460, Int.negSucc 4179014487, Int.negSucc 643931625, Int.ofNat 1296807928, Int.negSucc 2485897504, Int.ofNat 838505772, Int.negSucc 711802993, Int.ofNat 334710981,
    Int.negSucc 37508695, Int.ofNat 70871126, Int.ofNat 4437139, Int.ofNat 5493163, Int.ofNat 191587, Int.ofNat 57689, Int.negSucc 8323, Int.ofNat 3653,
    Int.negSucc 8058, Int.ofNat 4724, Int.ofNat 14866, Int.negSucc 15285, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10296222685, Int.negSucc 18132935914, Int.ofNat 18285714155, Int.negSucc 13186682465, Int.ofNat 11275772021, Int.negSucc 3205010665, Int.negSucc 493705365, Int.ofNat 11542940807,
    Int.negSucc 16418765706, Int.ofNat 29588904504, Int.negSucc 34311512427, Int.ofNat 47302095160, Int.negSucc 49613448288, Int.ofNat 58526626003, Int.negSucc 55676857937, Int.ofNat 56013998662,
    Int.negSucc 46288736408, Int.ofNat 35580113681, Int.negSucc 20647396486, Int.ofNat 1834486399, Int.ofNat 11932681043, Int.negSucc 29468461101, Int.ofNat 33671064717, Int.negSucc 39102890800,
    Int.ofNat 30625026483, Int.negSucc 21440573788, Int.ofNat 8096508373, Int.ofNat 5448865007, Int.negSucc 10882740328, Int.ofNat 16089623863, Int.negSucc 10966319219, Int.ofNat 7509190273,
    Int.negSucc 2064559917, Int.negSucc 1425667717, Int.ofNat 1183379532, Int.negSucc 1961811080, Int.ofNat 708611550, Int.negSucc 524202443, Int.ofNat 270899801, Int.negSucc 26822803,
    Int.ofNat 56595528, Int.ofNat 3577023, Int.ofNat 4472008, Int.ofNat 158219, Int.ofNat 48550, Int.negSucc 11053, Int.ofNat 6229, Int.negSucc 4799,
    Int.ofNat 2250, Int.ofNat 14025, Int.negSucc 14708, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20314487812, Int.negSucc 36885247830, Int.ofNat 41529276702, Int.negSucc 38646528587, Int.ofNat 43864097100, Int.negSucc 41484537309, Int.ofNat 46494634640, Int.negSucc 43961353009,
    Int.ofNat 47467826786, Int.negSucc 43898180627, Int.ofNat 44210491608, Int.negSucc 38754362545, Int.ofNat 34294041044, Int.negSucc 26677951965, Int.ofNat 16971685304, Int.negSucc 8221531567,
    Int.negSucc 4919030061, Int.ofNat 12104924604, Int.negSucc 24172226988, Int.ofNat 26283381357, Int.negSucc 31713720411, Int.ofNat 26947561979, Int.negSucc 22980109166, Int.ofNat 13968384548,
    Int.negSucc 4015561590, Int.negSucc 2734402604, Int.ofNat 10790131977, Int.negSucc 10530280763, Int.ofNat 11622181646, Int.negSucc 6839800016, Int.ofNat 3545934426, Int.negSucc 702134865,
    Int.negSucc 1700308086, Int.ofNat 1037373113, Int.negSucc 1479684514, Int.ofNat 577873555, Int.negSucc 369418121, Int.ofNat 211513267, Int.negSucc 18089285, Int.ofNat 43476970,
    Int.ofNat 2771075, Int.ofNat 3491941, Int.ofNat 122933, Int.ofNat 40994, Int.negSucc 12308, Int.ofNat 7845, Int.negSucc 1117, Int.negSucc 833,
    Int.ofNat 12726, Int.negSucc 13618, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14975995328, Int.ofNat 30483322311, Int.negSucc 29268866282, Int.ofNat 28840084701, Int.negSucc 27037345724, Int.ofNat 25204794761, Int.negSucc 22785046669, Int.ofNat 19050423082,
    Int.negSucc 15992352124, Int.ofNat 10044893434, Int.negSucc 6534894784, Int.negSucc 1378662149, Int.ofNat 4730399320, Int.negSucc 13427774766, Int.ofNat 15512192166, Int.negSucc 22792576652,
    Int.ofNat 22313053173, Int.negSucc 25577100087, Int.ofNat 21887973771, Int.negSucc 19599231751, Int.ofNat 13725968721, Int.negSucc 7010603614, Int.ofNat 1813083750, Int.ofNat 5422568726,
    Int.negSucc 6956244608, Int.ofNat 10539724319, Int.negSucc 8094930881, Int.ofNat 7112964344, Int.negSucc 3765384601, Int.ofNat 1051094556, Int.ofNat 81478052, Int.negSucc 1629425715,
    Int.ofNat 870859797, Int.negSucc 1064647327, Int.ofNat 453586116, Int.negSucc 248828645, Int.ofNat 159071118, Int.negSucc 11452250, Int.ofNat 32111378, Int.ofNat 2060773,
    Int.ofNat 2615740, Int.ofNat 89226, Int.ofNat 35076, Int.negSucc 11619, Int.ofNat 7866, Int.ofNat 2375, Int.negSucc 3957, Int.ofNat 11106,
    Int.negSucc 12133, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_LL_3_r3_e0_M : List (List Int) := bx_LL_3_r3_e0_p0 ++ bx_LL_3_r3_e0_p1 ++ bx_LL_3_r3_e0_p2 ++ bx_LL_3_r3_e0_p3 ++ bx_LL_3_r3_e0_p4 ++ bx_LL_3_r3_e0_p5 ++ bx_LL_3_r3_e0_p6
private def bx_LL_3_r3_e0 : List (List Int) × Nat := (bx_LL_3_r3_e0_M, 665809698932154)
private def bx_LL_3_r3 : List (List (List Int) × Nat) := [bx_LL_3_r3_e0]

private def bx_LL_3_pms : List BSMonomPM := [
  BSMonomPM.mk 56 53586150 0x219aed6bbde97f54ade9 true 0x822ec84413bfbfcddf2b66b84946f8a24f5a11cf20720349a9883cb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d25d2e118df1f2218e616a27b588bac72ff82267266324d790c1cb600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037acb79606de2e1b9a92ae9bbbc291c30e26fcedf780822792ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135f29657c42e88af44bb50f66e5a29b6fa8c926e50226d5c8c6517000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094f4def2fde545de43f2fbb7cbb5ba6b1c2f40921b4b43ff2240e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da82758b222ce5ebb2e131c312668ec19f9cb14ad6ffb7f0c0a9cb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041ebc17a9731ecbe1217db294af3bfcf4f05d953238d2e5705d315800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000198299cf511b0d92b8f71cf8ad27d4852bc18a26bcbc3dd173dbd3b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba36d9d85b54f496b12375e3b4246de1c597fae4176fcabe260b4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc96aa6606636440302868035f5eded711da5f276e9080ec3fbe580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a9e3f33cd6fad227b3e7833ac639baf4f00dfb9d14249f897ee4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005062e80bf37d73b28e2e08a10b18087c4fcee9b466862cb44731b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d2434cd999fa37e685f7053c5054bfaf8436a98000c91401d1980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b95ed92ca953fa4301167ed69d8cda00a0b8f385831c18530340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0f5aead6340270e17458d9c9dd9c7eeb6f8f7441473b839b25700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e921e2d85051164f3afa0870799dfc877923e1d3e73dad56e980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000558d74113c31b0513194089075f21a17e75200b3c99502a2fd40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008dbe36cee4ede2aa7fed7e8e97f99c98c13c40f8a0c8e0fc8e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb33847f17e1f3c48dd87ec8186d0f79b56b7fbed8a54372ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f55426dba0ac70c633bfd7e45889942f1a6270e3d4165c41800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093cb37eabd9c0f80dca9ee659ad9f2b3feb23e483c6a5f10500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148c62f46f84e41ee277036bb498064016c685516b45ff50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022593fa0bbb33a40067d35111276d77e4f6ed6e402867e217000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000159e92fc8140f0cc3ceac1b42132bc9c668f0a1514bc4cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006677b56edb500402d4ea0dc3a620ffcfb1b9e9a045e7c8b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000137a63e42e59d51a815d1cbd562bd61af9327536ee3090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5430424ce2b2bce88f038e98e64e33a6a8fd58e28d79f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bea2c75e4fb5c82bf52bff8010fd8312943cde6f1a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d544520830ce908d0f05d76b9f997851d4c916b2d1d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064b039167fe74318b3edd02da5f39becc5bd96b04c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c90cf88e4fa124c6174e4c21aa11dc6b41fee8efc410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a83a2a9891ee6fabf3cfca608149de1e8a49f5280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000354e88391aae54a5e54aceaa919a38ec9d5192b8c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a35a22131e2cbf205643126ca5e7acc6c1289c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031a5d94d177a4a01e7562addccf33de82da3ba4c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006845414a5a12ca0ce952ea2f5df44138fe590900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000238a9967198b1e878ea029ffa142ce7940ec055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082f31695fe115139600518e26e87b1483284000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013465b10e021ac7df9450a029553b8dfbe326f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000738a6acae9c8fc647988d6b5011d7acb1a24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ce962db92164f941ea961383616898657c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000476eefa7dcb6adac7e89e6ad151cff9d0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002575838d980a2bcc87bbd399a1c22e1e58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ecb7d3d10a8bc7331869fe06eaae33d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000863ab60606e203f7aeb2409ce8903020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093833ee6a2481e79be4416b11b50b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000174bd4af808603eddc73a3df8ed2a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e64e726677355130a3129ae4ffd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000332ced22af0ec061e74fce53345000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000413433292e5ecb9ae40e73a2ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b7a60e8e00ecafc50d1c01d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049858047ff79d23773fb33e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028d9144349f493fc7e1426000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003230740db455c5cb81c1 0xf88bb03d3bfc668bc4cd39db10af5a0789f3207c597c3c40e62f001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021d862877af5ae237cf89c34880e57fdfe06afc8a9a542d59caf1e97c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bec11fc980b97c8d4df6aa5e2a739f4eed8bb53f31127d32c8f6322600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000203c702e77be1a5731363558aa6378d2fc58ca794bcf05eff2c5ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a01740ccb7fd340b0e0a87de647e758f5392525b3f83bef6be71d9c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9fdc4aee8dd8fa8b39ed6b79c0f87369deb983b7ea999f2eadca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d512cf7405d6f7a13e980e24e824a826ca11072577f750f084fa20200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000795e54e24a920f3221743ad3847a6d4c00a139b4cfa3c90a6741f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c6463bb2925ec3b409843ac759eda846dc0c17aa283157c59858b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f511cac692cf72148bac6612df98a6a0d551f3faa727285beaf9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b69685b079c2a4cd3d544355ec443456972542538d4e354037c4400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122524a8f76cec2ffec0ab81d1d4bae38fa8566da24cb076e75af4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a84cbc45e02ffb72fd2c0b3e7a51ca68ae5acdcea95ca37c3d8c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e38bf878fcaa4f36bde328346b5c5787bfe119661115c949bc3600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009582d3e9946ffa7a4c8c8b0438a8b1d2239310a7e3de45584ec500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f7a776001a0db21fe14b93e7816eb74f6fd1f150a36c2e15b2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000185fae2deaf34861b85c4345b5e136fb8930c564784266c78768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035bbfeb9856009b5199e7c80a45d1db71d4f3a33bd25877e234000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000302b6ca2c35111faedce70092c32151226973a4bc29982643200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000119d323c7882739b6fadadef70dba4e1c4316ee9dcc620c870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004941aa81ed7711393690485b15f28943fcc0f7c99ea1306a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049411c52a407274821c58ef55552f5517786d8c357f2ee3d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056c46601da746ffd74f41e36e7a215548c18dba5e81da2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3e7780fea05240e2079b8ee8ffd0076e838a977c2937c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005252eba34feb9144182648dfa273d5869374abb5e9ade00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028bea4b702d1cdaf971c5c3ac809ec61e43c9a9a08780a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051c67f0e29b994d29c545542fa2014a03d8ec63329c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057406f2957e31569833b424be8f9fd0bb48e274cb5dc940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8a740c4e0254e155b2386851ac4d71a441d44ec3300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094ea44ddb61ba75bab4bab16bd91a17b5981799e96da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003184cc946b96b6926f80f27d78ebac20140aee52ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9026f622d9adf45e571f1c22a5431325d5584a4eac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097fd82fc08de3097ed783b6cfd6a3cd0e8e826c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d47a9f6c02394cc9a661a1e0de689110b201eac080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145e259c243b36173444be9bb2bbe9c3ffc1402e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adcc58f8525353ff3fa78ad130dbef0260016038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e87e3c7a123391af9a75b5f460e3eb5ed778c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c7e1c94a31a64e5ea08b7dc47e6fef7f319c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020240873777a458a705fee102269ef26afeaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032ee37c1c04cbaa3ecf3b36369aa7e2290b8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c06cf66c550050940e38221514d5bcd6c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c1b368ebece2df0ceed603afe7e3a908a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c45051326a5b69d58705b32c7faa0357800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000496c21ed74ee998fdcb0d40a8fdc48ee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000468ebdca2e6dbabaedfda58f5a69e3500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e639d2470f3f823373b6009a89f8d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011910ce16cdbec7fbfc69a3145983000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023abb7e1be591b059ef90c5e76d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f568362a71817f6bd2ff430f0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042e267a9666022f7c425ae9bb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cf3a4f66a54758cce0ae078400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000434798d9d192983325f0b870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000328db290c644454ea3e906000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d47ae700455c8fd2a5e 0x8814a6712d547bb137037f35e960c5b8c838560a51bd5c73a2b9d98a2a85a722546a6c4b3ec8d5f202de5734e79a307 0x11b2477f2f232ae2e5a974d268db5922be890b0cc13877ff83efed03dd5e882eb3c844d53d4e23537bf480906144e814,
  BSMonomPM.mk 56 58225219 0x182c2740e99e28e2e308 true 0x987dba2f2ca95fd77fae9dc57760f6e30dab28562ab3b5419ffaff0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006eac8565c0f7093f335f9d2dd9fd5d14045103b96f2cbf6abd199c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001784701ed7aab48ec57cf6f17d28ff6ae6f38a83b243789f7b8a35e1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025389bd6bc3692a8020f8cf95ff713bc1cf269b5994560c32ad20d080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021bc058ecb7580499c472ab8a487c7c5b5f7139427a0e3b4c48900fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d666dcb57cd27b957d01434a559094d44a2808f881c43e1c2ddf400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008557503b0d05345b7d13cf15c057bdafcb780d5ccf4ab0684adef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c10a8ec345a7c687ef5023e1d2637800134fa4fc0e9b0ff5e518000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbfeef3a8095e790aa886fed4d3ec37fcff773b915679ca697d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003851b59a6413fc0c8c662349ffa59474aabcf96854d363517080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e877d7a79f6119f9c61e7409e465b5711ea1ac73f56000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef97567c54788c742466af0d251ded05416cefcbe1269b460800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000271ca6cf64b7e0284e56acb9dcb039e09e0c05c7ac4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a0bbd28fb0646168cabe92b70befec8d44ed6ff89937f1b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009018f8c879bdf20c3394befae39fb6721fa94e6a2a0580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1524399b386a040a7e316fe5d881c6f58511eee127cff9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e76616c665dfc9712e8e2237db9283567fb2d70344a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021566575be5769be97b4672625ca7d6865b5f56788e1bc20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6191603f5f60b92f8382d29d2a79d755e92a5eae5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ab29472aae4ce494b9e4e78f73ab0bb273194651f4b48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064ff0433b21e22f8eb92c038e9bb9080f9bbdca7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008631adfe24a728ea9c2a293bd51a53fe35282dce4da80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ce6ceb9a90e09112945a5d8568dc36793208e5220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf32d8fc8d1d8255186e1916d5b516ba5efb4379cbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007161cd9fd7682a7610bbf5d07f67e2f118301533000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d599efd37280b316dc419844ce1c7925fa8c98aac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010ba10ade72546d31254514349c69431392b96840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8afdace4a28db275f63cd914eb0e6286d6bee80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5fbaeef5bb712f04242359225518f79af9c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079bef69f53c1fa6a0a23844777669301b6607000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f3e7a4cc56e314d38fcb5ef45c97ed0876ad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c2d4e741ea2bb28b9f019bf390e309f782380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d5406aea58fa7dc2f69eeb7d62e87e39c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f25bc8357b4101ad4c1f01ff40bcb993400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da3ffa3b3db82f494dd5bc909937f558c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d973da7daf8dcc922a6a564bbcfe127800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051d9e37cefba2538af7c2628b89bc280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125e443a72e6d5aa2752eabc4ff4fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001497229bbc37fd7e1160cd0e8c7f360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b7253b5a32ec2d0b98c347024dc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000355345f44bbaa66cd22edeaf6430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aea753e5d247a2275754f041800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c7f5546dd0e16a4877d8cdbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049dc663a67ac9eb114b86f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000239b7272a0f08fb46ced540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b3481f826ac1b96335 0x1219544c26b9187af4677771cf822f162dc920cb91906ed477621e24800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e678bb2db580d6cd23d8a09b9fc51faed53d0fd4294772f91c9dfbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4d5f772a0857fef55ca1f884b83354e0c0d20e7a75e2bd89a9c65630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200aaa9e3f430a29b08fd7342a09436098a19c8d26d7776930f869dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025a7d0a278d9a98a07d01bd85dda5a1487ea701c078eda018d315abc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b2293419fb2f6059c02088a1d7f72e760813253a4d2c39eaa6a48d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d552e59881d810a7b0abd6b8ec9e6279f69435a11f8d575df78aad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e790bfc88cb0cef9f1e7da0499e097032af21a0b704d543d1a7b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f0d922b1643882d4dc18d1afe3ec3e943cafe28f824b8cdb8720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b8585a1250e577fca3f1ae187dca7c066ecf1bc92d5661495900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fe6aa45ddbf14c5d9d115e58d6003ebc2db2147974000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d41b2f079abbf11ac5ba0cf082a73e91c955d2bb10e471effa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3742894bd632ceb937a433c5108bc2aad2604594a7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077cdaef2c58c642d72f8d4631a3e6be34a0fc98fe00ffea7a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054dedf9844a53088fed098242ba268a0387ca3fc10e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b10ca76fd70c31ff42539a4fcf18b6fd051e4ad2f8e6afa8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c76e9133a391869a168a9748a48f6efa04ebceacea3a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052508ce36cde9f8a4a95e12a7ff2b17bf906de0878818684000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e5b5a5170dfbad6d1597512eb52c9b4239e6a1b6ee30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd0d554f3a0a48d653a5189138f1e9ee3d8d9c2eb09b950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000962b6163621ba291b9da7844491f133d2d2f48f3e44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019bf9cb886c912e2eaaf4a4ad8707c6f6d4a54fe15d73000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cb53e225ecba9d3269ddb826d4c24b28997d9cd8a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000294029ce412ec5b67710703495c8dcc1e3c3811ae4610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010036470a39d6de6694ecb959df3cea642accf2b780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000341f4413c9683e383b822f0056e0770faa714e395e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d9f0a6b6ab49e7e79b1efb3771fe7b9b62be5b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033510eebac6bc37f947822b51b6ed7f439ea174f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000598d4364ffad378f11b3b5d0a3465ea13a20ec8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d1dcc2202c754a85db41a51add5bf7e20bda000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a5cbc61aeccf51c5ef71ac7e4f6e7936a5d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001634cbc58b85d3ca63786a5db689cbb74cf4ad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000749d93269798c8eabda47c00409db324ef8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000972022b4b5fe6bc42ecb010e0217903961300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d26827011a6d1e3dc1ed0edf3b525ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f22d2b30b0fba10d0849715abbd56defc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002314289101873cace58e7eabb904526e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac13b8570a0ea09efa1683f0f61a6f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ace2e813e483f2b8a30738dc46b34c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d3ea72fb4dadba4613d3c56bd0c0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023309440da9d47a70ef0eb1d8c18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bd535cd0c0b03fc5cb5e8fe3b9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000460fdf72826af116f4012b25c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052292a707b012ade1c94329e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000402f9dd21fa3dc351d46c7300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f5c268e7e303a3cd380a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff8b307726ac531d531 0x9f802c50134b853599c6163ccfad7219750fe31b99f651c74cf590e19c5ac6ee6abd5c2624ad38252d60e1c08e66369 0x14a62967be5d47f54d765d42b94828d70103c22851bef4ad4a4ec0b7f14046ebe93d80f55cb1780122c0961441c61347,
  BSMonomPM.mk 56 8911608 0x10612f29f92c29d2827f true 0x260e2d0e7d8287e2a1ef7cf0d3efeb4378700d3b621512759172b94600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cbd46ced82e7d5bed5c75fcc711eb9e6d544c2ed0345171d637649a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066a17d491a115b299cbfb0127142871a03d6c14598a5adbef41abdb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acf68213beb45f45f64d737aa5733820aaa9589e1851c780730ccdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa7442b94bfa29b50e39c6681e23985b361bc3c3e4304510abe99aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000709f3f5b8d0c0d9b0d3adc8a5c14f7e0e60e85d571aa45b451a8ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037c507607531dccd86b7de32b823dbf1dd7d15d420a30968516d18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016eb645aeb8b1dd8561f35aa1d7b52ff14082c7288037ec96ed3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000870496bfd5d936c7affcfc6d2a94f36f2428ea8450e6a1cbbe180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d8a444674f35d72663a3f4ce80b5d28af361e7dcc23978194c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060fb015ef1ecac92c221f37e2852fe601a8e9f07e5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db52c6cd98e40971b587907b33c1ea7acc6448e26e3ecbe3e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce83d06c6f87ae426c0fd76c2d49b07be8c27046339000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038b0c72bb501d4ea8e37c1253ed3a45e6c17656a5b0f303dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045174dead6aa02de5881a4ca3a126535454486b62b6680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3a585f2897983087a3c0e5663d3774a02244538e522d2fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a9ef553a8088bf78ffbdfa0bc0ee45bb111ca21dab800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000229a03ae19b4e1bf840279d6784f846e3a74b9c01f9e09a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008aa5d81872c351d52fcf60cfdadb35ef0b9c759355700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f5b8a74e12969e93349fc781634f47bddc7f1fb23bfd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fa555469725eda71d8a66a2d30e8ae5d1dcf809690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009218dba74a37766416bd069398051caa64bde15afe46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c851037b1904c115b06dab33928bef6988193556d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5c6c53586af8d5503b81b59bf2e5b2a278d4eafb840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b1f0c91be9c5db5a197645ada059daf4e0a0fdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5d6a2f5cf739f451890690ae22367ba722a074a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011010d39092435af6730c640203b8f8193b01c2a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db40f8046657e0e2d0bdce6ba26692acad396d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001db630ed95d441de1d5ced1ec7d7b3eb242971000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000954df7641bcc986c1a1382f7a2b86d6ca970a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023f3a1f4c29e2b5f4e944dcb1d904a2554a7600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c435041c168710d8a92a2650ed9deffe3714000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e0aa15dcc7daae870bf7a09c286a463def8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001caeb699f00895a7dbf201ca3bc386ff2c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000112214a1bdfeb256e54f21e11b396f4e52000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d14ee4c126c2c05c8dbc41f1841277a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006866a8c1d336e461c3d0b484ac43e320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000187817220fcc704123073489f2f46f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001995b58845c16ad28d05755e2cc7740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003630b5153f5d07e232fd1b46e50d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c508fda261cfc254c48216f2320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e2d0c10c9960f86adb3d805d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a979bd922adc0b936107b48c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035b41ae82d5540f335931f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002195bf2660d73fcdc2bf8c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c904c7593d377a88e3 0x4709015b3f39116a4233acf229f11293d88058e8e24c44feb0ae6cb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a25b5990df0291c5ec6030cd35a34c06a7ece7ac2ffe133c135f5af400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cd106575ea6adb1783a3a7fc2b33cdeca14ee7597ea19e9e5a59a43000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ffe2f9b2420963cf6ca15e11e557a814645e55d848a20286da466c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5dfd802c54a71fdbaadeffff682a8f5d8ebce471b3bde18cc1c266800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000909abc8c3fc9d181bc5408ed2354fee0ef1b42c2451126cec43bb4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000519e6a4da470c45cf11ee133b22ccc72c96ea69df5862280014af700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002462703444405cc2a1aca70322c7fb69d259e8b79005c16c34eb3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0f34b6363ce0e653b2724836d2008726202eb6b4a99860ebdd20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f596731e5e43ad140d681326737fc5a0eed08ecd9af89f5fc300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001968220e2fdef5767fff90d80f0e6831fcd1bcf4692cc9a52e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032636be7273151af0a0bda24dd9a575e3ca82bc9c8d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071e349ffb59acbec7e4852f93623ec3e6075e693db80744f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c001fa3c7fc2c26d0b34363bfcc5528a3d7b80886000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af75673b40873256841536dca6e4218abcf06e4b95deacf98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c1fdaaba4590a60fbc362ad702f5b9464e9e207faf2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005469dd433587434f5a5d4310c89670a3126db9560bf16a5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000959df2e88411251acb9faf961ea0bed96171aad80cb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d750df2275a98b70b8fd7bbd98ea5ae79034a8e3c54e9f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ff21c25ed88949bbfd0f8f6233d036ff7dbfbb21fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001baf5851be9dd74f8029b6ba9b7e4338ffdacc0bd50ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000325fad3ab1cd9cca744511d07c3e66c1a065c3ee680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d7f9362b9394a036d259c65b93e441e73fc63b6fba7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8897c503b61916101c7e184f984b0fd3f80d5be800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b1c2829546be778b856e5258fa01b7cd80cb2734a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc1f3929dd332b76d2451c61d70bbfbf8502fc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bf86a687a56a07bc625a568c23c2797f93ddfdc6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e26b9cd4586023b74b15f9df56a2ae32338fd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ed579752af1e79be9ff717fc6349689ac0d3d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088df4db6752c293e4c1d0041669c81fe3dcf40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001baf7a6d63b9bd202f76d325c73cb8b70d98b70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089c121541b87a5d6b242b3be89da8abdad7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2978666dff51bede27b3ba653fed41f4ce80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f4a802fcb74ab208aa1d4136de861e1ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e679187b068815dabad3359578f9bf662000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c90aa815d5bb08dcf530fe87bac302c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e6c13c45fc4b583fd2c35b07355711500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db2613b3beb9f0312a5d87debe0fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000261bdffc6ed1bd45e143cab9bab6ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a1fc46b2c236ccd8232223d9094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004574774cae56d90921025407b2f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049ac0c438227b17dff1bd487e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049bac15e0aa1ca195a6c96c58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b97152ebfdaeb4f94fde4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a10463a4cd732cd93ab560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018bf6fc1593d38021a6a 0x27e0766d5609ea038545fc6e6077eec9105b7f5fe7a820d6588ea1725c7cf38615f1d00dca261e05b90117e9ff5a86f 0x516c18af44e7878144ef48e23152f14a40d3f4e90c75151bf36837b271b76115c3e1e2ab0b81f46f1c0d3b325c747c0,
  BSMonomPM.mk 56 495233007 0xad07ae9da83d6be35bf true 0x8b8c8986342414f86f21c27fcb3db76ab47c1531160ba964f5ca4b4180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013091ebb7c4e08f44e764ecc9e7b357be7daf009c78099d7b018aab8f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bc3b2da690aa51b285b3a72c77af5dc9a340ea823912124188ef16150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed340bd1f23e2cc3a51eaf822719e6ba955260966a92d47a4651378d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a25e064a52517dcf15fbe3ba49fbc6923485a9859bec6a9eec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010fab513b044f4c24d00f7ce11c9c80d04ff065b3c8e86ebe4006367680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ecb55f6473c91919b6c1d6ad18e59a155ba17f1ee9994fc8f44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbda63c77afe8d977e469b971798a31cec00e537a95b9e0553c72a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000851f194c931fd33f0b22b794e4758faf85a1e83fea20dad79e71000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055d0d472c68d890501218b1582817cc304bcccb3417e646d54ba16b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014e7af3fd2d4d194effcb65088f39c1378b219d53a1bd140da0a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7e257e14d0921fbd75059752cf8c621ed86a27c3a219982147c180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001be222a9968b109e3cb845ef6fb223455a07e24de2bf47d96eec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006706a27a4207afb767e4a7ce2f1389d4764de5fa3bbfb6adac00b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170531b4922fe23db6d4bc9c27df4bcbb7f1d05ae60e13f8ee54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122b728499e4e9ccdad35c98ea5a41f4375d66964bd925abcf9f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cef3a6f5fba72c64c9d5b945707b827581d1d2869cbb7e9fc600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000276d08990eb45a0c6a8bffe03352530480baddf2965c9363d62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000545453849809e6e0b7b696e65e5f3b94e8935572e757f35cc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042c0715008922e33e9d2a3b986793999c8a932ad3c44a886500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a066fb598dcce7c240ae6ef6525e010a21bd77fe7d4111680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059099e4d9b5cbcafe8b832136f58e79a2fd97bc614c523d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006422476ca900e14f571a3a58a0a85f9ce45cb77ba835133c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e1a75ecd6ddfcbb710c2f05e40c95f6bc2dc7a42c85ff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013140886babd58043d83aa64f7700626a5cde49a7c3a472000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f18a673a3609a731770690a89ccbb6447f12541b436700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e6ba6c3bce64d6eb95d7102c90f0601c1ff6af62d756c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035f2c3a0fb3ddfd427a6def213df213a6f42dabc95b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a2d1a6210b62c30c4d0e10ea5f12b39429908268cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024fd84b2dcbb6cda2cccbf77957f09d88e2be238ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b253abe118958d66bb6fabeb83474111b69901d0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034df8cee787a2754ef62d0d76eadc154a2249bf1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8f76287d9c04d2ada01afa20408aa18d86e27f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e957958ed8eb587d6b2239b546d3217e47552600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f6595d091c266e4a84209138dec37025a7d1a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f85b03de31aa5d6840a7abe8b65ac525fbe2d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072edbd590b67ec9b7efbf3166f147a68be44cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015511ae313bf2f461f8642719f200eb6794d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e1d8f651e18693bc1f5e3a414bffe3ddfa4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140a3a24ad86f2ebf271a1277809aaf151100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a0ff9a309708a5c41d81031791d5d061200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb20bb522eb16f36f68c676d269f4eb36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007047a06f4f856ac0c23c18c14d7e991080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005475ba6c8ed1690295ee46b04cba66f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000169cdb7185e837313c50f0f921f7e3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160cc25e5b7d030e7ac99d93309bfa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326063551e14b0643cbe6b5746d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035522e5e40cac49a9d2c1bd4eaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047a713aeecb9577b24cccac17c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e2541fe889af471eb07831d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000328ef60847e6665299296560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145b461490d89fe51c3d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010536b9bf5b0ead46f35 0x492373588ee25cf67656defe381c66c6d9d5d2f9d565d8e249b738a98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000347b705b14bc3f7d26e1e85f64a8a45af32094bac4d8cbcbfd41648dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afc589cb8d57543933fb6022d67b777988314f06e7d1c0f535c7759b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001106276c7ee912d7b5a5c16ab8622c76abe3ca019be7d54fc2fc0732c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c3251e1c0e275ce8718ae8b98abe3a8ebc080e396a73f65f353800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef0b1a5290ee14093eb95f7e28a1deec1cba3595abcdab343071a94a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d0d5c23dc45df119aa709faf9c3940ed73ba32199e843a8585d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008526e2b50cfd4d9f0f455c6b7f499e35d89e602b6f4838ddd2f74030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e778d54a20513672336fbc6d44cf089dfdab8807a2f8910a323c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032a078a5314e3936765c0ad2daf7636ae9c31085b099b9a464ec52400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d5602d687400101f5dfe1589cd485b9997dca46037fe0583b8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dcecc078688a09b927f9e7092ca8cd3d46f3cf537a28db0c84a8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab78fea3ddc0b1027d574f637dd41115cadc4cb163db6d7d8590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc2ecf76787cbbf71d1138c036221b244cccfbb09bb6e3b3bce8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012062856f661563cc58e87f3b3349ed751409d56726d73728c7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e849fb3760c1f0f8ac638d8ef8934d24400d4ce3628f2a52720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008917e4e42bff3b717efd62e6c336fc21cd9c0242e67d5b2b46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3845ac657b865be615d9564d8296351ee932d5b1efcc1fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003067081af810eed12a054116d7229e19f785e062128b6ba9d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013d90d4ad671f5effaf9927237d9ebccb14b5a06d300a532c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d264a81898f235a58cd7e32bb33d162f44eaa16966a8bbf200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178dca840dc6792a63ff9d694b19861638f64eb77ff686f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cf8216979e48bfb4368b69127522244068c13d0db466d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000163024369e6566d61eeebbe99cb1f35149ebe3d03aa11200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a6b8e2e072ed72854c2fbc82e9afba26e4fb897ac86a30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010b22d6d578937bcf47c11b2a28fd49eae67c4f734eb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a3dcc4cab8288956aa5d7f3bd04718b53735d2c3f2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac44332ce7b4457b283d47cd6464e8f1e30c7b76520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd603bb900c96b208442aa80fe9a3bc31c7d0137c960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c2bef22e4c37e829eb537b341798c7f37515a53400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002786f3eea7694ef76e2f4df39e4b37f963e8e9a3c38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146ade927fad6b15a49658f577848ede6246c2040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a622090e793d7fde11470f8e5852ed9f590cde96000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e334c1046ca7ab3b25dee6014172ef8b2198500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230894c9e56f7b57a9b79d1fd7b9b702926b16d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c3adea0038cf300e1beea05494a9f84954d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ed402ed454c1cca3ab3ccf06b0c27fcac15f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056c15f91e796d74eeb10dcea30adb7c780ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2d9c5880600070e11156bcc62c8b9588d78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000431e20bf3d100743b8f6ef76b67a8c0b66000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036ddd5abf10703c375d9a759070a43975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000229799707ce47e1b1a14b838bb3bee1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2ae1d2b53a164986f2d758c64afd1b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7a88473be73a6ecf955b00f6f00180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023701fb0c839a096022f789421eb7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024ff0c95d1028296613df186385080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000402b6e54ccc17b5e14007c89cbb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404f13c750312f083ede8baae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000439b17bfaa6e6fa6c0411af98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c8bf69f1e12d15fe87a69b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a2b740e0ffb7734840e34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e65947c65b0cd4fc78a 0x9f025a38fece3ef9f17de2cf2d8713e793465607386cf5c52b9ebae5bc23417c4bfe0b6b2e67c294f7d5b003ad154ae5 0x4c7637cbfdaac53ec43b8097485aafc22183e57c927a249f9fcb15e5cc0b6e65ed50f9abbbdd4e65bc88df2d612248ee
]

private theorem bx_LL_3_hne :
    (bsSlice 12 4 raw_sep_bL_cL_2a_uvs).isEmpty = false := by decide +kernel

private theorem bx_LL_3_hp0 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice 12 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_3_r0) = true := by decide +kernel

private theorem bx_LL_3_hp1 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice (12 + 1) 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_3_r1) = true := by decide +kernel

private theorem bx_LL_3_hp2 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice (12 + 2) 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_3_r2) = true := by decide +kernel

private theorem bx_LL_3_hp3 :
    bBSTube2DListEq (bsBCxT2DSubFast10 true (bsSlice ((12 + 2) + 1) 1 raw_sep_bL_cL_2a_uvs) raw_sep_bpL_cL_2a_uvs lit_pURev_bpL_cL_2a)
      (bsT2DListOfInt bx_LL_3_r3) = true := by decide +kernel

private theorem bx_LL_3_hpm :
    bBSMonomPMListEq (bsChunkPMsPos litMctx56 12 4 raw_sep_bL_cL_2a_uvs) bx_LL_3_pms = true := by decide +kernel

private theorem bx_LL_3_hs0 :
    bsCheckSliceFast 56 80 8 0 bx_LL_3_pms ((bx_LL_3_r0 ++ bx_LL_3_r1) ++ (bx_LL_3_r2 ++ bx_LL_3_r3)) st_LL_bxc3.1 1247 = true := by decide +kernel

private theorem bx_LL_3_hs1 :
    bsCheckSliceFast 56 80 8 8 bx_LL_3_pms ((bx_LL_3_r0 ++ bx_LL_3_r1) ++ (bx_LL_3_r2 ++ bx_LL_3_r3)) st_LL_bxc3.1 512 = true := by decide +kernel

private theorem bx_LL_3_hs2 :
    bsCheckSliceFast 56 80 8 16 bx_LL_3_pms ((bx_LL_3_r0 ++ bx_LL_3_r1) ++ (bx_LL_3_r2 ++ bx_LL_3_r3)) st_LL_bxc3.1 362 = true := by decide +kernel

private theorem bx_LL_3_hs3 :
    bsCheckSliceFast 56 80 8 24 bx_LL_3_pms ((bx_LL_3_r0 ++ bx_LL_3_r1) ++ (bx_LL_3_r2 ++ bx_LL_3_r3)) st_LL_bxc3.1 345 = true := by decide +kernel

private theorem bx_LL_3_hs4 :
    bsCheckSliceFast 56 80 8 32 bx_LL_3_pms ((bx_LL_3_r0 ++ bx_LL_3_r1) ++ (bx_LL_3_r2 ++ bx_LL_3_r3)) st_LL_bxc3.1 352 = true := by decide +kernel

private theorem bx_LL_3_hs5 :
    bsCheckSliceFast 56 80 8 40 bx_LL_3_pms ((bx_LL_3_r0 ++ bx_LL_3_r1) ++ (bx_LL_3_r2 ++ bx_LL_3_r3)) st_LL_bxc3.1 357 = true := by decide +kernel

private theorem bx_LL_3_hs6 :
    bsCheckSliceFast 56 80 8 48 bx_LL_3_pms ((bx_LL_3_r0 ++ bx_LL_3_r1) ++ (bx_LL_3_r2 ++ bx_LL_3_r3)) st_LL_bxc3.1 373 = true := by decide +kernel

private theorem bx_LL_3_hs7 :
    bsCheckSliceFast 56 80 8 56 bx_LL_3_pms ((bx_LL_3_r0 ++ bx_LL_3_r1) ++ (bx_LL_3_r2 ++ bx_LL_3_r3)) st_LL_bxc3.1 358 = true := by decide +kernel

private theorem bx_LL_3_hs8 :
    bsCheckSliceFast 56 80 8 64 bx_LL_3_pms ((bx_LL_3_r0 ++ bx_LL_3_r1) ++ (bx_LL_3_r2 ++ bx_LL_3_r3)) st_LL_bxc3.1 358 = true := by decide +kernel

private theorem bx_LL_3_hs9 :
    bsCheckSliceFast 56 80 8 72 bx_LL_3_pms ((bx_LL_3_r0 ++ bx_LL_3_r1) ++ (bx_LL_3_r2 ++ bx_LL_3_r3)) st_LL_bxc3.1 352 = true := by decide +kernel

private theorem bx_LL_3_hj :
    bsCheckConv80JoinFast bx_LL_3_pms ((bx_LL_3_r0 ++ bx_LL_3_r1) ++ (bx_LL_3_r2 ++ bx_LL_3_r3)) st_LL_bxc3 (1247 + 512) (362 + 345) (352 + 357) (373 + 358) (358 + 352) = true := by decide +kernel

theorem cert_LL_bxc3 :
    bTube2DEq (fStageBCxChunk true 12 4 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      st_LL_bxc3 = true :=
  cert_fStageBCxChunk_v10 true 12 raw_sep_bpL_cL_2a_uvs raw_sep_bL_cL_2a_uvs lit_pURev_bpL_cL_2a
    bx_LL_3_r0 bx_LL_3_r1 bx_LL_3_r2 bx_LL_3_r3 bx_LL_3_pms st_LL_bxc3 1247 512 362 345 352 357 373 358 358 352
    eq_pURev_bpL_cL_2a bx_LL_3_hne bx_LL_3_hp0 bx_LL_3_hp1 bx_LL_3_hp2 bx_LL_3_hp3 bx_LL_3_hpm bx_LL_3_hs0 bx_LL_3_hs1 bx_LL_3_hs2 bx_LL_3_hs3 bx_LL_3_hs4 bx_LL_3_hs5 bx_LL_3_hs6 bx_LL_3_hs7 bx_LL_3_hs8 bx_LL_3_hs9 bx_LL_3_hj

end TruthMines.UnconditionalPrimeGaps
