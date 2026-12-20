import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def cd_HH_l3b_c7_fst_p0 : List (List Int) := [
  [
    Int.negSucc 460597714489, Int.ofNat 579088946769, Int.ofNat 111127540431, Int.negSucc 528240836878, Int.ofNat 434625320412, Int.negSucc 113186471488, Int.negSucc 80056881903, Int.ofNat 78515356515,
    Int.negSucc 15623696056, Int.negSucc 13524773870, Int.ofNat 10635605295, Int.negSucc 2944222269, Int.negSucc 7536313, Int.ofNat 271210837, Int.negSucc 100022381, Int.ofNat 20517986,
    Int.negSucc 2663321, Int.ofNat 191692, Int.negSucc 28598, Int.ofNat 7466, Int.ofNat 5887, Int.ofNat 15818, Int.ofNat 2041, Int.negSucc 14730,
    Int.ofNat 3053, Int.ofNat 2563, Int.ofNat 11206, Int.negSucc 2694, Int.negSucc 10703, Int.ofNat 5737, Int.ofNat 259, Int.negSucc 6253,
    Int.negSucc 4887, Int.ofNat 5117, Int.ofNat 9824, Int.negSucc 5265, Int.negSucc 19203, Int.negSucc 1137, Int.ofNat 48353, Int.ofNat 45699,
    Int.negSucc 59465, Int.negSucc 176250, Int.ofNat 149213, Int.negSucc 2184447, Int.ofNat 15496918, Int.negSucc 61099536, Int.ofNat 155210844, Int.negSucc 146103070,
    Int.negSucc 471765944, Int.ofNat 1960356405, Int.negSucc 2977929385, Int.ofNat 1091834837, Int.ofNat 3474953863, Int.negSucc 6079544232, Int.ofNat 3010513746, Int.ofNat 2424315584
],
  [
    Int.negSucc 262941035342, Int.ofNat 281094288425, Int.ofNat 153503472873, Int.negSucc 310824384518, Int.ofNat 153717377404, Int.ofNat 24381676185, Int.negSucc 57472965011, Int.ofNat 12971726076,
    Int.ofNat 13332397957, Int.negSucc 9704272751, Int.ofNat 1082194171, Int.ofNat 1680699559, Int.negSucc 1134272177, Int.ofNat 387136243, Int.negSucc 85814595, Int.ofNat 13060861,
    Int.negSucc 1330481, Int.ofNat 85326, Int.negSucc 6125, Int.ofNat 848, Int.negSucc 4279, Int.ofNat 797, Int.ofNat 1577, Int.negSucc 75,
    Int.ofNat 1895, Int.negSucc 4107, Int.negSucc 2292, Int.ofNat 5071, Int.negSucc 1948, Int.negSucc 1776, Int.ofNat 3642, Int.negSucc 1571,
    Int.ofNat 143, Int.ofNat 3277, Int.negSucc 2225, Int.negSucc 4662, Int.ofNat 2367, Int.ofNat 11001, Int.negSucc 1848, Int.negSucc 26385,
    Int.negSucc 3762, Int.ofNat 40304, Int.ofNat 19863, Int.negSucc 152355, Int.ofNat 1112809, Int.negSucc 5704320, Int.ofNat 19878567, Int.negSucc 45954617,
    Int.ofNat 49307205, Int.ofNat 54428899, Int.negSucc 278760899, Int.ofNat 427951499, Int.negSucc 288906025, Int.ofNat 8586235, Int.ofNat 39464012, Int.ofNat 158971117
],
  [
    Int.negSucc 230043479961, Int.ofNat 210613182126, Int.ofNat 198560426102, Int.negSucc 278546895620, Int.ofNat 67130277140, Int.ofNat 84829609935, Int.negSucc 58678176012, Int.negSucc 11377725025,
    Int.ofNat 27540054005, Int.negSucc 9904087408, Int.negSucc 2613802328, Int.ofNat 3869066865, Int.negSucc 1798646536, Int.ofNat 504462390, Int.negSucc 95566545, Int.ofNat 12387537,
    Int.negSucc 1027696, Int.ofNat 56242, Int.ofNat 2496, Int.negSucc 1098, Int.negSucc 9971, Int.negSucc 4810, Int.ofNat 1298, Int.ofNat 6080,
    Int.ofNat 2174, Int.negSucc 8517, Int.negSucc 7488, Int.ofNat 9621, Int.ofNat 174, Int.negSucc 4528, Int.ofNat 6261, Int.negSucc 698,
    Int.ofNat 2413, Int.ofNat 2907, Int.negSucc 9024, Int.negSucc 4611, Int.ofNat 16430, Int.ofNat 20056, Int.negSucc 36716, Int.negSucc 78074,
    Int.ofNat 42986, Int.ofNat 201237, Int.negSucc 95635, Int.ofNat 1227310, Int.negSucc 8837070, Int.ofNat 32628349, Int.negSucc 72472556, Int.ofNat 14482829,
    Int.ofNat 443734673, Int.negSucc 1342086037, Int.ofNat 1691361455, Int.negSucc 86470436, Int.negSucc 2946547295, Int.ofNat 4366032567, Int.negSucc 2190226202, Int.negSucc 1242066308
],
  [
    Int.negSucc 740664094842, Int.ofNat 927183906489, Int.ofNat 186013353811, Int.negSucc 850188016072, Int.ofNat 691230758046, Int.negSucc 174783192445, Int.negSucc 129688239754, Int.ofNat 123668501457,
    Int.negSucc 23317236685, Int.negSucc 21908467609, Int.ofNat 16696755008, Int.negSucc 4461258911, Int.negSucc 103928279, Int.ofNat 454992397, Int.negSucc 163173255, Int.ofNat 33103502,
    Int.negSucc 4267460, Int.ofNat 306355, Int.negSucc 45238, Int.ofNat 11705, Int.ofNat 9033, Int.ofNat 24649, Int.ofNat 3308, Int.negSucc 23042,
    Int.ofNat 4867, Int.ofNat 3849, Int.ofNat 17116, Int.negSucc 3812, Int.negSucc 16628, Int.ofNat 8654, Int.ofNat 657, Int.negSucc 9711,
    Int.negSucc 7619, Int.ofNat 8214, Int.ofNat 15180, Int.negSucc 8720, Int.negSucc 30189, Int.negSucc 821, Int.ofNat 77031, Int.ofNat 70356,
    Int.negSucc 97353, Int.negSucc 278876, Int.ofNat 249287, Int.negSucc 3520455, Int.ofNat 25020615, Int.negSucc 98990834, Int.ofNat 252561804, Int.negSucc 242866225,
    Int.negSucc 748013339, Int.ofNat 3158267606, Int.negSucc 4840106795, Int.ofNat 1851848249, Int.ofNat 5496656311, Int.negSucc 9736841783, Int.ofNat 4842823455, Int.ofNat 3895069856
],
  [
    Int.negSucc 515904622212, Int.ofNat 623485906479, Int.ofNat 170216338845, Int.negSucc 596372360589, Int.ofNat 438864085712, Int.negSucc 81578859186, Int.negSucc 95641304119, Int.ofNat 71763161815,
    Int.negSucc 6199706178, Int.negSucc 16153571328, Int.ofNat 9377137718, Int.negSucc 1589985644, Int.negSucc 582453334, Int.ofNat 421780938, Int.negSucc 126617702, Int.ofNat 23666061,
    Int.negSucc 2886554, Int.ofNat 202062, Int.negSucc 26748, Int.ofNat 6841, Int.ofNat 2724, Int.ofNat 13475, Int.ofNat 2321, Int.negSucc 12239,
    Int.ofNat 3572, Int.negSucc 35, Int.ofNat 8080, Int.ofNat 508, Int.negSucc 9892, Int.ofNat 3835, Int.ofNat 2234, Int.negSucc 5976,
    Int.negSucc 3898, Int.ofNat 5740, Int.ofNat 6422, Int.negSucc 6678, Int.negSucc 13379, Int.ofNat 5666, Int.ofNat 36222, Int.ofNat 19079,
    Int.negSucc 48347, Int.negSucc 110446, Int.ofNat 132398, Int.negSucc 1819783, Int.ofNat 12927881, Int.negSucc 52124872, Int.ofNat 137156924, Int.negSucc 152797489,
    Int.negSucc 320286370, Int.ofNat 1554470340, Int.negSucc 2525197764, Int.ofNat 1191754025, Int.ofNat 2449279811, Int.negSucc 4684428922, Int.ofNat 2332534053, Int.ofNat 2052407176
],
  [
    Int.negSucc 105030237586, Int.ofNat 45714104927, Int.ofNat 182454714440, Int.negSucc 136613815926, Int.negSucc 65570995237, Int.ofNat 129433950828, Int.negSucc 38776798872, Int.negSucc 37662463514,
    Int.ofNat 35250673854, Int.negSucc 6539207654, Int.negSucc 6281037847, Int.ofNat 5193370031, Int.negSucc 1973064330, Int.ofNat 467121323, Int.negSucc 72900683, Int.ofNat 7028517,
    Int.negSucc 274871, Int.negSucc 340, Int.ofNat 12114, Int.negSucc 3249, Int.negSucc 12926, Int.negSucc 10382, Int.ofNat 499, Int.ofNat 11459,
    Int.ofNat 1559, Int.negSucc 10401, Int.negSucc 11793, Int.ofNat 11707, Int.ofNat 3453, Int.negSucc 6758, Int.ofNat 7085, Int.ofNat 1153,
    Int.ofNat 4352, Int.ofNat 1305, Int.negSucc 14023, Int.negSucc 3212, Int.ofNat 26572, Int.ofNat 23973, Int.negSucc 61482, Int.negSucc 109657,
    Int.ofNat 73291, Int.ofNat 305770, Int.negSucc 163713, Int.ofNat 2215530, Int.negSucc 15882554, Int.ofNat 59557218, Int.negSucc 137062514, Int.ofNat 56109413,
    Int.ofNat 720418333, Int.negSucc 2313997689, Int.ofNat 3047362246, Int.negSucc 401645867, Int.negSucc 4859220668, Int.ofNat 7448449856, Int.negSucc 3744287693, Int.negSucc 2260693133
],
  [
    Int.negSucc 533848777526, Int.ofNat 644553675986, Int.ofNat 177259131625, Int.negSucc 617225003050, Int.ofNat 452947993812, Int.negSucc 83312103981, Int.negSucc 99106256844, Int.ofNat 73859236760,
    Int.negSucc 6140352595, Int.negSucc 16737038767, Int.ofNat 9639486285, Int.negSucc 1602899468, Int.negSucc 616889690, Int.ofNat 439358199, Int.negSucc 131379768, Int.ofNat 24505414,
    Int.negSucc 2984131, Int.ofNat 207863, Int.negSucc 27198, Int.ofNat 7507, Int.ofNat 2395, Int.ofNat 13941, Int.ofNat 2070, Int.negSucc 12447,
    Int.ofNat 3951, Int.negSucc 598, Int.ofNat 8511, Int.ofNat 980, Int.negSucc 10680, Int.ofNat 4157, Int.ofNat 2776, Int.negSucc 6476,
    Int.negSucc 3827, Int.ofNat 5681, Int.ofNat 5303, Int.negSucc 6586, Int.negSucc 10216, Int.ofNat 7943, Int.ofNat 28012, Int.ofNat 6035,
    Int.negSucc 35926, Int.negSucc 68719, Int.ofNat 105535, Int.negSucc 1545562, Int.ofNat 10905805, Int.negSucc 44739110, Int.ofNat 121412402, Int.negSucc 153405593,
    Int.negSucc 206002676, Int.ofNat 1220220692, Int.negSucc 2104438024, Int.ofNat 1156572301, Int.ofNat 1752425704, Int.negSucc 3629598477, Int.ofNat 1759180309, Int.ofNat 1846028620
],
  [
    Int.negSucc 629656875952, Int.ofNat 789681907669, Int.ofNat 155471312111, Int.negSucc 722478502615, Int.ofNat 590413690086, Int.negSucc 151229773813, Int.negSucc 109884257104, Int.ofNat 106068234490,
    Int.negSucc 20485482815, Int.negSucc 18559391765, Int.ofNat 14338206770, Int.negSucc 3890901243, Int.negSucc 55155836, Int.ofNat 379957304, Int.negSucc 137869130, Int.ofNat 28101535,
    Int.negSucc 3633054, Int.ofNat 259865, Int.negSucc 38374, Int.ofNat 10721, Int.ofNat 7767, Int.ofNat 21121, Int.ofNat 2275, Int.negSucc 19723,
    Int.ofNat 4413, Int.ofNat 3035, Int.ofNat 14815, Int.negSucc 2904, Int.negSucc 14539, Int.ofNat 7579, Int.ofNat 1009, Int.negSucc 8445,
    Int.negSucc 6304, Int.ofNat 6489, Int.ofNat 11285, Int.negSucc 7068, Int.negSucc 21557, Int.ofNat 2014, Int.ofNat 55748, Int.ofNat 43712,
    Int.negSucc 70874, Int.negSucc 188008, Int.ofNat 195561, Int.negSucc 2719735, Int.ofNat 19297609, Int.negSucc 77596102, Int.ofNat 203391068, Int.negSucc 222298457,
    Int.negSucc 490288034, Int.ofNat 2324952147, Int.negSucc 3733068069, Int.ofNat 1683489745, Int.ofNat 3775166131, Int.negSucc 7065688430, Int.ofNat 3470798579, Int.ofNat 3134288531
]
]

private def cd_HH_l3b_c7_fst_p1 : List (List Int) := [
  [
    Int.negSucc 62230510325, Int.ofNat 3492735105, Int.ofNat 151032686424, Int.negSucc 85345526281, Int.negSucc 83855848642, Int.ofNat 119096111333, Int.negSucc 28563384494, Int.negSucc 37504593949,
    Int.ofNat 31485971454, Int.negSucc 4811590373, Int.negSucc 6104002604, Int.ofNat 4680623118, Int.negSucc 1707889050, Int.ofNat 387529809, Int.negSucc 56881043, Int.ofNat 4805615,
    Int.negSucc 71496, Int.negSucc 13659, Int.ofNat 12721, Int.negSucc 2543, Int.negSucc 11791, Int.negSucc 10003, Int.negSucc 259, Int.ofNat 10974,
    Int.ofNat 1486, Int.negSucc 9680, Int.negSucc 10809, Int.ofNat 10886, Int.ofNat 3243, Int.negSucc 6057, Int.ofNat 6736, Int.ofNat 1165,
    Int.ofNat 4353, Int.ofNat 307, Int.negSucc 14764, Int.negSucc 2080, Int.ofNat 29248, Int.ofNat 24104, Int.negSucc 68469, Int.negSucc 117384,
    Int.ofNat 82870, Int.ofNat 336403, Int.negSucc 177440, Int.ofNat 2428263, Int.negSucc 17426637, Int.ofNat 64800225, Int.negSucc 146638273, Int.ofNat 46708102,
    Int.ofNat 827688338, Int.negSucc 2590632753, Int.ofNat 3357430557, Int.negSucc 354502532, Int.negSucc 5509184795, Int.ofNat 8359205121, Int.negSucc 4244267780, Int.negSucc 2382304384
],
  [
    Int.negSucc 208567419230, Int.ofNat 212244917792, Int.ofNat 141260826438, Int.negSucc 248531087602, Int.ofNat 101473443535, Int.ofNat 38588957019, Int.negSucc 48101793173, Int.ofNat 3380081899,
    Int.ofNat 15383735858, Int.negSucc 8114035937, Int.negSucc 228688289, Int.ofNat 2063053048, Int.negSucc 1144776659, Int.ofNat 357429074, Int.negSucc 74287250, Int.ofNat 10649754,
    Int.negSucc 1012722, Int.ofNat 59121, Int.negSucc 1447, Int.ofNat 1639, Int.negSucc 6017, Int.negSucc 936, Int.ofNat 88, Int.ofNat 2124,
    Int.ofNat 2398, Int.negSucc 6047, Int.negSucc 3008, Int.ofNat 6804, Int.negSucc 2152, Int.negSucc 1782, Int.ofNat 5140, Int.negSucc 1743,
    Int.ofNat 1377, Int.ofNat 1648, Int.negSucc 8029, Int.negSucc 2938, Int.ofNat 17029, Int.ofNat 18470, Int.negSucc 39261, Int.negSucc 79001,
    Int.ofNat 48744, Int.ofNat 215181, Int.negSucc 92360, Int.ofNat 1185170, Int.negSucc 8605910, Int.ofNat 30335474, Int.negSucc 60475890, Int.negSucc 27057896,
    Int.ofNat 536460296, Int.negSucc 1450870209, Int.ofNat 1680152238, Int.ofNat 169951223, Int.negSucc 3381444125, Int.ofNat 4777018773, Int.negSucc 2490168393, Int.negSucc 982246656
],
  [
    Int.negSucc 550599157124, Int.ofNat 706028842485, Int.ofNat 107741356418, Int.negSucc 628848188607, Int.ofNat 545838187790, Int.negSucc 160129087326, Int.negSucc 92378961952, Int.ofNat 102718301447,
    Int.negSucc 24888608224, Int.negSucc 15599949165, Int.ofNat 14096467884, Int.negSucc 4453935761, Int.ofNat 305442170, Int.ofNat 259518593, Int.negSucc 111565483, Int.ofNat 24150168,
    Int.negSucc 3235830, Int.ofNat 233227, Int.negSucc 36269, Int.ofNat 11253, Int.ofNat 8969, Int.ofNat 20987, Int.ofNat 1233, Int.negSucc 19714,
    Int.ofNat 4160, Int.ofNat 3869, Int.ofNat 15740, Int.negSucc 3968, Int.negSucc 14418, Int.ofNat 8340, Int.ofNat 463, Int.negSucc 8215,
    Int.negSucc 6120, Int.ofNat 4994, Int.ofNat 10097, Int.negSucc 5276, Int.negSucc 17525, Int.ofNat 1760, Int.ofNat 44815, Int.ofNat 33207,
    Int.negSucc 54999, Int.negSucc 142901, Int.ofNat 165635, Int.negSucc 2329289, Int.ofNat 16464150, Int.negSucc 67269062, Int.ofNat 181099717, Int.negSucc 220838893,
    Int.negSucc 338659684, Int.ofNat 1872765973, Int.negSucc 3157314084, Int.ofNat 1627365915, Int.ofNat 2831809016, Int.negSucc 5627888080, Int.ofNat 2690207025, Int.ofNat 2843276546
],
  [
    Int.negSucc 20453750526, Int.negSucc 15321909176, Int.ofNat 79600460075, Int.negSucc 31106300986, Int.negSucc 58983023992, Int.ofNat 68726092764, Int.negSucc 13264260680, Int.negSucc 22936762415,
    Int.ofNat 17740099930, Int.negSucc 2226739164, Int.negSucc 3673599704, Int.ofNat 2658949188, Int.negSucc 937679286, Int.ofNat 204705072, Int.negSucc 28248626, Int.ofNat 2025962,
    Int.ofNat 40938, Int.negSucc 15676, Int.ofNat 8623, Int.negSucc 339, Int.negSucc 7060, Int.negSucc 6010, Int.negSucc 1185, Int.ofNat 6699,
    Int.ofNat 1295, Int.negSucc 6293, Int.negSucc 6089, Int.ofNat 7071, Int.ofNat 1372, Int.negSucc 3227, Int.ofNat 4768, Int.ofNat 432,
    Int.ofNat 3023, Int.negSucc 858, Int.negSucc 11898, Int.negSucc 332, Int.ofNat 25418, Int.ofNat 18968, Int.negSucc 60347, Int.negSucc 99929,
    Int.ofNat 74723, Int.ofNat 295717, Int.negSucc 148233, Int.ofNat 2051664, Int.negSucc 14765349, Int.ofNat 53892487, Int.negSucc 117222286, Int.ofNat 11240003,
    Int.ofNat 772573207, Int.negSucc 2292433196, Int.ofNat 2865068061, Int.negSucc 123983779, Int.negSucc 5019325087, Int.ofNat 7441974397, Int.negSucc 3841557871, Int.negSucc 1859610567
],
  [
    Int.ofNat 202489970626, Int.negSucc 312139045104, Int.ofNat 55873699814, Int.ofNat 221488245237, Int.negSucc 300866007858, Int.ofNat 153215239430, Int.ofNat 21561096821, Int.negSucc 71573397849,
    Int.ofNat 32728424862, Int.ofNat 3659327165, Int.negSucc 10487826783, Int.ofNat 5206329837, Int.negSucc 1311253725, Int.ofNat 150979730, Int.ofNat 10580554, Int.negSucc 7456149,
    Int.ofNat 1394012, Int.negSucc 117415, Int.ofNat 26271, Int.negSucc 4641, Int.negSucc 12948, Int.negSucc 16205, Int.negSucc 2335, Int.ofNat 16747,
    Int.ofNat 152, Int.negSucc 10022, Int.negSucc 13979, Int.ofNat 10937, Int.ofNat 7244, Int.negSucc 7299, Int.ofNat 6236, Int.ofNat 3655,
    Int.ofNat 6521, Int.negSucc 3412, Int.negSucc 20420, Int.ofNat 2096, Int.ofNat 42709, Int.ofNat 25107, Int.negSucc 103549, Int.negSucc 152587,
    Int.ofNat 130285, Int.ofNat 474898, Int.negSucc 284906, Int.ofNat 3866513, Int.negSucc 27743790, Int.ofNat 104377020, Int.negSucc 241795701, Int.ofNat 109351492,
    Int.ofNat 1233214568, Int.negSucc 4031093741, Int.ofNat 5395678501, Int.negSucc 897879779, Int.negSucc 8240033396, Int.ofNat 12859902339, Int.negSucc 6575023726, Int.negSucc 3777656126
],
  [
    Int.negSucc 226916956409, Int.ofNat 309557275035, Int.ofNat 10571024199, Int.negSucc 255657331373, Int.ofNat 260394388159, Int.negSucc 99445937031, Int.negSucc 33612310122, Int.ofNat 54282906878,
    Int.negSucc 18625915333, Int.negSucc 5670233388, Int.ofNat 7676404006, Int.negSucc 3096041367, Int.ofNat 549910772, Int.ofNat 19742040, Int.negSucc 35193806, Int.ofNat 9445057,
    Int.negSucc 1403889, Int.ofNat 102376, Int.negSucc 17897, Int.ofNat 7368, Int.ofNat 6132, Int.ofNat 11665, Int.negSucc 763, Int.negSucc 10992,
    Int.ofNat 2294, Int.ofNat 2694, Int.ofNat 9916, Int.negSucc 2969, Int.negSucc 8286, Int.ofNat 5610, Int.ofNat 95, Int.negSucc 4549,
    Int.negSucc 3069, Int.ofNat 922, Int.ofNat 3132, Int.negSucc 832, Int.negSucc 2318, Int.ofNat 2836, Int.ofNat 5622, Int.negSucc 5158,
    Int.negSucc 3582, Int.ofNat 7068, Int.ofNat 42798, Int.negSucc 646494, Int.ofNat 4443143, Int.negSucc 20510407, Int.ofNat 65555074, Int.negSucc 128379855,
    Int.ofNat 83394139, Int.ofNat 266515467, Int.negSucc 805586647, Int.ofNat 881650069, Int.negSucc 110478209, Int.negSucc 635971045, Int.ofNat 149702906, Int.ofNat 1104742532
],
  [
    Int.ofNat 85764626202, Int.negSucc 97072978154, Int.negSucc 40284477105, Int.ofNat 100416768617, Int.negSucc 60424387838, Int.ofNat 1683221390, Int.ofNat 17525100312, Int.negSucc 7713273358,
    Int.negSucc 1946523492, Int.ofNat 2970938045, Int.negSucc 906215506, Int.negSucc 179571331, Int.ofNat 246546556, Int.negSucc 100954714, Int.ofNat 24869121, Int.negSucc 4116130,
    Int.ofNat 456163, Int.negSucc 34700, Int.ofNat 4443, Int.ofNat 1552, Int.negSucc 88, Int.negSucc 1275, Int.negSucc 2167, Int.ofNat 1328,
    Int.ofNat 365, Int.negSucc 768, Int.ofNat 48, Int.ofNat 809, Int.negSucc 91, Int.ofNat 443, Int.ofNat 1038, Int.ofNat 107,
    Int.ofNat 1115, Int.negSucc 2554, Int.negSucc 6160, Int.ofNat 2431, Int.ofNat 15726, Int.ofNat 7538, Int.negSucc 38881, Int.negSucc 55651,
    Int.ofNat 50611, Int.ofNat 182635, Int.negSucc 89116, Int.ofNat 1266948, Int.negSucc 9155268, Int.ofNat 32552132, Int.negSucc 66724057, Int.negSucc 16676546,
    Int.ofNat 538778810, Int.negSucc 1506266460, Int.ofNat 1804773677, Int.ofNat 51648683, Int.negSucc 3388560176, Int.ofNat 4912112570, Int.negSucc 2606982021, Int.negSucc 983203544
],
  [
    Int.ofNat 611436402825, Int.negSucc 806756048576, Int.negSucc 78340274622, Int.ofNat 694152119179, Int.negSucc 649495577253, Int.ofNat 218580887712, Int.ofNat 97288863946, Int.negSucc 128713754340,
    Int.ofNat 37816817585, Int.ofNat 16451171354, Int.negSucc 17961943014, Int.ofNat 6493767209, Int.negSucc 858592855, Int.negSucc 181506833, Int.ofNat 110720113, Int.negSucc 26205282,
    Int.ofNat 3683733, Int.negSucc 278224, Int.ofNat 47666, Int.negSucc 9855, Int.negSucc 15147, Int.negSucc 27025, Int.negSucc 4367, Int.ofNat 26543,
    Int.negSucc 2596, Int.negSucc 10117, Int.negSucc 20526, Int.ofNat 10774, Int.ofNat 15110, Int.negSucc 10414, Int.ofNat 4679, Int.ofNat 8431,
    Int.ofNat 9730, Int.negSucc 8154, Int.negSucc 26244, Int.ofNat 7440, Int.ofNat 54920, Int.ofNat 21852, Int.negSucc 135745, Int.negSucc 174163,
    Int.ofNat 171934, Int.ofNat 580437, Int.negSucc 391482, Int.ofNat 5392706, Int.negSucc 38581133, Int.ofNat 147458285, Int.negSucc 352685075, Int.ofNat 221181254,
    Int.ofNat 1540609501, Int.negSucc 5379889901, Int.ofNat 7500117136, Int.negSucc 1763422811, Int.negSucc 10517485234, Int.ofNat 16989624680, Int.negSucc 8639523115, Int.negSucc 5455672998
]
]

private def cd_HH_l3b_c7_fst_p2 : List (List Int) := [
  [
    Int.ofNat 255913771085, Int.negSucc 289165362749, Int.negSucc 121057039334, Int.ofNat 299633466130, Int.negSucc 179341282022, Int.ofNat 4251593923, Int.ofNat 52279019132, Int.negSucc 22666346113,
    Int.negSucc 5985638226, Int.ofNat 8837771991, Int.negSucc 2632490067, Int.negSucc 575122508, Int.ofNat 747810256, Int.negSucc 303614092, Int.ofNat 74482839, Int.negSucc 12289689,
    Int.ofNat 1356033, Int.negSucc 94166, Int.ofNat 10305, Int.negSucc 73, Int.ofNat 1151, Int.negSucc 3423, Int.negSucc 2805, Int.ofNat 3036,
    Int.negSucc 978, Int.ofNat 937, Int.negSucc 228, Int.negSucc 1407, Int.ofNat 2143, Int.ofNat 539, Int.negSucc 903, Int.ofNat 1577,
    Int.ofNat 1479, Int.negSucc 4321, Int.negSucc 5292, Int.ofNat 4960, Int.ofNat 14469, Int.ofNat 1084, Int.negSucc 38057, Int.negSucc 39626,
    Int.ofNat 52777, Int.ofNat 156746, Int.negSucc 107639, Int.ofNat 1435464, Int.negSucc 10352729, Int.ofNat 38605565, Int.negSucc 87696198, Int.ofNat 30983397,
    Int.ofNat 487684824, Int.negSucc 1555969442, Int.ofNat 2067830107, Int.negSucc 343251526, Int.negSucc 3141603749, Int.ofNat 4923689919, Int.negSucc 2609763971, Int.negSucc 1234809783
],
  [
    Int.ofNat 211470808471, Int.negSucc 200451126220, Int.negSucc 170091734310, Int.ofNat 254806329268, Int.negSucc 74767594603, Int.negSucc 65712969978, Int.ofNat 52354880534, Int.ofNat 6045534623,
    Int.negSucc 22254222341, Int.ofNat 8845150602, Int.ofNat 1706031956, Int.negSucc 3090106027, Int.ofNat 1496925262, Int.negSucc 431596242, Int.ofNat 83884175, Int.negSucc 11203175,
    Int.ofNat 972222, Int.negSucc 58221, Int.ofNat 170, Int.ofNat 2182, Int.ofNat 7461, Int.ofNat 3302, Int.negSucc 2382, Int.negSucc 4115,
    Int.negSucc 1216, Int.ofNat 5792, Int.ofNat 6041, Int.negSucc 6628, Int.negSucc 672, Int.ofNat 3912, Int.negSucc 3871, Int.ofNat 297,
    Int.negSucc 1192, Int.negSucc 3708, Int.ofNat 2745, Int.ofNat 4920, Int.negSucc 1812, Int.negSucc 9609, Int.ofNat 1438, Int.ofNat 20327,
    Int.ofNat 2375, Int.negSucc 26280, Int.ofNat 10161, Int.negSucc 81048, Int.ofNat 542533, Int.negSucc 2902672, Int.ofNat 10603409, Int.negSucc 24759144,
    Int.ofNat 33395676, Int.negSucc 7992288, Int.negSucc 60041795, Int.ofNat 109756794, Int.negSucc 74946021, Int.ofNat 29469330, Int.negSucc 120091681, Int.ofNat 298408365
],
  [
    Int.ofNat 807261785221, Int.negSucc 1013518790788, Int.negSucc 197350869920, Int.ofNat 926099330313, Int.negSucc 759045962240, Int.ofNat 195807079147, Int.ofNat 140673654196, Int.negSucc 136704605644,
    Int.ofNat 26737444036, Int.ofNat 23770224137, Int.negSucc 18502102608, Int.ofNat 5065205133, Int.ofNat 45342885, Int.negSucc 481965183, Int.ofNat 176126405, Int.negSucc 36000763,
    Int.ofNat 4663449, Int.negSucc 337637, Int.ofNat 50675, Int.negSucc 11780, Int.negSucc 10768, Int.negSucc 27347, Int.negSucc 4477, Int.ofNat 25844,
    Int.negSucc 4749, Int.negSucc 5439, Int.negSucc 18918, Int.ofNat 5487, Int.ofNat 17592, Int.negSucc 9413, Int.ofNat 500, Int.ofNat 10259,
    Int.ofNat 8926, Int.negSucc 9712, Int.negSucc 20228, Int.ofNat 10058, Int.ofNat 41933, Int.ofNat 6783, Int.negSucc 106022, Int.negSucc 111595,
    Int.ofNat 135021, Int.ofNat 412479, Int.negSucc 324978, Int.ofNat 4546380, Int.negSucc 32413398, Int.ofNat 126208142, Int.negSucc 312805843, Int.ofNat 254957563,
    Int.ofNat 1119943834, Int.negSucc 4292708207, Int.ofNat 6293375359, Int.negSucc 1988492243, Int.negSucc 7902296122, Int.ofNat 13381114703, Int.negSucc 6745504273, Int.negSucc 4803006876
],
  [
    Int.ofNat 609963873091, Int.negSucc 735600902680, Int.negSucc 204090426195, Int.ofNat 705403815255, Int.negSucc 515907159300, Int.ofNat 93638181045, Int.ofNat 113462701437, Int.negSucc 83847390908,
    Int.ofNat 6624828093, Int.ofNat 19165984176, Int.negSucc 10931934353, Int.ofNat 1774631905, Int.ofNat 724132691, Int.negSucc 505987809, Int.ofNat 150607717, Int.negSucc 28023970,
    Int.ofNat 3407267, Int.negSucc 239203, Int.ofNat 31659, Int.negSucc 7435, Int.negSucc 3207, Int.negSucc 15658, Int.negSucc 3169, Int.ofNat 14316,
    Int.negSucc 3972, Int.negSucc 214, Int.negSucc 9148, Int.negSucc 377, Int.ofNat 11188, Int.negSucc 4216, Int.negSucc 2284, Int.ofNat 6785,
    Int.ofNat 4722, Int.negSucc 7155, Int.negSucc 8828, Int.ofNat 8257, Int.ofNat 19218, Int.negSucc 4678, Int.negSucc 51369, Int.negSucc 35625,
    Int.ofNat 68988, Int.ofNat 172744, Int.negSucc 178227, Int.ofNat 2420392, Int.negSucc 17247772, Int.ofNat 68557291, Int.negSucc 175982518, Int.ofNat 174694126,
    Int.ofNat 501314202, Int.negSucc 2173218588, Int.ofNat 3382162609, Int.negSucc 1391326064, Int.negSucc 3648841753, Int.ofNat 6625542196, Int.negSucc 3344209021, Int.negSucc 2617779086
],
  [
    Int.ofNat 134749185088, Int.negSucc 78558740679, Int.negSucc 197848663923, Int.ofNat 171540552384, Int.ofNat 46149397815, Int.negSucc 130254672764, Int.ofNat 45012848123, Int.ofNat 35506279555,
    Int.negSucc 36273229196, Int.ofNat 7591404471, Int.ofNat 6051199747, Int.negSucc 5310588035, Int.ofNat 2076776428, Int.negSucc 505838692, Int.ofNat 81976455, Int.negSucc 8475227,
    Int.ofNat 429212, Int.negSucc 9450, Int.negSucc 11331, Int.ofNat 2887, Int.ofNat 13340, Int.ofNat 10098, Int.negSucc 525, Int.negSucc 11310,
    Int.negSucc 1864, Int.ofNat 10911, Int.ofNat 11799, Int.negSucc 12290, Int.negSucc 2990, Int.ofNat 6780, Int.negSucc 7588, Int.negSucc 840,
    Int.negSucc 4376, Int.negSucc 1547, Int.ofNat 14623, Int.ofNat 3585, Int.negSucc 27918, Int.negSucc 25791, Int.ofNat 64504, Int.ofNat 116736,
    Int.negSucc 77040, Int.negSucc 324139, Int.ofNat 169639, Int.negSucc 2288969, Int.ofNat 16423575, Int.negSucc 61293927, Int.ofNat 139661991, Int.negSucc 49410447,
    Int.negSucc 766719024, Int.ofNat 2421649199, Int.negSucc 3153830175, Int.ofNat 354972366, Int.ofNat 5138532106, Int.negSucc 7813024040, Int.ofNat 3938709345, Int.ofNat 2304852939
],
  [
    Int.ofNat 515166368737, Int.negSucc 617925627182, Int.negSucc 178459786275, Int.ofNat 596375291193, Int.negSucc 429328083660, Int.ofNat 73089515269, Int.ofNat 96589458559, Int.negSucc 68649991717,
    Int.ofNat 4100519698, Int.ofNat 16308425220, Int.negSucc 8888839387, Int.ofNat 1269499955, Int.ofNat 688380103, Int.negSucc 443103120, Int.ofNat 129143134, Int.negSucc 23757870,
    Int.ofNat 2863577, Int.negSucc 197317, Int.ofNat 24983, Int.negSucc 7628, Int.negSucc 1426, Int.negSucc 12779, Int.negSucc 1527, Int.ofNat 11196,
    Int.negSucc 4132, Int.ofNat 1543, Int.negSucc 7637, Int.negSucc 2017, Int.ofNat 10396, Int.negSucc 3773, Int.negSucc 3532, Int.ofNat 6330,
    Int.ofNat 3201, Int.negSucc 5071, Int.negSucc 2665, Int.ofNat 6127, Int.ofNat 4139, Int.negSucc 11547, Int.negSucc 13227, Int.ofNat 16348,
    Int.ofNat 17047, Int.negSucc 1430, Int.negSucc 69111, Int.ofNat 1041788, Int.negSucc 7274576, Int.ofNat 31536554, Int.negSucc 92948499, Int.ofNat 152036586,
    Int.ofNat 12223656, Int.negSucc 649713083, Int.ofNat 1393534838, Int.negSucc 1126790435, Int.negSucc 507273196, Int.ofNat 1781892975, Int.negSucc 794050127, Int.negSucc 1410810665
],
  [
    Int.ofNat 458169616779, Int.negSucc 578765615689, Int.negSucc 105557553378, Int.ofNat 524907780422, Int.negSucc 437531293322, Int.ofNat 117543081902, Int.ofNat 78933200995, Int.negSucc 79844727800,
    Int.ofNat 16785880531, Int.ofNat 13325358587, Int.negSucc 10845908266, Int.ofNat 3111725634, Int.negSucc 54456131, Int.negSucc 256995751, Int.ofNat 97907675, Int.negSucc 20333344,
    Int.ofNat 2658647, Int.negSucc 188605, Int.ofNat 27997, Int.negSucc 9389, Int.negSucc 5927, Int.negSucc 15976, Int.negSucc 614, Int.ofNat 14819,
    Int.negSucc 3765, Int.negSucc 1806, Int.negSucc 11634, Int.ofNat 1636, Int.ofNat 11600, Int.negSucc 6166, Int.negSucc 1530, Int.ofNat 6661,
    Int.ofNat 4334, Int.negSucc 3784, Int.negSucc 5296, Int.ofNat 4371, Int.ofNat 7933, Int.negSucc 6336, Int.negSucc 21730, Int.negSucc 1650,
    Int.ofNat 27265, Int.ofNat 42499, Int.negSucc 104694, Int.ofNat 1431226, Int.negSucc 10062996, Int.ofNat 42961033, Int.negSucc 123476786, Int.ofNat 187322820,
    Int.ofNat 77016655, Int.negSucc 978295298, Int.ofNat 1930780494, Int.negSucc 1380017861, Int.negSucc 1031291416, Int.ofNat 2773187124, Int.negSucc 1253379788, Int.negSucc 1921564705
],
  [
    Int.negSucc 266291547472, Int.ofNat 392704341743, Int.negSucc 41115781850, Int.negSucc 294599230629, Int.ofNat 361739640011, Int.negSucc 169517770830, Int.negSucc 32574392766, Int.ofNat 82676717245,
    Int.negSucc 35047856310, Int.negSucc 5521260641, Int.ofNat 11997589027, Int.negSucc 5638286096, Int.ofNat 1318261086, Int.negSucc 115060282, Int.negSucc 24232726, Int.ofNat 10288828,
    Int.negSucc 1764235, Int.ofNat 144340, Int.negSucc 30308, Int.ofNat 5585, Int.ofNat 13666, Int.ofNat 18584, Int.ofNat 2729, Int.negSucc 18838,
    Int.ofNat 263, Int.ofNat 10326, Int.ofNat 15782, Int.negSucc 11448, Int.negSucc 8934, Int.ofNat 8269, Int.negSucc 6296, Int.negSucc 4683,
    Int.negSucc 7273, Int.ofNat 4259, Int.ofNat 22195, Int.negSucc 2761, Int.negSucc 46005, Int.negSucc 26029, Int.ofNat 111018, Int.ofNat 161803,
    Int.negSucc 137333, Int.negSucc 504547, Int.ofNat 295725, Int.negSucc 4146459, Int.ofNat 29695254, Int.negSucc 111579320, Int.ofNat 258300856, Int.negSucc 116339836,
    Int.negSucc 1317790041, Int.ofNat 4301419389, Int.negSucc 5744640978, Int.ofNat 922072696, Int.ofNat 8844697330, Int.negSucc 13761552869, Int.ofNat 7013364908, Int.ofNat 4073442304
]
]

private def cd_HH_l3b_c7_fst_p3 : List (List Int) := [
  [
    Int.negSucc 341652105403, Int.ofNat 438307760905, Int.ofNat 66502333174, Int.negSucc 390232468362, Int.ofNat 339113718913, Int.negSucc 99659505723, Int.negSucc 57364505996, Int.ofNat 63895873137,
    Int.negSucc 15507058497, Int.negSucc 9704713955, Int.ofNat 8783729535, Int.negSucc 2782150771, Int.ofNat 194971395, Int.ofNat 159999835, Int.negSucc 69112411, Int.ofNat 14984473,
    Int.negSucc 2011571, Int.ofNat 152113, Int.negSucc 24994, Int.ofNat 3241, Int.ofNat 7179, Int.ofNat 12949, Int.ofNat 3595, Int.negSucc 13017,
    Int.ofNat 817, Int.ofNat 5411, Int.ofNat 8873, Int.negSucc 5464, Int.negSucc 6349, Int.ofNat 4084, Int.negSucc 2942, Int.negSucc 3589,
    Int.negSucc 5221, Int.ofNat 5543, Int.ofNat 16482, Int.negSucc 5405, Int.negSucc 37217, Int.negSucc 15351, Int.ofNat 93177, Int.ofNat 122069,
    Int.negSucc 122505, Int.negSucc 410161, Int.ofNat 267847, Int.negSucc 3544459, Int.ofNat 25488696, Int.negSucc 96128069, Int.ofNat 223435764, Int.negSucc 105591397,
    Int.negSucc 1124566612, Int.ofNat 3710967132, Int.negSucc 5015807320, Int.ofNat 943992875, Int.ofNat 7441735282, Int.negSucc 11754550934, Int.ofNat 6083624535, Int.ofNat 3358680252
],
  [
    Int.ofNat 18627876578, Int.negSucc 80471645144, Int.ofNat 99345856963, Int.ofNat 10647889217, Int.negSucc 126390063174, Int.ofNat 107210134594, Int.negSucc 10376155861, Int.negSucc 39880804285,
    Int.ofNat 26297737391, Int.negSucc 1755176735, Int.negSucc 6174441127, Int.ofNat 3992169926, Int.negSucc 1302012749, Int.ofNat 256816133, Int.negSucc 29060362, Int.ofNat 725128,
    Int.ofNat 326284, Int.negSucc 33430, Int.ofNat 12453, Int.negSucc 5363, Int.negSucc 9323, Int.negSucc 9663, Int.ofNat 1345, Int.ofNat 10094,
    Int.negSucc 293, Int.negSucc 6312, Int.negSucc 9932, Int.ofNat 6832, Int.ofNat 5045, Int.negSucc 5737, Int.ofNat 3156, Int.ofNat 2281,
    Int.ofNat 3114, Int.ofNat 1185, Int.negSucc 6194, Int.negSucc 1892, Int.ofNat 9240, Int.ofNat 7874, Int.negSucc 21715, Int.negSucc 34140,
    Int.ofNat 26161, Int.ofNat 94259, Int.negSucc 89687, Int.ofNat 1077279, Int.negSucc 7664290, Int.ofNat 31593766, Int.negSucc 85655977, Int.ofNat 105828733,
    Int.ofNat 153555359, Int.negSucc 868926590, Int.ofNat 1471683856, Int.negSucc 765374221, Int.negSucc 1306757867, Int.ofNat 2599527892, Int.negSucc 1206598629, Int.negSucc 1399641219
],
  [
    Int.negSucc 817505106597, Int.ofNat 991931339637, Int.ofNat 262551121691, Int.negSucc 944314213208, Int.ofNat 702974306142, Int.negSucc 136329352218, Int.negSucc 150669695899, Int.ofNat 116273885896,
    Int.negSucc 11582362693, Int.negSucc 25458768137, Int.ofNat 15266957662, Int.negSucc 2790486333, Int.negSucc 832324403, Int.ofNat 649774216, Int.negSucc 198349938, Int.ofNat 37396588,
    Int.negSucc 4590940, Int.ofNat 326489, Int.negSucc 44660, Int.ofNat 8859, Int.ofNat 5851, Int.ofNat 21962, Int.ofNat 5349, Int.negSucc 20505,
    Int.ofNat 4596, Int.ofNat 2158, Int.ofNat 12968, Int.negSucc 1507, Int.negSucc 14471, Int.ofNat 5835, Int.ofNat 1334, Int.negSucc 8745,
    Int.negSucc 7260, Int.ofNat 10545, Int.ofNat 16921, Int.negSucc 11718, Int.negSucc 38011, Int.negSucc 1817, Int.ofNat 98733, Int.ofNat 95128,
    Int.negSucc 131469, Int.negSucc 378189, Int.ofNat 311958, Int.negSucc 4216212, Int.ofNat 30159439, Int.negSucc 117098419, Int.ofNat 288178697, Int.negSucc 224518659,
    Int.negSucc 1079704671, Int.ofNat 4064517407, Int.negSucc 5924731424, Int.ofNat 1847688342, Int.ofNat 7460907963, Int.negSucc 12624018829, Int.ofNat 6459808688, Int.ofNat 4291537047
],
  [
    Int.negSucc 658400144115, Int.ofNat 829057102833, Int.ofNat 156518031585, Int.negSucc 754845046428, Int.ofNat 623713714880, Int.negSucc 164105334705, Int.negSucc 114121779454, Int.ofNat 113054686706,
    Int.negSucc 22912466118, Int.negSucc 19277714169, Int.ofNat 15330240346, Int.negSucc 4295057964, Int.ofNat 18376375, Int.ofNat 381678954, Int.negSucc 142233218, Int.ofNat 29293810,
    Int.negSucc 3811507, Int.ofNat 273587, Int.negSucc 40757, Int.ofNat 11296, Int.ofNat 8283, Int.ofNat 22909, Int.ofNat 2517, Int.negSucc 21149,
    Int.ofNat 4636, Int.ofNat 3289, Int.ofNat 16489, Int.negSucc 3598, Int.negSucc 15914, Int.ofNat 8580, Int.ofNat 753, Int.negSucc 9307,
    Int.negSucc 6867, Int.ofNat 6992, Int.ofNat 12819, Int.negSucc 7117, Int.negSucc 23913, Int.ofNat 313, Int.ofNat 59838, Int.ofNat 51955,
    Int.negSucc 71072, Int.negSucc 206961, Int.ofNat 183505, Int.negSucc 2803249, Int.ofNat 19807759, Int.negSucc 78732755, Int.ofNat 203240749, Int.negSucc 207779800,
    Int.negSucc 546809010, Int.ofNat 2422148837, Int.negSucc 3771961625, Int.ofNat 1509416319, Int.ofNat 4182952374, Int.negSucc 7492056854, Int.ofNat 3653581261, Int.ofNat 3219998872
],
  [
    Int.negSucc 477093967807, Int.ofNat 485503353434, Int.ofNat 323160843262, Int.negSucc 568563339155, Int.ofNat 232124855768, Int.ofNat 88341806746, Int.negSucc 110107385143, Int.ofNat 7748121715,
    Int.ofNat 35216907507, Int.negSucc 18587972710, Int.negSucc 510729447, Int.ofNat 4715993695, Int.negSucc 2618195041, Int.ofNat 817585366, Int.negSucc 169938032, Int.ofNat 24366349,
    Int.negSucc 2320149, Int.ofNat 142816, Int.negSucc 6149, Int.negSucc 106, Int.negSucc 11233, Int.negSucc 2857, Int.ofNat 2984, Int.ofNat 3951,
    Int.ofNat 3454, Int.negSucc 9943, Int.negSucc 8824, Int.ofNat 12516, Int.negSucc 1069, Int.negSucc 6007, Int.ofNat 8334, Int.negSucc 1549,
    Int.ofNat 1752, Int.ofNat 5981, Int.negSucc 8130, Int.negSucc 9455, Int.ofNat 10789, Int.ofNat 26250, Int.negSucc 16341, Int.negSucc 74175,
    Int.ofNat 2278, Int.ofNat 137555, Int.ofNat 27675, Int.ofNat 132090, Int.negSucc 789927, Int.negSucc 518487, Int.ofNat 15677602, Int.negSucc 86547127,
    Int.ofNat 240318967, Int.negSucc 313975511, Int.negSucc 46449285, Int.ofNat 895334559, Int.negSucc 1609653967, Int.ofNat 1474906299, Int.negSucc 603344591, Int.negSucc 173430332
],
  [
    Int.ofNat 252189423773, Int.negSucc 330456227436, Int.negSucc 36506650443, Int.ofNat 286780682672, Int.negSucc 263522094926, Int.ofNat 85973628472, Int.ofNat 40737109494, Int.negSucc 51627742506,
    Int.ofNat 14544142866, Int.ofNat 6900784643, Int.negSucc 7188200128, Int.ofNat 2525522788, Int.negSucc 302214059, Int.negSucc 85594559, Int.ofNat 47002774, Int.negSucc 10875952,
    Int.ofNat 1514190, Int.negSucc 120900, Int.ofNat 22009, Int.negSucc 227, Int.negSucc 8623, Int.negSucc 9874, Int.negSucc 4432, Int.ofNat 11477,
    Int.ofNat 937, Int.negSucc 7911, Int.negSucc 5867, Int.ofNat 7045, Int.ofNat 1956, Int.negSucc 1948, Int.ofNat 5079, Int.ofNat 752,
    Int.ofNat 5193, Int.negSucc 5386, Int.negSucc 20153, Int.ofNat 5939, Int.ofNat 49321, Int.ofNat 23454, Int.negSucc 126977, Int.negSucc 171971,
    Int.ofNat 180192, Int.ofNat 580057, Int.negSucc 410618, Int.ofNat 4782990, Int.negSucc 34711801, Int.ofNat 131098592, Int.negSucc 303206329, Int.ofNat 132788908,
    Int.ofNat 1579469633, Int.negSucc 5173034850, Int.ofNat 7001887349, Int.negSucc 1400783722, Int.negSucc 10181478125, Int.ofNat 16207452716, Int.negSucc 8542302334, Int.negSucc 4325110403
],
  [
    Int.negSucc 986358451662, Int.ofNat 1206166918789, Int.ofNat 299732798745, Int.negSucc 1137557601673, Int.ofNat 866002420256, Int.negSucc 181369862931, Int.negSucc 179494918416, Int.ofNat 146291891716,
    Int.negSucc 18203137922, Int.negSucc 30317710565, Int.ofNat 19351813944, Int.negSucc 3999131392, Int.negSucc 791128999, Int.ofNat 740103786, Int.negSucc 233885925, Int.ofNat 44865199,
    Int.negSucc 5575592, Int.ofNat 396638, Int.negSucc 55846, Int.ofNat 12387, Int.ofNat 10056, Int.ofNat 26758, Int.ofNat 5306, Int.negSucc 26413,
    Int.ofNat 5525, Int.ofNat 4631, Int.ofNat 15377, Int.negSucc 2223, Int.negSucc 16408, Int.ofNat 6577, Int.ofNat 1577, Int.negSucc 9415,
    Int.negSucc 8805, Int.ofNat 11311, Int.ofNat 18561, Int.negSucc 14409, Int.negSucc 43608, Int.ofNat 2028, Int.ofNat 120662, Int.ofNat 102029,
    Int.negSucc 180542, Int.negSucc 448446, Int.ofNat 495969, Int.negSucc 5649571, Int.ofNat 40725932, Int.negSucc 162818812, Int.ofNat 418254322, Int.negSucc 412406411,
    Int.negSucc 1215617356, Int.ofNat 5255515439, Int.negSucc 8228521254, Int.ofNat 3549510898, Int.ofNat 8498386839, Int.negSucc 15743044092, Int.ofNat 8125459996, Int.ofNat 5935838130
],
  [
    Int.ofNat 1387620992804, Int.negSucc 1667378322684, Int.negSucc 475352714417, Int.ofNat 1605959129477, Int.negSucc 1162114162389, Int.ofNat 202021121406, Int.ofNat 259680703213, Int.negSucc 186877074478,
    Int.ofNat 12305756364, Int.ofNat 43887995515, Int.negSucc 24279201302, Int.ofNat 3631224706, Int.ofNat 1784799449, Int.negSucc 1179451599, Int.ofNat 346144931, Int.negSucc 63926298,
    Int.ofNat 7734385, Int.negSucc 554261, Int.ofNat 75765, Int.negSucc 9877, Int.negSucc 11037, Int.negSucc 33169, Int.negSucc 11992, Int.ofNat 33159,
    Int.negSucc 5489, Int.negSucc 6782, Int.negSucc 16053, Int.ofNat 3565, Int.ofNat 17901, Int.negSucc 5376, Int.ofNat 300, Int.ofNat 10685,
    Int.ofNat 12764, Int.negSucc 20008, Int.negSucc 36617, Int.ofNat 23874, Int.ofNat 90871, Int.ofNat 15096, Int.negSucc 241734, Int.negSucc 258461,
    Int.ofNat 347521, Int.ofNat 993752, Int.negSucc 833027, Int.ofNat 9955367, Int.negSucc 71910865, Int.ofNat 277569563, Int.negSucc 670983751, Int.ofNat 455924159,
    Int.ofNat 2813458619, Int.negSucc 10114735815, Int.ofNat 14473253307, Int.negSucc 4220018662, Int.negSucc 18646581104, Int.ofNat 31231619216, Int.negSucc 16351660373, Int.negSucc 9525486302
]
]

private def cd_HH_l3b_c7_fst_p4 : List (List Int) := [
  [
    Int.negSucc 346531424765, Int.ofNat 333063541486, Int.ofNat 270365569738, Int.negSucc 416669818612, Int.ofNat 131268208030, Int.ofNat 99414062594, Int.negSucc 84681203131, Int.negSucc 6960009584,
    Int.ofNat 34399505418, Int.negSucc 14304504112, Int.negSucc 2335858792, Int.ofNat 4752751213, Int.negSucc 2348307016, Int.ofNat 685705436, Int.negSucc 134795124, Int.ofNat 18237810,
    Int.negSucc 1615361, Int.ofNat 103196, Int.negSucc 4342, Int.negSucc 5920, Int.negSucc 6555, Int.negSucc 7279, Int.ofNat 5341, Int.ofNat 4850,
    Int.negSucc 205, Int.negSucc 3371, Int.negSucc 13936, Int.ofNat 8161, Int.ofNat 7522, Int.negSucc 10062, Int.ofNat 3215, Int.ofNat 4135,
    Int.ofNat 899, Int.ofNat 6507, Int.ofNat 2516, Int.negSucc 11702, Int.negSucc 21889, Int.ofNat 6567, Int.ofNat 74063, Int.ofNat 54301,
    Int.negSucc 148081, Int.negSucc 304191, Int.ofNat 401622, Int.negSucc 3268225, Int.ofNat 24390467, Int.negSucc 96539558, Int.ofNat 238129565, Int.negSucc 182323629,
    Int.negSucc 940478494, Int.ofNat 3577586756, Int.negSucc 5404359482, Int.ofNat 2226177261, Int.ofNat 5621387792, Int.negSucc 10386153122, Int.ofNat 5881507871, Int.ofNat 2622146015
],
  [
    Int.ofNat 1903494317234, Int.negSucc 2156818400453, Int.negSucc 889426886381, Int.ofNat 2227375200167, Int.negSucc 1345339582626, Int.ofNat 42628803309, Int.ofNat 387167732468, Int.negSucc 172385347035,
    Int.negSucc 41741193963, Int.ofNat 65403973941, Int.negSucc 20142158016, Int.negSucc 3881995990, Int.ofNat 5427092745, Int.negSucc 2230264374, Int.ofNat 550507840, Int.negSucc 91242004,
    Int.ofNat 10108372, Int.negSucc 692831, Int.ofNat 76111, Int.negSucc 6650, Int.ofNat 4681, Int.negSucc 23064, Int.negSucc 15788, Int.ofNat 23287,
    Int.negSucc 8626, Int.ofNat 5959, Int.ofNat 1668, Int.negSucc 14197, Int.ofNat 13504, Int.ofNat 6357, Int.negSucc 10430, Int.ofNat 9072,
    Int.ofNat 8918, Int.negSucc 26622, Int.negSucc 23599, Int.ofNat 36632, Int.ofNat 76387, Int.negSucc 20260, Int.negSucc 226079, Int.negSucc 163085,
    Int.ofNat 372444, Int.ofNat 845737, Int.negSucc 970662, Int.ofNat 10167093, Int.negSucc 74038139, Int.ofNat 292302855, Int.negSucc 730636495, Int.ofNat 619856442,
    Int.ofNat 2574521838, Int.negSucc 10165656353, Int.ofNat 15404443699, Int.negSucc 6071360252, Int.negSucc 16811917183, Int.ofNat 30364004465, Int.negSucc 16292423813, Int.negSucc 9533859352
],
  [
    Int.negSucc 1639970120428, Int.ofNat 1942016261568, Int.ofNat 613827455547, Int.negSucc 1903375753237, Int.ofNat 1318925261797, Int.negSucc 187339406474, Int.negSucc 313716908055, Int.ofNat 202464734432,
    Int.negSucc 1683902915, Int.negSucc 53020590215, Int.ofNat 25814909405, Int.negSucc 2350485680, Int.negSucc 2762001966, Int.ofNat 1528123492, Int.negSucc 425682605, Int.ofNat 76336577,
    Int.negSucc 9036987, Int.ofNat 649418, Int.negSucc 87725, Int.ofNat 5641, Int.ofNat 14309, Int.ofNat 31690, Int.ofNat 16925, Int.negSucc 35795,
    Int.ofNat 3702, Int.ofNat 11628, Int.ofNat 8627, Int.negSucc 3591, Int.negSucc 10811, Int.negSucc 1206, Int.negSucc 2356, Int.negSucc 5979,
    Int.negSucc 14691, Int.ofNat 25185, Int.ofNat 48802, Int.negSucc 33837, Int.negSucc 133275, Int.negSucc 25203, Int.ofNat 367573, Int.ofNat 395970,
    Int.negSucc 570120, Int.negSucc 1550276, Int.ofNat 1430028, Int.negSucc 15272432, Int.ofNat 111209095, Int.negSucc 431960200, Int.ofNat 1049268237, Int.negSucc 732743656,
    Int.negSucc 4344210939, Int.ofNat 15806964905, Int.negSucc 22896361917, Int.ofNat 7317154715, Int.ofNat 28167895228, Int.negSucc 48125138273, Int.ofNat 25604577064, Int.ofNat 14200728176
],
  [
    Int.ofNat 3103903715411, Int.negSucc 3670411005089, Int.negSucc 1171084004584, Int.ofNat 3603238946250, Int.negSucc 2486390605402, Int.ofNat 345494423188, Int.ofNat 594747618044, Int.negSucc 379816483268,
    Int.ofNat 948193659, Int.ofNat 100469637215, Int.negSucc 48297663004, Int.ofNat 4087115318, Int.ofNat 5347088523, Int.negSucc 2916580777, Int.ofNat 808649004, Int.negSucc 144602166,
    Int.ofNat 17071719, Int.negSucc 1201061, Int.ofNat 155222, Int.negSucc 23293, Int.negSucc 17218, Int.negSucc 61889, Int.negSucc 22790, Int.ofNat 63737,
    Int.negSucc 13993, Int.negSucc 7841, Int.negSucc 22558, Int.negSucc 4147, Int.ofNat 33705, Int.negSucc 4154, Int.negSucc 7503, Int.ofNat 19847,
    Int.ofNat 22828, Int.negSucc 40447, Int.negSucc 57242, Int.ofNat 54693, Int.ofNat 155370, Int.negSucc 6845, Int.negSucc 441499, Int.negSucc 383927,
    Int.ofNat 697110, Int.ofNat 1710844, Int.negSucc 1853453, Int.ofNat 19854095, Int.negSucc 144125462, Int.ofNat 570674596, Int.negSucc 1436090684, Int.ofNat 1265319369,
    Int.ofNat 4838700594, Int.negSucc 19457875014, Int.ofNat 29639559974, Int.negSucc 11775107260, Int.negSucc 32284746984, Int.ofNat 58320762501, Int.negSucc 30805665463, Int.negSucc 19504889735
],
  [
    Int.negSucc 3530143937365, Int.ofNat 4159752323316, Int.ofNat 1358686994918, Int.negSucc 4100898206734, Int.ofNat 2799826618243, Int.negSucc 366397094301, Int.negSucc 680052213075, Int.ofNat 422551585619,
    Int.ofNat 5574256764, Int.negSucc 114904602474, Int.ofNat 53471742055, Int.negSucc 3656504003, Int.negSucc 6415913425, Int.ofNat 3386000478, Int.negSucc 928231690, Int.ofNat 164867176,
    Int.negSucc 19364392, Int.ofNat 1370190, Int.negSucc 177417, Int.ofNat 19648, Int.ofNat 20079, Int.ofNat 67571, Int.ofNat 30397, Int.negSucc 71226,
    Int.ofNat 13146, Int.ofNat 12180, Int.ofNat 21295, Int.ofNat 2064, Int.negSucc 32640, Int.ofNat 1230, Int.ofNat 4538, Int.negSucc 19325,
    Int.negSucc 27266, Int.ofNat 49803, Int.ofNat 78512, Int.negSucc 66198, Int.negSucc 213958, Int.negSucc 13923, Int.ofNat 596881, Int.ofNat 579127,
    Int.negSucc 927227, Int.negSucc 2410707, Int.ofNat 2368189, Int.negSucc 25653156, Int.ofNat 186387496, Int.negSucc 729459671, Int.ofNat 1798591200, Int.negSucc 1398360343,
    Int.negSucc 6842899836, Int.ofNat 25897619355, Int.negSucc 38282003184, Int.ofNat 13426631374, Int.ofNat 44955389795, Int.negSucc 78436240471, Int.ofNat 41573032031, Int.ofNat 24437415332
],
  [
    Int.ofNat 2711505647133, Int.negSucc 3074397154150, Int.negSucc 1263260385618, Int.ofNat 3172453161101, Int.negSucc 1920288083775, Int.ofNat 64419847817, Int.ofNat 550983359261, Int.negSucc 246853921120,
    Int.negSucc 58532992270, Int.ofNat 93070274172, Int.negSucc 28889777191, Int.negSucc 5393781693, Int.ofNat 7684714836, Int.negSucc 3167453500, Int.ofNat 783009794, Int.negSucc 129924918,
    Int.ofNat 14414711, Int.negSucc 996590, Int.ofNat 113956, Int.negSucc 5500, Int.negSucc 2146, Int.negSucc 28574, Int.negSucc 24640, Int.ofNat 35374,
    Int.negSucc 8701, Int.negSucc 1154, Int.ofNat 10407, Int.negSucc 16730, Int.ofNat 7819, Int.ofNat 15936, Int.negSucc 10265, Int.ofNat 4768,
    Int.ofNat 13987, Int.negSucc 38349, Int.negSucc 43458, Int.ofNat 58469, Int.ofNat 146951, Int.negSucc 16624, Int.negSucc 443076, Int.negSucc 364729,
    Int.ofNat 767335, Int.ofNat 1750089, Int.negSucc 2086278, Int.ofNat 20019416, Int.negSucc 146718159, Int.ofNat 582942516, Int.negSucc 1465498415, Int.ofNat 1275867554,
    Int.ofNat 5048920160, Int.negSucc 20240094382, Int.ofNat 30995847872, Int.negSucc 12873128292, Int.negSucc 32487651778, Int.ofNat 59775552264, Int.negSucc 32342131666, Int.negSucc 18668132188
],
  [
    Int.negSucc 4494167802886, Int.ofNat 5152377448736, Int.ofNat 1990513723874, Int.negSucc 5247505143953, Int.ofNat 3290986546078, Int.negSucc 208846449232, Int.negSucc 899682093793, Int.ofNat 445652842428,
    Int.ofNat 71485771262, Int.negSucc 151966238046, Int.ofNat 53594774874, Int.ofNat 5088352688, Int.negSucc 11441865843, Int.ofNat 4983575385, Int.negSucc 1264869619, Int.ofNat 213787642,
    Int.negSucc 24100237, Int.ofNat 1665353, Int.negSucc 194019, Int.ofNat 19987, Int.ofNat 3779, Int.ofNat 60727, Int.ofNat 35894, Int.negSucc 65937,
    Int.ofNat 18880, Int.negSucc 2321, Int.ofNat 540, Int.ofNat 25633, Int.negSucc 29802, Int.negSucc 13699, Int.ofNat 19732, Int.negSucc 18452,
    Int.negSucc 24250, Int.ofNat 60476, Int.ofNat 63499, Int.negSucc 87725, Int.negSucc 202858, Int.ofNat 39435, Int.ofNat 607206, Int.ofNat 461067,
    Int.negSucc 1027868, Int.negSucc 2311929, Int.ofNat 2796373, Int.negSucc 27906990, Int.ofNat 203728045, Int.negSucc 811362695, Int.ofNat 2053568240, Int.negSucc 1863291064,
    Int.negSucc 6736844201, Int.ofNat 27627532432, Int.negSucc 42668902387, Int.ofNat 18130455280, Int.ofNat 44090917504, Int.negSucc 81698250886, Int.ofNat 43854986276, Int.ofNat 26670934888
],
  [
    Int.ofNat 4243596729202, Int.negSucc 4950904261875, Int.negSucc 1723407168610, Int.ofNat 4938887028227, Int.negSucc 3271148519289, Int.ofNat 351456179582, Int.ofNat 829147099778, Int.negSucc 476027144190,
    Int.negSucc 28938387454, Int.ofNat 140068184458, Int.negSucc 59262171639, Int.ofNat 1024390463, Int.ofNat 8844758415, Int.negSucc 4302957886, Int.ofNat 1144570106, Int.negSucc 199539646,
    Int.ofNat 23092998, Int.negSucc 1625302, Int.ofNat 206066, Int.negSucc 19357, Int.negSucc 23657, Int.negSucc 68429, Int.negSucc 36647, Int.ofNat 78492,
    Int.negSucc 13901, Int.negSucc 15920, Int.negSucc 9272, Int.negSucc 8465, Int.ofNat 25701, Int.ofNat 9735, Int.negSucc 7298, Int.ofNat 14269,
    Int.ofNat 29769, Int.negSucc 58521, Int.negSucc 87177, Int.ofNat 85756, Int.ofNat 258616, Int.ofNat 2516, Int.negSucc 751362, Int.negSucc 685878,
    Int.ofNat 1244043, Int.ofNat 3018254, Int.negSucc 3342288, Int.ofNat 33431000, Int.negSucc 244140508, Int.ofNat 966497051, Int.negSucc 2420730378, Int.ofNat 2065168683,
    Int.ofNat 8482810750, Int.negSucc 33585365808, Int.ofNat 50971511951, Int.negSucc 20247627278, Int.negSucc 55285563602, Int.ofNat 100052609841, Int.negSucc 53549758812, Int.negSucc 31825044174
]
]

private def cd_HH_l3b_c7_fst_p5 : List (List Int) := [
  [
    Int.negSucc 5371407502564, Int.ofNat 6269297689575, Int.ofNat 2176620747214, Int.negSucc 6250833139921, Int.ofNat 4145442602152, Int.negSucc 449743646147, Int.negSucc 1048657756504, Int.ofNat 604158791570,
    Int.ofNat 35380357686, Int.negSucc 177105990726, Int.ofNat 75235578280, Int.negSucc 1463007525, Int.negSucc 11137587082, Int.ofNat 5434447505, Int.negSucc 1447231954, Int.ofNat 252485414,
    Int.negSucc 29230658, Int.ofNat 2036967, Int.negSucc 253544, Int.ofNat 35690, Int.ofNat 23894, Int.ofNat 88573, Int.ofNat 38314, Int.negSucc 97317,
    Int.ofNat 23199, Int.ofNat 10042, Int.ofNat 16896, Int.ofNat 19076, Int.negSucc 42757, Int.negSucc 7223, Int.ofNat 18726, Int.negSucc 24376,
    Int.negSucc 33801, Int.ofNat 67487, Int.ofNat 81347, Int.negSucc 101116, Int.negSucc 248640, Int.ofNat 42594, Int.ofNat 748381, Int.ofNat 568965,
    Int.negSucc 1280318, Int.negSucc 2836761, Int.ofNat 3611345, Int.negSucc 35376339, Int.ofNat 258257690, Int.negSucc 1037420971, Int.ofNat 2662372803, Int.negSucc 2594344261,
    Int.negSucc 7978799208, Int.ofNat 34323486241, Int.negSucc 54134341073, Int.ofNat 24683601341, Int.ofNat 52865548668, Int.negSucc 100680160488, Int.ofNat 53814624318, Int.ofNat 34804956552
],
  [
    Int.ofNat 5859567773171, Int.negSucc 6823981889358, Int.negSucc 2401893427395, Int.ofNat 6821783630232, Int.negSucc 4493437182261, Int.ofNat 463450881643, Int.ofNat 1147608337173, Int.negSucc 649377478545,
    Int.negSucc 45395153667, Int.ofNat 193827718943, Int.negSucc 80563295147, Int.ofNat 574624590, Int.ofNat 12493612960, Int.negSucc 5999080873, Int.ofNat 1587510868, Int.negSucc 275844875,
    Int.ofNat 31830755, Int.negSucc 2218916, Int.ofNat 274762, Int.negSucc 35727, Int.negSucc 24297, Int.negSucc 94287, Int.negSucc 43604, Int.ofNat 104000,
    Int.negSucc 24423, Int.negSucc 10660, Int.negSucc 15632, Int.negSucc 21105, Int.ofNat 44321, Int.ofNat 9754, Int.negSucc 19687, Int.ofNat 25450,
    Int.ofNat 36813, Int.negSucc 75256, Int.negSucc 92313, Int.ofNat 111834, Int.ofNat 281879, Int.negSucc 40235, Int.negSucc 842535, Int.negSucc 662073,
    Int.ofNat 1431142, Int.ofNat 3226924, Int.negSucc 3987580, Int.ofNat 39299325, Int.negSucc 286899105, Int.ofNat 1148592897, Int.negSucc 2931622377, Int.ofNat 2778286736,
    Int.ofNat 9114308030, Int.negSucc 38433443375, Int.ofNat 60086147464, Int.negSucc 26605392270, Int.negSucc 60134688987, Int.ofNat 113144485641, Int.negSucc 60515005493, Int.negSucc 38339729649
],
  [
    Int.negSucc 3982945264925, Int.ofNat 4510860145730, Int.ofNat 1864855486242, Int.negSucc 4660763731938, Int.ofNat 2810861678912, Int.negSucc 85662352363, Int.negSucc 810239126422, Int.ofNat 359212633566,
    Int.ofNat 88185136530, Int.negSucc 136802725966, Int.ofNat 41864209441, Int.ofNat 8286553521, Int.negSucc 11407706112, Int.ofNat 4676969655, Int.negSucc 1153126542, Int.ofNat 190981102,
    Int.negSucc 21153966, Int.ofNat 1449434, Int.negSucc 164740, Int.ofNat 14271, Int.ofNat 7019, Int.ofNat 36373, Int.ofNat 30273, Int.negSucc 50930,
    Int.ofNat 14066, Int.ofNat 2643, Int.negSucc 22643, Int.ofNat 30483, Int.negSucc 6052, Int.negSucc 28426, Int.ofNat 20029, Int.negSucc 2233,
    Int.negSucc 17360, Int.ofNat 49653, Int.ofNat 43479, Int.negSucc 86728, Int.negSucc 178297, Int.ofNat 61000, Int.ofNat 587046, Int.ofNat 375059,
    Int.negSucc 1122391, Int.negSucc 2202856, Int.ofNat 3340798, Int.negSucc 29146105, Int.ofNat 214713667, Int.negSucc 874754073, Int.ofNat 2281836685, Int.negSucc 2392110318,
    Int.negSucc 6195430192, Int.ofNat 28394555694, Int.negSucc 46259388415, Int.ofNat 23705908422, Int.ofNat 40037461096, Int.negSucc 81117122854, Int.ofNat 44294885282, Int.ofNat 28136657470
],
  [
    Int.ofNat 5006234723632, Int.negSucc 5671007335045, Int.negSucc 2341698474202, Int.ofNat 5857884141021, Int.negSucc 3535346428410, Int.ofNat 109983196871, Int.ofNat 1017993332561, Int.negSucc 452263923519,
    Int.negSucc 110246822140, Int.ofNat 171856324581, Int.negSucc 52723100011, Int.negSucc 10337620050, Int.ofNat 14311370432, Int.negSucc 5872874767, Int.ofNat 1448663312, Int.negSucc 240000721,
    Int.ofNat 26582880, Int.negSucc 1803637, Int.ofNat 199357, Int.negSucc 27430, Int.ofNat 36, Int.negSucc 49577, Int.negSucc 31648, Int.ofNat 61564,
    Int.negSucc 23332, Int.ofNat 8637, Int.ofNat 20377, Int.negSucc 45576, Int.ofNat 20819, Int.ofNat 28407, Int.negSucc 33840, Int.ofNat 11598,
    Int.ofNat 18646, Int.negSucc 57956, Int.negSucc 30563, Int.ofNat 100597, Int.ofNat 151974, Int.negSucc 112793, Int.negSucc 538809, Int.negSucc 204542,
    Int.ofNat 1086032, Int.ofNat 1827072, Int.negSucc 3396759, Int.ofNat 29011259, Int.negSucc 213671386, Int.ofNat 884664908, Int.negSucc 2366381925, Int.ofNat 2766608290,
    Int.ofNat 5230845330, Int.negSucc 27140870366, Int.ofNat 46288669682, Int.negSucc 26744003319, Int.negSucc 34487714278, Int.ofNat 75861447093, Int.negSucc 41491147071, Int.negSucc 28937163894
],
  [
    Int.negSucc 4488187169151, Int.ofNat 5184335424905, Int.ofNat 1917085441860, Int.negSucc 5232939277227, Int.ofNat 3360560207176, Int.negSucc 278737820003, Int.negSucc 888813888340, Int.ofNat 469922415613,
    Int.ofNat 53799872965, Int.negSucc 150054856193, Int.ofNat 57363889380, Int.ofNat 2464825821, Int.negSucc 10543461032, Int.ofNat 4794955157, Int.negSucc 1240636374, Int.ofNat 212442501,
    Int.negSucc 24221501, Int.ofNat 1672175, Int.negSucc 202823, Int.ofNat 28418, Int.ofNat 20729, Int.ofNat 58361, Int.ofNat 29311, Int.negSucc 73291,
    Int.ofNat 18187, Int.ofNat 9614, Int.negSucc 5797, Int.ofNat 25061, Int.negSucc 19785, Int.negSucc 19624, Int.ofNat 20078, Int.negSucc 9312,
    Int.negSucc 23587, Int.ofNat 51924, Int.ofNat 50652, Int.negSucc 90960, Int.negSucc 190011, Int.ofNat 67741, Int.ofNat 624810, Int.ofNat 384161,
    Int.negSucc 1189275, Int.negSucc 2297854, Int.ofNat 3620272, Int.negSucc 31833904, Int.ofNat 234051589, Int.negSucc 959317134, Int.ofNat 2529161987, Int.negSucc 2781860860,
    Int.negSucc 6301855544, Int.ofNat 30306939012, Int.negSucc 50220255086, Int.ofNat 26851736470, Int.ofNat 41496321511, Int.negSucc 86165979921, Int.ofNat 46718953980, Int.ofNat 31674732306
],
  [
    Int.ofNat 3429525024450, Int.negSucc 3952292276217, Int.negSucc 1481470923103, Int.ofNat 4000072726171, Int.negSucc 2550315597911, Int.ofNat 196791437503, Int.ofNat 680990656706, Int.negSucc 353080978206,
    Int.negSucc 45120421774, Int.ofNat 114902806738, Int.negSucc 42848990925, Int.negSucc 2522541186, Int.ofNat 8268459054, Int.negSucc 3707178997, Int.ofNat 953297489, Int.negSucc 162573428,
    Int.ofNat 18471145, Int.negSucc 1257986, Int.ofNat 150196, Int.negSucc 29314, Int.negSucc 17808, Int.negSucc 38749, Int.negSucc 15317, Int.ofNat 53868,
    Int.negSucc 16123, Int.negSucc 5985, Int.ofNat 11460, Int.negSucc 26930, Int.ofNat 11249, Int.ofNat 19434, Int.negSucc 22099, Int.ofNat 3413,
    Int.ofNat 13997, Int.negSucc 32116, Int.negSucc 13274, Int.ofNat 69186, Int.ofNat 94006, Int.negSucc 96135, Int.negSucc 377897, Int.negSucc 81496,
    Int.ofNat 850292, Int.ofNat 1216674, Int.negSucc 2919718, Int.ofNat 22767229, Int.negSucc 168540764, Int.ofNat 715894899, Int.negSucc 1981255091, Int.ofNat 2619150070,
    Int.ofNat 3127664596, Int.negSucc 20347677568, Int.ofNat 37145194505, Int.negSucc 24969528571, Int.negSucc 21104502805, Int.ofNat 54552290832, Int.negSucc 30016017435, Int.negSucc 23829018168
],
  [
    Int.negSucc 3613340207613, Int.ofNat 4136288799553, Int.ofNat 1611521269330, Int.negSucc 4219651323520, Int.ofNat 2633905002492, Int.negSucc 157319761989, Int.negSucc 724067642508, Int.ofNat 354081481219,
    Int.ofNat 60037740436, Int.negSucc 122159860653, Int.ofNat 42331319926, Int.ofNat 4550608708, Int.negSucc 9347548492, Int.ofNat 4036578312, Int.negSucc 1020539918, Int.ofNat 172036435,
    Int.negSucc 19346839, Int.ofNat 1300061, Int.negSucc 147082, Int.ofNat 34804, Int.ofNat 7497, Int.ofNat 39362, Int.ofNat 12590, Int.negSucc 50210,
    Int.ofNat 20912, Int.negSucc 5562, Int.negSucc 10608, Int.ofNat 36692, Int.negSucc 19388, Int.negSucc 17679, Int.ofNat 30865, Int.negSucc 9209,
    Int.negSucc 11157, Int.ofNat 31725, Int.negSucc 5163, Int.negSucc 67830, Int.negSucc 44820, Int.ofNat 129200, Int.ofNat 247941, Int.negSucc 113953,
    Int.negSucc 649174, Int.negSucc 578453, Int.ofNat 2436646, Int.negSucc 17985777, Int.ofNat 133384136, Int.negSucc 582937105, Int.ofNat 1676378441, Int.negSucc 2503875444,
    Int.negSucc 1451170947, Int.ofNat 14932997435, Int.negSucc 29828819502, Int.ofNat 23444469177, Int.ofNat 10649095611, Int.negSucc 37803802114, Int.ofNat 21005948979, Int.ofNat 19750894138
],
  [
    Int.ofNat 568554945977, Int.negSucc 533278328998, Int.negSucc 467324082223, Int.ofNat 685548774715, Int.negSucc 190093669103, Int.negSucc 186154590577, Int.ofNat 141299158311, Int.ofNat 20103957817,
    Int.negSucc 62116632174, Int.ofNat 23725438146, Int.ofNat 5289631199, Int.negSucc 8727675154, Int.ofNat 4159175142, Int.negSucc 1187286242, Int.ofNat 228753119, Int.negSucc 30266063,
    Int.ofNat 2598545, Int.negSucc 133396, Int.ofNat 60, Int.negSucc 5455, Int.ofNat 2563, Int.ofNat 24976, Int.ofNat 5604, Int.negSucc 10774,
    Int.negSucc 3114, Int.ofNat 4373, Int.ofNat 39702, Int.negSucc 27971, Int.negSucc 24160, Int.ofNat 27833, Int.negSucc 17641, Int.negSucc 17340,
    Int.negSucc 9264, Int.ofNat 5319, Int.ofNat 45659, Int.ofNat 20563, Int.negSucc 58068, Int.negSucc 99629, Int.ofNat 44205, Int.ofNat 309654,
    Int.ofNat 205903, Int.negSucc 439876, Int.negSucc 1242858, Int.ofNat 4133478, Int.negSucc 33591069, Int.ofNat 184318767, Int.negSucc 652944479, Int.ofNat 1494077881,
    Int.negSucc 1525634957, Int.negSucc 2047929168, Int.ofNat 9623189781, Int.negSucc 14657103986, Int.ofNat 10076208267, Int.negSucc 747659777, Int.negSucc 976559739, Int.negSucc 5449892725
]
]

private def cd_HH_l3b_c7_fst_p6 : List (List Int) := [
  [
    Int.ofNat 747956297081, Int.negSucc 1047413673583, Int.ofNat 14041022326, Int.ofNat 838415859942, Int.negSucc 910116812275, Int.ofNat 375502848376, Int.ofNat 105471313073, Int.negSucc 196630361894,
    Int.ofNat 73198489880, Int.ofNat 18000649246, Int.negSucc 28217029675, Int.ofNat 12093235696, Int.negSucc 2438241253, Int.ofNat 62511015, Int.ofNat 100381000, Int.negSucc 30426488,
    Int.ofNat 4740921, Int.negSucc 403999, Int.ofNat 76358, Int.ofNat 2309, Int.negSucc 17629, Int.negSucc 54599, Int.negSucc 21319, Int.ofNat 43588,
    Int.ofNat 1321, Int.negSucc 17548, Int.negSucc 50798, Int.ofNat 36039, Int.ofNat 33928, Int.negSucc 29081, Int.ofNat 23397, Int.ofNat 22810,
    Int.ofNat 23484, Int.negSucc 27582, Int.negSucc 96320, Int.ofNat 6929, Int.ofNat 189783, Int.ofNat 138448, Int.negSucc 395199, Int.negSucc 725368,
    Int.ofNat 312477, Int.ofNat 1964924, Int.ofNat 15579, Int.ofNat 9747837, Int.negSucc 67235893, Int.ofNat 201441618, Int.negSucc 260729527, Int.negSucc 975650813,
    Int.ofNat 5799417941, Int.negSucc 12633493363, Int.ofNat 10897603925, Int.ofNat 9372784237, Int.negSucc 37712919557, Int.ofNat 46163185715, Int.negSucc 23077711335, Int.negSucc 7226387679
],
  [
    Int.negSucc 8309999482, Int.ofNat 39191836478, Int.negSucc 50047428244, Int.negSucc 4711937878, Int.ofNat 62806931681, Int.negSucc 53054640797, Int.ofNat 4598753490, Int.ofNat 20120124828,
    Int.negSucc 12946840926, Int.ofNat 626510841, Int.ofNat 3222241878, Int.negSucc 2041144763, Int.ofNat 661690520, Int.negSucc 130432235, Int.ofNat 14817683, Int.negSucc 388517,
    Int.negSucc 167177, Int.ofNat 58109, Int.negSucc 16202, Int.negSucc 19438, Int.ofNat 1747, Int.ofNat 12342, Int.ofNat 17697, Int.negSucc 7582,
    Int.negSucc 7264, Int.ofNat 9645, Int.ofNat 12837, Int.negSucc 21019, Int.negSucc 2902, Int.ofNat 6950, Int.negSucc 18851, Int.negSucc 4106,
    Int.negSucc 10567, Int.ofNat 17849, Int.ofNat 66044, Int.negSucc 4365, Int.negSucc 143520, Int.negSucc 111758, Int.ofNat 307621, Int.ofNat 578400,
    Int.negSucc 281466, Int.negSucc 1596857, Int.ofNat 73575, Int.negSucc 7087460, Int.ofNat 49715069, Int.negSucc 143674870, Int.ofNat 151234755, Int.ofNat 904196810,
    Int.negSucc 4787969110, Int.ofNat 10119835450, Int.negSucc 8472505655, Int.negSucc 7773859465, Int.ofNat 30041788860, Int.negSucc 36581762716, Int.ofNat 18891196673, Int.ofNat 4094175241
],
  [
    Int.ofNat 2223381565492, Int.negSucc 2520731839092, Int.negSucc 1036431028088, Int.ofNat 2601814730584, Int.negSucc 1574300056565, Int.ofNat 51934946587, Int.ofNat 452442040684, Int.negSucc 202435421310,
    Int.negSucc 48282326081, Int.ofNat 76533601085, Int.negSucc 23766371337, Int.negSucc 4410642470, Int.ofNat 6302051642, Int.negSucc 2597962540, Int.ofNat 642216808, Int.negSucc 106550547,
    Int.ofNat 11816791, Int.negSucc 835607, Int.ofNat 94588, Int.ofNat 5848, Int.ofNat 9312, Int.negSucc 33335, Int.negSucc 30137, Int.ofNat 28669,
    Int.negSucc 6027, Int.ofNat 4825, Int.negSucc 5626, Int.negSucc 5476, Int.ofNat 19032, Int.ofNat 2802, Int.negSucc 1686, Int.ofNat 14682,
    Int.ofNat 16217, Int.negSucc 43273, Int.negSucc 67366, Int.ofNat 44713, Int.ofNat 172818, Int.ofNat 45568, Int.negSucc 432888, Int.negSucc 533611,
    Int.ofNat 556210, Int.ofNat 1890401, Int.negSucc 980663, Int.ofNat 14906687, Int.negSucc 107107279, Int.ofNat 386395652, Int.negSucc 822839177, Int.negSucc 9814091,
    Int.ofNat 5815454025, Int.negSucc 16938261888, Int.ofNat 20954943476, Int.negSucc 615280269, Int.negSucc 37186045970, Int.ofNat 55006570514, Int.negSucc 29012234700, Int.negSucc 12181850935
],
  [
    Int.negSucc 3213272811678, Int.ofNat 3741542767322, Int.ofNat 1318471018174, Int.negSucc 3741559149447, Int.ofNat 2463102541414, Int.negSucc 252457360007, Int.negSucc 630191283650, Int.ofNat 355908211957,
    Int.ofNat 25398611276, Int.negSucc 106572246304, Int.ofNat 44240188023, Int.negSucc 307165581, Int.negSucc 6859816866, Int.ofNat 3292212381, Int.negSucc 870956822, Int.ofNat 151308059,
    Int.negSucc 17462921, Int.ofNat 1256044, Int.negSucc 160712, Int.negSucc 1300, Int.ofNat 12519, Int.ofNat 57319, Int.ofNat 40956, Int.negSucc 59632,
    Int.ofNat 5915, Int.ofNat 13742, Int.ofNat 13638, Int.negSucc 4908, Int.negSucc 21970, Int.negSucc 3352, Int.negSucc 5711, Int.negSucc 14736,
    Int.negSucc 28528, Int.ofNat 57991, Int.ofNat 109361, Int.negSucc 67591, Int.negSucc 288014, Int.negSucc 77512, Int.ofNat 756089, Int.ofNat 897364,
    Int.negSucc 1079602, Int.negSucc 3285687, Int.ofNat 2370960, Int.negSucc 28681677, Int.ofNat 207847128, Int.negSucc 782214900, Int.ofNat 1800252913, Int.negSucc 750226094,
    Int.negSucc 9547008338, Int.ofNat 31082169734, Int.negSucc 41941926370, Int.ofNat 8201301016, Int.ofNat 61328653093, Int.negSucc 97492313990, Int.ofNat 51690398784, Int.ofNat 25210056305
],
  [
    Int.ofNat 3306109679771, Int.negSucc 3848423920914, Int.negSucc 1358664122614, Int.ofNat 3849630156289, Int.negSucc 2531875900301, Int.ofNat 257864857086, Int.ofNat 648328253320, Int.negSucc 365311566184,
    Int.negSucc 26565239759, Int.ofNat 109573692990, Int.negSucc 45335788297, Int.ofNat 217171293, Int.ofNat 7088329853, Int.negSucc 3393224149, Int.ofNat 896802913, Int.negSucc 155707706,
    Int.ofNat 17964344, Int.negSucc 1280884, Int.ofNat 164561, Int.negSucc 4663, Int.negSucc 19624, Int.negSucc 52634, Int.negSucc 36247, Int.ofNat 61394,
    Int.negSucc 6636, Int.negSucc 17780, Int.negSucc 4990, Int.ofNat 19, Int.ofNat 14504, Int.ofNat 10003, Int.ofNat 1882, Int.ofNat 8346,
    Int.ofNat 26454, Int.negSucc 52574, Int.negSucc 93535, Int.ofNat 71748, Int.ofNat 265760, Int.ofNat 44208, Int.negSucc 739325, Int.negSucc 785137,
    Int.ofNat 1161875, Int.ofNat 3121040, Int.negSucc 2900743, Int.ofNat 30574563, Int.negSucc 222971045, Int.ofNat 864747821, Int.negSucc 2092661060, Int.ofNat 1419603981,
    Int.ofNat 8852309946, Int.negSucc 31939176710, Int.ofNat 46104227743, Int.negSucc 14557582435, Int.negSucc 56978142972, Int.ofNat 97163626763, Int.negSucc 51945444086, Int.negSucc 27956631474
],
  [
    Int.negSucc 5197332044387, Int.ofNat 6011041626364, Int.ofNat 2206362392637, Int.negSucc 6058659852729, Int.ofNat 3906055445249, Int.negSucc 336010287280, Int.negSucc 1027896967691, Int.ofNat 549161229199,
    Int.ofNat 59040207595, Int.negSucc 173617728046, Int.ofNat 67264820552, Int.ofNat 2320175111, Int.negSucc 12033439095, Int.ofNat 5516827312, Int.negSucc 1432298795, Int.ofNat 245807938,
    Int.negSucc 28074490, Int.ofNat 1951994, Int.negSucc 236292, Int.ofNat 26628, Int.ofNat 15359, Int.ofNat 77077, Int.ofNat 40763, Int.negSucc 85554,
    Int.ofNat 20930, Int.ofNat 5886, Int.ofNat 6733, Int.ofNat 22558, Int.negSucc 35152, Int.negSucc 12972, Int.ofNat 18630, Int.negSucc 20661,
    Int.negSucc 31038, Int.ofNat 68695, Int.ofNat 81359, Int.negSucc 101435, Int.negSucc 253193, Int.ofNat 35361, Int.ofNat 755614, Int.ofNat 599949,
    Int.negSucc 1281456, Int.negSucc 2911304, Int.ofNat 3525945, Int.negSucc 34835015, Int.ofNat 254406377, Int.negSucc 1015210251, Int.ofNat 2576899652, Int.negSucc 2372032629,
    Int.negSucc 8309861144, Int.ofNat 34380519393, Int.negSucc 53309180129, Int.ofNat 22968911641, Int.ofNat 54500263412, Int.negSucc 101489319417, Int.ofNat 54401394506, Int.ofNat 33570516487
],
  [
    Int.ofNat 3857725844870, Int.negSucc 4395646504401, Int.negSucc 1757847224717, Int.ofNat 4509326532819, Int.negSucc 2773250048686, Int.ofNat 130717038580, Int.ofNat 778543682038, Int.negSucc 365065669369,
    Int.negSucc 73487508105, Int.ofNat 131473733413, Int.negSucc 43247814046, Int.negSucc 6214342388, Int.ofNat 10440917977, Int.negSucc 4404998095, Int.ofNat 1101446060, Int.negSucc 184259506,
    Int.ofNat 20595909, Int.negSucc 1427302, Int.ofNat 168947, Int.negSucc 10322, Int.negSucc 14341, Int.negSucc 38711, Int.negSucc 32959, Int.ofNat 55056,
    Int.negSucc 10747, Int.negSucc 10876, Int.ofNat 19876, Int.negSucc 21753, Int.ofNat 2851, Int.ofNat 27428, Int.negSucc 12791, Int.negSucc 72,
    Int.ofNat 20330, Int.negSucc 50983, Int.negSucc 60505, Int.ofNat 86853, Int.ofNat 218748, Int.negSucc 30615, Int.negSucc 685608, Int.negSucc 538716,
    Int.ofNat 1253096, Int.ofNat 2698284, Int.negSucc 3596378, Int.ofNat 32355344, Int.negSucc 238028815, Int.ofNat 958628883, Int.negSucc 2457190934, Int.ofNat 2366929416,
    Int.ofNat 7533855863, Int.negSucc 32203312430, Int.ofNat 50895699846, Int.negSucc 23724095034, Int.negSucc 48454616394, Int.ofNat 93444725886, Int.negSucc 50810485518, Int.negSucc 30747173398
],
  [
    Int.negSucc 1026047658983, Int.ofNat 970128515916, Int.ofNat 829502366637, Int.negSucc 1236241690440, Int.ofNat 357946970500, Int.ofNat 322636604858, Int.negSucc 253873405504, Int.negSucc 31114277330,
    Int.ofNat 108854268276, Int.negSucc 42761813995, Int.negSucc 8645099525, Int.ofNat 15192213276, Int.negSucc 7324086935, Int.ofNat 2105935341, Int.negSucc 408379752, Int.ofNat 54435638,
    Int.negSucc 4731719, Int.ofNat 287492, Int.negSucc 13709, Int.negSucc 12146, Int.negSucc 1345, Int.negSucc 39512, Int.ofNat 7834, Int.ofNat 14783,
    Int.negSucc 3178, Int.ofNat 4174, Int.negSucc 67810, Int.ofNat 31568, Int.ofNat 49097, Int.negSucc 49692, Int.ofNat 13020, Int.ofNat 32885,
    Int.ofNat 7374, Int.ofNat 7462, Int.negSucc 18306, Int.negSucc 45287, Int.negSucc 45327, Int.ofNat 72865, Int.ofNat 263280, Int.ofNat 35437,
    Int.negSucc 753743, Int.negSucc 947220, Int.ofNat 2672540, Int.negSucc 16696881, Int.ofNat 126729140, Int.negSucc 546835892, Int.ofNat 1524833427, Int.negSucc 2046882385,
    Int.negSucc 2370258447, Int.ofNat 15920902484, Int.negSucc 29705418156, Int.ofNat 21391847672, Int.ofNat 13770077777, Int.negSucc 40630789928, Int.ofNat 23825210428, Int.ofNat 15954427541
]
]

def cd_HH_l3b_c7_fst_M : List (List Int) := cd_HH_l3b_c7_fst_p0 ++ cd_HH_l3b_c7_fst_p1 ++ cd_HH_l3b_c7_fst_p2 ++ cd_HH_l3b_c7_fst_p3 ++ cd_HH_l3b_c7_fst_p4 ++ cd_HH_l3b_c7_fst_p5 ++ cd_HH_l3b_c7_fst_p6
def cd_HH_l3b_c7_fst : List (List Int) × Nat := (cd_HH_l3b_c7_fst_M, 1114506556909447)

private def cd_HH_l3b_c7_snd_p0 : List (List Int) := [
  [
    Int.negSucc 899, Int.ofNat 3082, Int.negSucc 1891, Int.ofNat 2909, Int.negSucc 2151, Int.ofNat 2452, Int.negSucc 2509, Int.ofNat 1599,
    Int.negSucc 2794, Int.ofNat 453, Int.negSucc 2647, Int.negSucc 475, Int.negSucc 1523, Int.negSucc 535, Int.ofNat 811, Int.ofNat 20,
    Int.ofNat 3072, Int.negSucc 444, Int.ofNat 2271, Int.negSucc 1963, Int.negSucc 1756, Int.negSucc 103, Int.negSucc 2049, Int.ofNat 3424,
    Int.ofNat 2191, Int.negSucc 2605, Int.negSucc 1471, Int.ofNat 786, Int.ofNat 1184, Int.negSucc 206, Int.negSucc 736, Int.ofNat 161,
    Int.ofNat 292, Int.negSucc 105, Int.negSucc 72, Int.ofNat 41, Int.ofNat 10, Int.negSucc 10, Int.negSucc 0, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6102, Int.ofNat 16095, Int.negSucc 12194, Int.ofNat 15134, Int.negSucc 11977, Int.ofNat 12641, Int.negSucc 11071, Int.ofNat 7949,
    Int.negSucc 8875, Int.ofNat 1299, Int.negSucc 4924, Int.negSucc 5026, Int.ofNat 704, Int.negSucc 7159, Int.ofNat 6664, Int.negSucc 3712,
    Int.ofNat 9293, Int.negSucc 180, Int.ofNat 4072, Int.negSucc 2204, Int.negSucc 5674, Int.negSucc 753, Int.negSucc 4786, Int.ofNat 7902,
    Int.ofNat 4396, Int.negSucc 3837, Int.negSucc 2804, Int.negSucc 1649, Int.ofNat 3594, Int.ofNat 1714, Int.negSucc 2919, Int.negSucc 294,
    Int.ofNat 1351, Int.negSucc 190, Int.negSucc 386, Int.ofNat 133, Int.ofNat 67, Int.negSucc 42, Int.negSucc 5, Int.ofNat 8,
    Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2303, Int.ofNat 7636, Int.negSucc 4817, Int.ofNat 7215, Int.negSucc 5391, Int.ofNat 6098, Int.negSucc 6149, Int.ofNat 3997,
    Int.negSucc 6677, Int.ofNat 1140, Int.negSucc 6149, Int.negSucc 1245, Int.negSucc 3359, Int.negSucc 1530, Int.ofNat 2132, Int.negSucc 175,
    Int.ofNat 7277, Int.negSucc 1028, Int.ofNat 5238, Int.negSucc 4439, Int.negSucc 4162, Int.negSucc 256, Int.negSucc 4765, Int.ofNat 7933,
    Int.ofNat 5054, Int.negSucc 5904, Int.negSucc 3407, Int.ofNat 1630, Int.ofNat 2818, Int.negSucc 369, Int.negSucc 1783, Int.ofNat 345,
    Int.ofNat 716, Int.negSucc 244, Int.negSucc 180, Int.ofNat 99, Int.ofNat 25, Int.negSucc 25, Int.negSucc 0, Int.ofNat 4,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 4667, Int.ofNat 11735, Int.negSucc 9183, Int.ofNat 10935, Int.negSucc 8587, Int.ofNat 8935, Int.negSucc 7213, Int.ofNat 5276,
    Int.negSucc 4760, Int.ofNat 160, Int.negSucc 1277, Int.negSucc 4714, Int.ofNat 2546, Int.negSucc 6377, Int.ofNat 5326, Int.negSucc 3386,
    Int.ofNat 5255, Int.ofNat 578, Int.ofNat 1320, Int.ofNat 147, Int.negSucc 3507, Int.negSucc 619, Int.negSucc 2437, Int.ofNat 3788,
    Int.ofNat 1947, Int.negSucc 962, Int.negSucc 962, Int.negSucc 2371, Int.ofNat 1949, Int.ofNat 1924, Int.negSucc 1890, Int.negSucc 523,
    Int.ofNat 953, Int.negSucc 37, Int.negSucc 291, Int.ofNat 74, Int.ofNat 55, Int.negSucc 27, Int.negSucc 5, Int.ofNat 6,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3716, Int.ofNat 11760, Int.negSucc 7699, Int.ofNat 11120, Int.negSucc 8401, Int.ofNat 9414, Int.negSucc 9242, Int.ofNat 6183,
    Int.negSucc 9620, Int.ofNat 1722, Int.negSucc 8424, Int.negSucc 2148, Int.negSucc 4151, Int.negSucc 2877, Int.ofNat 3566, Int.negSucc 802,
    Int.ofNat 10395, Int.negSucc 1374, Int.ofNat 7141, Int.negSucc 5804, Int.negSucc 5972, Int.negSucc 394, Int.negSucc 6626, Int.ofNat 10901,
    Int.ofNat 6926, Int.negSucc 7793, Int.negSucc 4670, Int.ofNat 1748, Int.ofNat 4046, Int.negSucc 210, Int.negSucc 2645, Int.ofNat 392,
    Int.ofNat 1084, Int.negSucc 334, Int.negSucc 278, Int.ofNat 143, Int.ofNat 40, Int.negSucc 38, Int.negSucc 0, Int.ofNat 6,
    Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1769, Int.ofNat 2945, Int.negSucc 3127, Int.ofNat 2498, Int.negSucc 1840, Int.ofNat 1544, Int.ofNat 367, Int.ofNat 32,
    Int.ofNat 3226, Int.negSucc 1935, Int.ofNat 5715, Int.negSucc 3862, Int.ofNat 5985, Int.negSucc 4612, Int.ofNat 2591, Int.negSucc 2663,
    Int.negSucc 2690, Int.ofNat 1977, Int.negSucc 4042, Int.ofNat 4661, Int.ofNat 812, Int.negSucc 342, Int.ofNat 2227, Int.negSucc 4284,
    Int.negSucc 2902, Int.ofNat 4650, Int.ofNat 2618, Int.negSucc 3687, Int.negSucc 1265, Int.ofNat 2244, Int.ofNat 150, Int.negSucc 933,
    Int.ofNat 152, Int.ofNat 253, Int.negSucc 97, Int.negSucc 40, Int.ofNat 30, Int.ofNat 1, Int.negSucc 6, Int.ofNat 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 5666, Int.ofNat 17481, Int.negSucc 11648, Int.ofNat 16501, Int.negSucc 12445, Int.ofNat 13916, Int.negSucc 13286, Int.ofNat 9041,
    Int.negSucc 13344, Int.ofNat 2293, Int.negSucc 11191, Int.negSucc 3659, Int.negSucc 4977, Int.negSucc 4955, Int.ofNat 5576, Int.negSucc 1739,
    Int.ofNat 14528, Int.negSucc 1713, Int.ofNat 9621, Int.negSucc 7453, Int.negSucc 8450, Int.negSucc 584, Int.negSucc 9180, Int.ofNat 14793,
    Int.ofNat 9481, Int.negSucc 10230, Int.negSucc 6301, Int.ofNat 1761, Int.ofNat 5645, Int.ofNat 127, Int.negSucc 3806, Int.ofNat 396,
    Int.ofNat 1596, Int.negSucc 437, Int.negSucc 419, Int.ofNat 199, Int.ofNat 64, Int.negSucc 55, Int.negSucc 2, Int.ofNat 10,
    Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2450, Int.negSucc 9800, Int.ofNat 5629, Int.negSucc 9668, Int.ofNat 7741, Int.negSucc 8985, Int.ofNat 10897, Int.negSucc 7238,
    Int.ofNat 14072, Int.negSucc 4509, Int.ofNat 14992, Int.negSucc 2103, Int.ofNat 10308, Int.negSucc 1606, Int.negSucc 1475, Int.negSucc 1450,
    Int.negSucc 13737, Int.ofNat 3700, Int.negSucc 11366, Int.ofNat 10646, Int.ofNat 6949, Int.ofNat 75, Int.ofNat 8804, Int.negSucc 15442,
    Int.negSucc 9702, Int.ofNat 12322, Int.ofNat 7489, Int.negSucc 5250, Int.negSucc 5684, Int.ofNat 2460, Int.ofNat 3024, Int.negSucc 1402,
    Int.negSucc 1004, Int.ofNat 633, Int.ofNat 191, Int.negSucc 198, Int.negSucc 9, Int.ofNat 42, Int.negSucc 5, Int.negSucc 6,
    Int.ofNat 2, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c7_snd_p1 : List (List Int) := [
  [
    Int.negSucc 7385, Int.ofNat 22576, Int.negSucc 15066, Int.ofNat 21221, Int.negSucc 15770, Int.ofNat 17719, Int.negSucc 16353, Int.ofNat 11218,
    Int.negSucc 15881, Int.ofNat 2297, Int.negSucc 12801, Int.negSucc 5559, Int.negSucc 5109, Int.negSucc 7265, Int.ofNat 7419, Int.negSucc 2737,
    Int.ofNat 17782, Int.negSucc 1712, Int.ofNat 11470, Int.negSucc 8371, Int.negSucc 10580, Int.negSucc 749, Int.negSucc 11382, Int.ofNat 17740,
    Int.ofNat 11650, Int.negSucc 11976, Int.negSucc 7481, Int.ofNat 1434, Int.ofNat 6840, Int.ofNat 688, Int.negSucc 4765, Int.ofNat 265,
    Int.ofNat 2052, Int.negSucc 485, Int.negSucc 554, Int.ofNat 240, Int.ofNat 89, Int.negSucc 69, Int.negSucc 4, Int.ofNat 13,
    Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 7311, Int.negSucc 24333, Int.ofNat 15604, Int.negSucc 23431, Int.ofNat 18344, Int.negSucc 20678, Int.ofNat 22101, Int.negSucc 14961,
    Int.ofNat 25128, Int.negSucc 6648, Int.ofNat 23998, Int.ofNat 817, Int.ofNat 14003, Int.ofNat 2633, Int.negSucc 6313, Int.ofNat 260,
    Int.negSucc 25443, Int.ofNat 5117, Int.negSucc 18846, Int.ofNat 16424, Int.ofNat 13686, Int.ofNat 584, Int.ofNat 15910, Int.negSucc 27112,
    Int.negSucc 16970, Int.ofNat 20157, Int.ofNat 12434, Int.negSucc 6379, Int.negSucc 10278, Int.ofNat 2255, Int.ofNat 6149, Int.negSucc 1710,
    Int.negSucc 2314, Int.ofNat 991, Int.ofNat 533, Int.negSucc 362, Int.negSucc 61, Int.ofNat 88, Int.negSucc 4, Int.negSucc 14,
    Int.ofNat 3, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 7685, Int.ofNat 23554, Int.negSucc 15524, Int.ofNat 21969, Int.negSucc 15808, Int.ofNat 18002, Int.negSucc 15758, Int.ofNat 10841,
    Int.negSucc 14621, Int.ofNat 1203, Int.negSucc 11174, Int.negSucc 7143, Int.negSucc 3749, Int.negSucc 8745, Int.ofNat 7904, Int.negSucc 3327,
    Int.ofNat 17419, Int.negSucc 1042, Int.ofNat 10978, Int.negSucc 7268, Int.negSucc 10787, Int.negSucc 767, Int.negSucc 11601, Int.ofNat 17072,
    Int.ofNat 11776, Int.negSucc 11281, Int.negSucc 7075, Int.ofNat 570, Int.ofNat 6550, Int.ofNat 1392, Int.negSucc 4778, Int.negSucc 63,
    Int.ofNat 2141, Int.negSucc 394, Int.negSucc 603, Int.ofNat 227, Int.ofNat 103, Int.negSucc 69, Int.negSucc 7, Int.ofNat 13,
    Int.negSucc 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11218, Int.negSucc 35640, Int.ofNat 23436, Int.negSucc 33966, Int.ofNat 26129, Int.negSucc 29286, Int.ofNat 29524, Int.negSucc 20088,
    Int.ofNat 31530, Int.negSucc 7058, Int.ofNat 28295, Int.ofNat 4575, Int.ofNat 14691, Int.ofNat 7322, Int.negSucc 10471, Int.ofNat 2221,
    Int.negSucc 32953, Int.ofNat 5311, Int.negSucc 23062, Int.ofNat 19044, Int.ofNat 18405, Int.ofNat 1039, Int.ofNat 20622, Int.negSucc 34240,
    Int.negSucc 21630, Int.ofNat 24522, Int.ofNat 15180, Int.negSucc 6061, Int.negSucc 13083, Int.ofNat 1311, Int.ofNat 8313, Int.negSucc 1566,
    Int.negSucc 3310, Int.ofNat 1143, Int.ofNat 819, Int.negSucc 461, Int.negSucc 111, Int.ofNat 119, Int.negSucc 0, Int.negSucc 21,
    Int.ofNat 3, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 5373, Int.ofNat 16788, Int.negSucc 10635, Int.ofNat 15386, Int.negSucc 10205, Int.ofNat 12067, Int.negSucc 9266, Int.ofNat 6371,
    Int.negSucc 7622, Int.negSucc 989, Int.negSucc 4959, Int.negSucc 7098, Int.negSucc 608, Int.negSucc 7859, Int.ofNat 5767, Int.negSucc 2918,
    Int.ofNat 10962, Int.ofNat 333, Int.ofNat 6655, Int.negSucc 3273, Int.negSucc 7472, Int.negSucc 516, Int.negSucc 8136, Int.ofNat 10410,
    Int.ofNat 8156, Int.negSucc 6627, Int.negSucc 4135, Int.negSucc 760, Int.ofNat 3870, Int.ofNat 1916, Int.negSucc 3146, Int.negSucc 526,
    Int.ofNat 1535, Int.negSucc 122, Int.negSucc 467, Int.ofNat 129, Int.ofNat 89, Int.negSucc 45, Int.negSucc 9, Int.ofNat 9,
    Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11744, Int.negSucc 36155, Int.ofNat 24114, Int.negSucc 34118, Int.ofNat 25683, Int.negSucc 28750, Int.ofNat 27297, Int.negSucc 18639,
    Int.ofNat 27274, Int.negSucc 4644, Int.ofNat 22734, Int.ofNat 7726, Int.ofNat 9953, Int.ofNat 10469, Int.negSucc 11593, Int.ofNat 3775,
    Int.negSucc 29785, Int.ofNat 3446, Int.negSucc 19641, Int.ofNat 15043, Int.ofNat 17370, Int.ofNat 1193, Int.ofNat 18842, Int.negSucc 30157,
    Int.negSucc 19423, Int.ofNat 20744, Int.ofNat 12860, Int.negSucc 3376, Int.negSucc 11569, Int.negSucc 411, Int.ofNat 7838, Int.negSucc 755,
    Int.negSucc 3299, Int.ofNat 884, Int.ofNat 870, Int.negSucc 408, Int.negSucc 134, Int.ofNat 113, Int.ofNat 5, Int.negSucc 21,
    Int.ofNat 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 347, Int.ofNat 1692, Int.negSucc 320, Int.ofNat 1104, Int.ofNat 757, Int.negSucc 40, Int.ofNat 2323, Int.negSucc 1586,
    Int.ofNat 3832, Int.negSucc 3133, Int.ofNat 4401, Int.negSucc 4007, Int.ofNat 3269, Int.negSucc 3455, Int.ofNat 768, Int.negSucc 1193,
    Int.negSucc 1236, Int.ofNat 1783, Int.negSucc 1176, Int.ofNat 2786, Int.negSucc 430, Int.ofNat 15, Int.negSucc 679, Int.negSucc 1816,
    Int.ofNat 517, Int.ofNat 1627, Int.ofNat 1032, Int.negSucc 1988, Int.negSucc 903, Int.ofNat 1715, Int.ofNat 99, Int.negSucc 846,
    Int.ofNat 173, Int.ofNat 248, Int.negSucc 110, Int.negSucc 40, Int.ofNat 35, Int.ofNat 1, Int.negSucc 7, Int.ofNat 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6894, Int.negSucc 19797, Int.ofNat 13680, Int.negSucc 18313, Int.ofNat 13192, Int.negSucc 14698, Int.ofNat 11943, Int.negSucc 8306,
    Int.ofNat 9505, Int.ofNat 231, Int.ofNat 5495, Int.ofNat 7706, Int.negSucc 373, Int.ofNat 9271, Int.negSucc 7519, Int.ofNat 3942,
    Int.negSucc 11998, Int.negSucc 322, Int.negSucc 6282, Int.ofNat 3147, Int.ofNat 7916, Int.ofNat 804, Int.ofNat 7766, Int.negSucc 10982,
    Int.negSucc 7547, Int.ofNat 6322, Int.ofNat 4036, Int.ofNat 1489, Int.negSucc 4353, Int.negSucc 2275, Int.ofNat 3600, Int.ofNat 555,
    Int.negSucc 1735, Int.ofNat 166, Int.ofNat 519, Int.negSucc 153, Int.negSucc 96, Int.ofNat 52, Int.ofNat 9, Int.negSucc 11,
    Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c7_snd_p2 : List (List Int) := [
  [
    Int.ofNat 5028, Int.negSucc 15107, Int.ofNat 10443, Int.negSucc 14407, Int.ofNat 11454, Int.negSucc 12437, Int.ofNat 12618, Int.negSucc 8536,
    Int.ofNat 13023, Int.negSucc 2954, Int.ofNat 11148, Int.ofNat 2121, Int.ofNat 5196, Int.ofNat 3446, Int.negSucc 4860, Int.ofNat 1205,
    Int.negSucc 13180, Int.ofNat 1990, Int.negSucc 8692, Int.ofNat 7404, Int.ofNat 7312, Int.ofNat 578, Int.ofNat 7752, Int.negSucc 13650,
    Int.negSucc 8044, Int.ofNat 9512, Int.ofNat 5788, Int.negSucc 2127, Int.negSucc 5242, Int.ofNat 392, Int.ofNat 3397, Int.negSucc 604,
    Int.negSucc 1361, Int.ofNat 463, Int.ofNat 337, Int.negSucc 189, Int.negSucc 46, Int.ofNat 49, Int.negSucc 0, Int.negSucc 8,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 2234, Int.ofNat 9603, Int.negSucc 5255, Int.ofNat 9476, Int.negSucc 7553, Int.ofNat 8809, Int.negSucc 11037, Int.ofNat 7113,
    Int.negSucc 14651, Int.ofNat 4522, Int.negSucc 15960, Int.ofNat 2390, Int.negSucc 11285, Int.ofNat 2220, Int.ofNat 1151, Int.ofNat 2050,
    Int.ofNat 14399, Int.negSucc 3886, Int.ofNat 12167, Int.negSucc 11667, Int.negSucc 7287, Int.negSucc 92, Int.negSucc 9373, Int.ofNat 16679,
    Int.ofNat 10415, Int.negSucc 13587, Int.negSucc 7989, Int.ofNat 6054, Int.ofNat 5916, Int.negSucc 2857, Int.negSucc 3081, Int.ofNat 1553,
    Int.ofNat 1001, Int.negSucc 675, Int.negSucc 183, Int.ofNat 206, Int.ofNat 6, Int.negSucc 43, Int.ofNat 6, Int.ofNat 6,
    Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6092, Int.negSucc 19820, Int.ofNat 12151, Int.negSucc 18140, Int.ofNat 11957, Int.negSucc 14171, Int.ofNat 11395, Int.negSucc 7407,
    Int.ofNat 10171, Int.ofNat 1203, Int.ofNat 7628, Int.ofNat 8054, Int.ofNat 2400, Int.ofNat 8364, Int.negSucc 6389, Int.ofNat 2418,
    Int.negSucc 14303, Int.negSucc 103, Int.negSucc 9344, Int.ofNat 5746, Int.ofNat 9552, Int.ofNat 674, Int.ofNat 10715, Int.negSucc 14714,
    Int.negSucc 10994, Int.ofNat 10222, Int.ofNat 5812, Int.negSucc 529, Int.negSucc 5038, Int.negSucc 1591, Int.ofNat 3868, Int.ofNat 363,
    Int.negSucc 1834, Int.ofNat 221, Int.ofNat 547, Int.negSucc 169, Int.negSucc 102, Int.ofNat 56, Int.ofNat 9, Int.negSucc 11,
    Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 9349, Int.ofNat 31784, Int.negSucc 19417, Int.ofNat 29835, Int.negSucc 21381, Int.ofNat 24832, Int.negSucc 23971, Int.ofNat 15671,
    Int.negSucc 25758, Int.ofNat 3448, Int.negSucc 23678, Int.negSucc 6567, Int.negSucc 12925, Int.negSucc 7489, Int.ofNat 8728, Int.negSucc 1165,
    Int.ofNat 29556, Int.negSucc 3646, Int.ofNat 21486, Int.negSucc 17181, Int.negSucc 17391, Int.negSucc 914, Int.negSucc 20284, Int.ofNat 31857,
    Int.ofNat 21462, Int.negSucc 23683, Int.negSucc 13829, Int.ofNat 5951, Int.ofNat 11287, Int.negSucc 836, Int.negSucc 7305, Int.ofNat 1075,
    Int.ofNat 3017, Int.negSucc 902, Int.negSucc 786, Int.ofNat 390, Int.ofNat 119, Int.negSucc 106, Int.negSucc 4, Int.ofNat 19,
    Int.negSucc 2, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 25, Int.negSucc 2921, Int.negSucc 724, Int.negSucc 1607, Int.negSucc 2600, Int.ofNat 916, Int.negSucc 5122, Int.ofNat 4200,
    Int.negSucc 7128, Int.ofNat 7171, Int.negSucc 7100, Int.ofNat 8167, Int.negSucc 4346, Int.ofNat 5816, Int.negSucc 581, Int.ofNat 750,
    Int.ofNat 901, Int.negSucc 3492, Int.ofNat 204, Int.negSucc 3180, Int.ofNat 1955, Int.negSucc 3, Int.ofNat 3297, Int.ofNat 383,
    Int.negSucc 3397, Int.ofNat 226, Int.negSucc 817, Int.ofNat 1963, Int.ofNat 1399, Int.negSucc 2634, Int.negSucc 105, Int.ofNat 1453,
    Int.negSucc 361, Int.negSucc 439, Int.ofNat 223, Int.ofNat 69, Int.negSucc 70, Int.negSucc 0, Int.ofNat 14, Int.negSucc 2,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 6274, Int.ofNat 20794, Int.negSucc 12182, Int.ofNat 18591, Int.negSucc 11027, Int.ofNat 13624, Int.negSucc 9073, Int.ofNat 5562,
    Int.negSucc 6510, Int.negSucc 4256, Int.negSucc 3481, Int.negSucc 11624, Int.ofNat 646, Int.negSucc 11173, Int.ofNat 6981, Int.negSucc 3109,
    Int.ofNat 12820, Int.ofNat 1856, Int.ofNat 7952, Int.negSucc 3419, Int.negSucc 9710, Int.negSucc 768, Int.negSucc 10939, Int.ofNat 13193,
    Int.ofNat 11097, Int.negSucc 9008, Int.negSucc 4676, Int.negSucc 939, Int.ofNat 4036, Int.ofNat 2946, Int.negSucc 3637, Int.negSucc 1071,
    Int.ofNat 1924, Int.negSucc 0, Int.negSucc 627, Int.ofNat 129, Int.ofNat 130, Int.negSucc 54, Int.negSucc 15, Int.ofNat 12,
    Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8021, Int.ofNat 21783, Int.negSucc 16889, Int.ofNat 21394, Int.negSucc 19110, Int.ofNat 19680, Int.negSucc 21672, Int.ofNat 15366,
    Int.negSucc 22626, Int.ofNat 8195, Int.negSucc 19124, Int.ofNat 557, Int.negSucc 8599, Int.negSucc 3186, Int.ofNat 7626, Int.negSucc 2371,
    Int.ofNat 19466, Int.negSucc 4537, Int.ofNat 12034, Int.negSucc 11329, Int.negSucc 9566, Int.negSucc 870, Int.negSucc 9145, Int.ofNat 19045,
    Int.ofNat 9306, Int.negSucc 12384, Int.negSucc 8423, Int.ofNat 3009, Int.ofNat 8329, Int.negSucc 1352, Int.negSucc 5131, Int.ofNat 1442,
    Int.ofNat 1886, Int.negSucc 867, Int.negSucc 409, Int.ofNat 311, Int.ofNat 37, Int.negSucc 73, Int.ofNat 6, Int.ofNat 11,
    Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5982, Int.negSucc 19685, Int.ofNat 13366, Int.negSucc 19660, Int.ofNat 17335, Int.negSucc 18716, Int.ofNat 22943, Int.negSucc 15647,
    Int.ofNat 27906, Int.negSucc 10256, Int.ofNat 27908, Int.negSucc 4738, Int.ofNat 17501, Int.negSucc 2376, Int.negSucc 4437, Int.negSucc 1399,
    Int.negSucc 24969, Int.ofNat 7158, Int.negSucc 19117, Int.ofNat 18756, Int.ofNat 12001, Int.ofNat 444, Int.ofNat 13956, Int.negSucc 27150,
    Int.negSucc 15187, Int.ofNat 20633, Int.ofNat 12919, Int.negSucc 8527, Int.negSucc 10634, Int.ofNat 4358, Int.ofNat 5749, Int.negSucc 2686,
    Int.negSucc 1880, Int.ofNat 1233, Int.ofNat 339, Int.negSucc 383, Int.negSucc 8, Int.ofNat 81, Int.negSucc 13, Int.negSucc 11,
    Int.ofNat 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c7_snd_p3 : List (List Int) := [
  [
    Int.negSucc 5978, Int.ofNat 19422, Int.negSucc 12054, Int.ofNat 17936, Int.negSucc 12238, Int.ofNat 14340, Int.negSucc 12236, Int.ofNat 8067,
    Int.negSucc 11577, Int.negSucc 71, Int.negSucc 9285, Int.negSucc 6691, Int.negSucc 3676, Int.negSucc 7246, Int.ofNat 6104, Int.negSucc 2097,
    Int.ofNat 14944, Int.negSucc 577, Int.ofNat 9994, Int.negSucc 6723, Int.negSucc 9547, Int.negSucc 627, Int.negSucc 10743, Int.ofNat 15414,
    Int.ofNat 11088, Int.negSucc 10817, Int.negSucc 6313, Int.ofNat 1161, Int.ofNat 5443, Int.ofNat 1048, Int.negSucc 3964, Int.negSucc 86,
    Int.ofNat 1802, Int.negSucc 308, Int.negSucc 517, Int.ofNat 185, Int.ofNat 91, Int.negSucc 57, Int.negSucc 7, Int.ofNat 11,
    Int.negSucc 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10570, Int.negSucc 35315, Int.ofNat 21708, Int.negSucc 32928, Int.ofNat 23202, Int.negSucc 26962, Int.ofNat 25008, Int.negSucc 16276,
    Int.ofNat 25811, Int.negSucc 2213, Int.ofNat 22811, Int.ofNat 9213, Int.ofNat 11506, Int.ofNat 10103, Int.negSucc 10236, Int.ofNat 2085,
    Int.negSucc 30759, Int.ofNat 2864, Int.negSucc 21752, Int.ofNat 16693, Int.ofNat 18628, Int.ofNat 1112, Int.ofNat 21423, Int.negSucc 32904,
    Int.negSucc 22498, Int.ofNat 24104, Int.ofNat 13916, Int.negSucc 5093, Int.negSucc 11538, Int.negSucc 66, Int.ofNat 7765, Int.negSucc 707,
    Int.negSucc 3320, Int.ofNat 840, Int.ofNat 897, Int.negSucc 398, Int.negSucc 145, Int.ofNat 113, Int.ofNat 7, Int.negSucc 21,
    Int.ofNat 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 6805, Int.negSucc 16094, Int.ofNat 14451, Int.negSucc 16351, Int.ofNat 16634, Int.negSucc 16073, Int.ofNat 19052, Int.negSucc 14020,
    Int.ofNat 19703, Int.negSucc 9433, Int.ofNat 16022, Int.negSucc 3382, Int.ofNat 6446, Int.ofNat 1129, Int.negSucc 6499, Int.ofNat 2571,
    Int.negSucc 14114, Int.ofNat 4586, Int.negSucc 7575, Int.ofNat 8307, Int.ofNat 5817, Int.ofNat 766, Int.ofNat 4212, Int.negSucc 12710,
    Int.negSucc 3990, Int.ofNat 7177, Int.ofNat 5759, Int.negSucc 1742, Int.negSucc 6567, Int.ofNat 1508, Int.ofNat 3890, Int.negSucc 1495,
    Int.negSucc 1295, Int.ofNat 792, Int.ofNat 228, Int.negSucc 256, Int.negSucc 2, Int.ofNat 54, Int.negSucc 10, Int.negSucc 7,
    Int.ofNat 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 4343, Int.ofNat 12353, Int.negSucc 10292, Int.ofNat 13394, Int.negSucc 14832, Int.ofNat 14724, Int.negSucc 21189, Int.ofNat 15091,
    Int.negSucc 26739, Int.ofNat 13492, Int.negSucc 26983, Int.ofNat 10232, Int.negSucc 17100, Int.ofNat 6615, Int.ofNat 2618, Int.ofNat 1729,
    Int.ofNat 19773, Int.negSucc 8314, Int.ofNat 15009, Int.negSucc 16850, Int.negSucc 7635, Int.negSucc 242, Int.negSucc 8293, Int.ofNat 20938,
    Int.ofNat 9194, Int.negSucc 15588, Int.negSucc 10645, Int.ofNat 8116, Int.ofNat 9231, Int.negSucc 5433, Int.negSucc 4449, Int.ofNat 3198,
    Int.ofNat 1137, Int.negSucc 1284, Int.negSucc 79, Int.ofNat 345, Int.negSucc 49, Int.negSucc 61, Int.ofNat 21, Int.ofNat 6,
    Int.negSucc 4, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8780, Int.negSucc 25805, Int.ofNat 18184, Int.negSucc 24689, Int.ofNat 19782, Int.negSucc 21472, Int.ofNat 21515, Int.negSucc 14971,
    Int.ofNat 21817, Int.negSucc 5479, Int.ofNat 18217, Int.ofNat 3461, Int.ofNat 7984, Int.ofNat 6319, Int.negSucc 8565, Int.ofNat 2846,
    Int.negSucc 21735, Int.ofNat 3419, Int.negSucc 13963, Int.ofNat 11444, Int.ofNat 11969, Int.ofNat 899, Int.ofNat 12471, Int.negSucc 21618,
    Int.negSucc 12785, Int.ofNat 14507, Int.ofNat 9362, Int.negSucc 2646, Int.negSucc 8756, Int.ofNat 272, Int.ofNat 5744, Int.negSucc 905,
    Int.negSucc 2313, Int.ofNat 756, Int.ofNat 575, Int.negSucc 315, Int.negSucc 79, Int.ofNat 82, Int.ofNat 0, Int.negSucc 14,
    Int.ofNat 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 13377, Int.ofNat 43082, Int.negSucc 27917, Int.ofNat 40883, Int.negSucc 31060, Int.ofNat 34905, Int.negSucc 35060, Int.ofNat 23412,
    Int.negSucc 37511, Int.ofNat 7435, Int.negSucc 33844, Int.negSucc 6432, Int.negSucc 17764, Int.negSucc 9038, Int.ofNat 12511, Int.negSucc 2118,
    Int.ofNat 39981, Int.negSucc 5976, Int.ofNat 28180, Int.negSucc 23466, Int.negSucc 22618, Int.negSucc 1361, Int.negSucc 25495, Int.ofNat 42359,
    Int.ofNat 26839, Int.negSucc 30773, Int.negSucc 18451, Int.ofNat 7851, Int.ofNat 15683, Int.negSucc 1638, Int.negSucc 9995, Int.ofNat 1844,
    Int.ofNat 4010, Int.negSucc 1357, Int.negSucc 1003, Int.ofNat 553, Int.ofNat 140, Int.negSucc 144, Int.negSucc 1, Int.ofNat 25,
    Int.negSucc 4, Int.negSucc 2, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7790, Int.ofNat 18443, Int.negSucc 16077, Int.ofNat 18192, Int.negSucc 17225, Int.ofNat 16878, Int.negSucc 18001, Int.ofNat 13317,
    Int.negSucc 16768, Int.ofNat 7024, Int.negSucc 11777, Int.negSucc 308, Int.negSucc 2537, Int.negSucc 4762, Int.ofNat 8030, Int.negSucc 4137,
    Int.ofNat 12731, Int.negSucc 2885, Int.ofNat 5572, Int.negSucc 5337, Int.negSucc 5903, Int.negSucc 945, Int.negSucc 3851, Int.ofNat 10591,
    Int.ofNat 3303, Int.negSucc 4930, Int.negSucc 4324, Int.negSucc 553, Int.ofNat 5707, Int.ofNat 192, Int.negSucc 3843, Int.ofNat 722,
    Int.ofNat 1469, Int.negSucc 577, Int.negSucc 330, Int.ofNat 224, Int.ofNat 33, Int.negSucc 54, Int.ofNat 4, Int.ofNat 8,
    Int.negSucc 2, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8831, Int.negSucc 25649, Int.ofNat 19685, Int.negSucc 26200, Int.ofNat 25329, Int.negSucc 26028, Int.ofNat 33006, Int.negSucc 23236,
    Int.ofNat 39163, Int.negSucc 16932, Int.ofNat 37777, Int.negSucc 9197, Int.ofNat 22307, Int.negSucc 4102, Int.negSucc 6871, Int.negSucc 656,
    Int.negSucc 31778, Int.ofNat 10513, Int.negSucc 22966, Int.ofNat 23789, Int.ofNat 14052, Int.ofNat 715, Int.ofNat 15056, Int.negSucc 33185,
    Int.negSucc 16213, Int.ofNat 24053, Int.ofNat 16002, Int.negSucc 10170, Int.negSucc 14124, Int.ofNat 6020, Int.ofNat 7536, Int.negSucc 3879,
    Int.negSucc 2334, Int.ofNat 1743, Int.ofNat 363, Int.negSucc 523, Int.ofNat 14, Int.ofNat 106, Int.negSucc 22, Int.negSucc 14,
    Int.ofNat 6, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]
]

private def cd_HH_l3b_c7_snd_p4 : List (List Int) := [
  [
    Int.negSucc 6172, Int.ofNat 18724, Int.negSucc 13067, Int.ofNat 18177, Int.negSucc 15024, Int.ofNat 16323, Int.negSucc 17520, Int.ofNat 12206,
    Int.negSucc 19098, Int.ofNat 5883, Int.negSucc 17262, Int.negSucc 268, Int.negSucc 9074, Int.negSucc 2521, Int.ofNat 5608, Int.negSucc 1170,
    Int.ofNat 18156, Int.negSucc 3863, Int.ofNat 12550, Int.negSucc 11055, Int.negSucc 9465, Int.negSucc 542, Int.negSucc 10294, Int.ofNat 18526,
    Int.ofNat 10786, Int.negSucc 13036, Int.negSucc 8452, Int.ofNat 3656, Int.ofNat 7511, Int.negSucc 1347, Int.negSucc 4573, Int.ofNat 1223,
    Int.ofNat 1714, Int.negSucc 737, Int.negSucc 389, Int.ofNat 270, Int.ofNat 42, Int.negSucc 65, Int.ofNat 3, Int.ofNat 10,
    Int.negSucc 2, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10917, Int.negSucc 35020, Int.ofNat 22424, Int.negSucc 32828, Int.ofNat 23940, Int.negSucc 27229, Int.ofNat 25645, Int.negSucc 16985,
    Int.ofNat 26071, Int.negSucc 3211, Int.ofNat 22417, Int.ofNat 8390, Int.ofNat 10613, Int.ofNat 10013, Int.negSucc 10683, Int.ofNat 2677,
    Int.negSucc 29771, Int.ofNat 3039, Int.negSucc 20376, Int.ofNat 15801, Int.ofNat 17720, Int.ofNat 1178, Int.ofNat 19811, Int.negSucc 31271,
    Int.negSucc 20656, Int.ofNat 22358, Int.ofNat 13174, Int.negSucc 4374, Int.negSucc 11330, Int.negSucc 144, Int.ofNat 7642, Int.negSucc 743,
    Int.negSucc 3241, Int.ofNat 851, Int.ofNat 865, Int.negSucc 396, Int.negSucc 136, Int.ofNat 111, Int.ofNat 6, Int.negSucc 20,
    Int.ofNat 2, Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 11574, Int.negSucc 29792, Int.ofNat 23512, Int.negSucc 28555, Int.ofNat 24190, Int.negSucc 24926, Int.ofNat 24021, Int.negSucc 17417,
    Int.ofNat 21273, Int.negSucc 6032, Int.ofNat 14140, Int.ofNat 5541, Int.ofNat 1991, Int.ofNat 10538, Int.negSucc 12210, Int.ofNat 6347,
    Int.negSucc 19433, Int.ofNat 2326, Int.negSucc 9222, Int.ofNat 6853, Int.ofNat 10622, Int.ofNat 1378, Int.ofNat 8724, Int.negSucc 16841,
    Int.negSucc 8091, Int.ofNat 8666, Int.ofNat 6579, Int.ofNat 1511, Int.negSucc 8010, Int.negSucc 1729, Int.ofNat 5851, Int.negSucc 255,
    Int.negSucc 2482, Int.ofNat 622, Int.ofNat 646, Int.negSucc 302, Int.negSucc 96, Int.ofNat 84, Int.ofNat 2, Int.negSucc 15,
    Int.ofNat 2, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 20652, Int.ofNat 62419, Int.negSucc 43929, Int.ofNat 60761, Int.negSucc 51083, Int.ofNat 54876, Int.negSucc 60321, Int.ofNat 41503,
    Int.negSucc 66463, Int.ofNat 20786, Int.negSucc 60622, Int.ofNat 628, Int.negSucc 32407, Int.negSucc 6675, Int.ofNat 18577, Int.negSucc 2701,
    Int.ofNat 62170, Int.negSucc 13654, Int.ofNat 43130, Int.negSucc 39479, Int.negSucc 31991, Int.negSucc 2035, Int.negSucc 34602, Int.ofNat 64668,
    Int.ofNat 36449, Int.negSucc 46084, Int.negSucc 29136, Int.ofNat 14055, Int.ofNat 25777, Int.negSucc 5669, Int.negSucc 15458, Int.ofNat 4619,
    Int.ofNat 5692, Int.negSucc 2626, Int.negSucc 1257, Int.ofNat 934, Int.ofNat 125, Int.negSucc 221, Int.ofNat 16, Int.ofNat 35,
    Int.negSucc 8, Int.negSucc 3, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7316, Int.ofNat 17033, Int.negSucc 13769, Int.ofNat 15282, Int.negSucc 10990, Int.ofNat 11297, Int.negSucc 6002, Int.ofNat 4632,
    Int.ofNat 885, Int.negSucc 4107, Int.ofNat 7915, Int.negSucc 12060, Int.ofNat 11715, Int.negSucc 14238, Int.ofNat 9263, Int.negSucc 7257,
    Int.ofNat 1755, Int.ofNat 4088, Int.negSucc 4087, Int.ofNat 7053, Int.negSucc 3072, Int.negSucc 1142, Int.negSucc 318, Int.negSucc 1707,
    Int.negSucc 1075, Int.ofNat 5049, Int.ofNat 2688, Int.negSucc 7826, Int.ofNat 38, Int.ofNat 5611, Int.negSucc 1768, Int.negSucc 2126,
    Int.ofNat 1292, Int.ofNat 397, Int.negSucc 489, Int.ofNat 9, Int.ofNat 115, Int.negSucc 27, Int.negSucc 17, Int.ofNat 8,
    Int.ofNat 1, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16152, Int.negSucc 47747, Int.ofNat 34630, Int.negSucc 46957, Int.ofNat 40991, Int.negSucc 43326, Int.ofNat 49257, Int.negSucc 34129,
    Int.ofNat 54919, Int.negSucc 19069, Int.ofNat 50401, Int.negSucc 3701, Int.ofNat 27237, Int.ofNat 2886, Int.negSucc 14271, Int.ofNat 1742,
    Int.negSucc 49171, Int.ofNat 12085, Int.negSucc 34013, Int.ofNat 32314, Int.ofNat 24367, Int.ofNat 1592, Int.ofNat 25942, Int.negSucc 50998,
    Int.negSucc 27373, Int.ofNat 36207, Int.ofNat 23232, Int.negSucc 11888, Int.negSucc 20779, Int.ofNat 5518, Int.ofNat 12164, Int.negSucc 4203,
    Int.negSucc 4321, Int.ofNat 2234, Int.ofNat 897, Int.negSucc 760, Int.negSucc 70, Int.ofNat 173, Int.negSucc 18, Int.negSucc 26,
    Int.ofNat 7, Int.ofNat 2, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 2578, Int.negSucc 5154, Int.ofNat 3858, Int.negSucc 3512, Int.negSucc 22, Int.negSucc 274, Int.negSucc 6129, Int.ofNat 4238,
    Int.negSucc 13023, Int.ofNat 9122, Int.negSucc 17494, Int.ofNat 12619, Int.negSucc 15238, Int.ofNat 12138, Int.negSucc 4608, Int.ofNat 5249,
    Int.ofNat 7878, Int.negSucc 6526, Int.ofNat 9328, Int.negSucc 12083, Int.negSucc 1413, Int.ofNat 626, Int.negSucc 3362, Int.ofNat 10406,
    Int.ofNat 4618, Int.negSucc 10023, Int.negSucc 6524, Int.ofNat 8550, Int.ofNat 4234, Int.negSucc 6052, Int.negSucc 925, Int.ofNat 2837,
    Int.negSucc 305, Int.negSucc 849, Int.ofNat 279, Int.ofNat 154, Int.negSucc 97, Int.negSucc 10, Int.ofNat 20, Int.negSucc 2,
    Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 7923, Int.ofNat 23249, Int.negSucc 16969, Int.ofNat 22859, Int.negSucc 20034, Int.ofNat 21079, Int.negSucc 23995, Int.ofNat 16583,
    Int.negSucc 26651, Int.ofNat 9227, Int.negSucc 24342, Int.ofNat 1723, Int.negSucc 13028, Int.negSucc 1483, Int.ofNat 7044, Int.negSucc 870,
    Int.ofNat 23771, Int.negSucc 5803, Int.ofNat 16322, Int.negSucc 15620, Int.negSucc 11768, Int.negSucc 817, Int.negSucc 12420, Int.ofNat 24701,
    Int.ofNat 13092, Int.negSucc 17500, Int.negSucc 11167, Int.ofNat 5726, Int.ofNat 10042, Int.negSucc 2661, Int.negSucc 5891, Int.ofNat 2034,
    Int.ofNat 2094, Int.negSucc 1083, Int.negSucc 435, Int.ofNat 368, Int.ofNat 34, Int.negSucc 84, Int.ofNat 8, Int.ofNat 12,
    Int.negSucc 3, Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_HH_l3b_c7_snd_p5 : List (List Int) := [
  [
    Int.negSucc 699, Int.ofNat 1162, Int.negSucc 488, Int.ofNat 98, Int.ofNat 2187, Int.negSucc 1897, Int.ofNat 6259, Int.negSucc 4461,
    Int.ofNat 10569, Int.negSucc 6920, Int.ofNat 12810, Int.negSucc 8295, Int.ofNat 10159, Int.negSucc 7360, Int.ofNat 1984, Int.negSucc 2862,
    Int.negSucc 6578, Int.ofNat 4631, Int.negSucc 6612, Int.ofNat 8441, Int.ofNat 1537, Int.negSucc 285, Int.ofNat 2480, Int.negSucc 7901,
    Int.negSucc 3209, Int.ofNat 6952, Int.ofNat 4701, Int.negSucc 5439, Int.negSucc 3434, Int.ofNat 3921, Int.ofNat 1056, Int.negSucc 1945,
    Int.ofNat 30, Int.ofNat 626, Int.negSucc 146, Int.negSucc 127, Int.ofNat 60, Int.ofNat 13, Int.negSucc 14, Int.ofNat 0,
    Int.ofNat 2, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2733, Int.negSucc 8097, Int.ofNat 5783, Int.negSucc 7855, Int.ofNat 6636, Int.negSucc 7042, Int.ofNat 7708, Int.negSucc 5242,
    Int.ofNat 8345, Int.negSucc 2494, Int.ofNat 7461, Int.ofNat 147, Int.ofNat 3825, Int.ofNat 1050, Int.negSucc 2520, Int.ofNat 388,
    Int.negSucc 7795, Int.ofNat 1605, Int.negSucc 5268, Int.ofNat 4899, Int.ofNat 4040, Int.ofNat 313, Int.ofNat 4259, Int.negSucc 8172,
    Int.negSucc 4469, Int.ofNat 5787, Int.ofNat 3568, Int.negSucc 1704, Int.negSucc 3210, Int.ofNat 656, Int.ofNat 1952, Int.negSucc 557,
    Int.negSucc 727, Int.ofNat 325, Int.ofNat 163, Int.negSucc 117, Int.negSucc 17, Int.ofNat 28, Int.negSucc 1, Int.negSucc 4,
    Int.ofNat 1, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 328, Int.negSucc 681, Int.ofNat 249, Int.negSucc 181, Int.negSucc 947, Int.ofNat 761, Int.negSucc 2759, Int.ofNat 1982,
    Int.negSucc 4662, Int.ofNat 3159, Int.negSucc 5630, Int.ofNat 3811, Int.negSucc 4447, Int.ofNat 3351, Int.negSucc 895, Int.ofNat 1260,
    Int.ofNat 2760, Int.negSucc 2074, Int.ofNat 2779, Int.negSucc 3668, Int.negSucc 552, Int.ofNat 123, Int.negSucc 908, Int.ofNat 3315,
    Int.ofNat 1216, Int.negSucc 2916, Int.negSucc 1999, Int.ofNat 2379, Int.ofNat 1479, Int.negSucc 1759, Int.negSucc 433, Int.ofNat 874,
    Int.negSucc 32, Int.negSucc 278, Int.ofNat 71, Int.ofNat 55, Int.negSucc 28, Int.negSucc 5, Int.ofNat 6, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 726, Int.ofNat 2222, Int.negSucc 1487, Int.ofNat 2082, Int.negSucc 1572, Int.ofNat 1725, Int.negSucc 1655, Int.ofNat 1071,
    Int.negSucc 1637, Int.ofNat 189, Int.negSucc 1347, Int.negSucc 555, Int.negSucc 568, Int.negSucc 658, Int.ofNat 729, Int.negSucc 172,
    Int.ofNat 1812, Int.negSucc 158, Int.ofNat 1174, Int.negSucc 965, Int.negSucc 1074, Int.negSucc 99, Int.negSucc 1142, Int.ofNat 1937,
    Int.ofNat 1183, Int.negSucc 1369, Int.negSucc 766, Int.ofNat 260, Int.ofNat 686, Int.ofNat 11, Int.negSucc 469, Int.ofNat 46,
    Int.ofNat 199, Int.negSucc 53, Int.negSucc 53, Int.ofNat 24, Int.ofNat 8, Int.negSucc 6, Int.negSucc 0, Int.ofNat 1,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 218, Int.ofNat 539, Int.negSucc 311, Int.ofNat 363, Int.ofNat 63, Int.ofNat 18, Int.ofNat 639, Int.negSucc 458,
    Int.ofNat 1265, Int.negSucc 959, Int.ofNat 1633, Int.negSucc 1287, Int.ofNat 1372, Int.negSucc 1181, Int.ofNat 402, Int.negSucc 460,
    Int.negSucc 650, Int.ofNat 636, Int.negSucc 753, Int.ofNat 1080, Int.ofNat 42, Int.negSucc 50, Int.ofNat 157, Int.negSucc 848,
    Int.negSucc 257, Int.ofNat 805, Int.ofNat 548, Int.negSucc 762, Int.negSucc 380, Int.ofNat 579, Int.ofNat 72, Int.negSucc 277,
    Int.ofNat 38, Int.ofNat 82, Int.negSucc 30, Int.negSucc 14, Int.ofNat 10, Int.ofNat 0, Int.negSucc 2, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 177, Int.negSucc 568, Int.ofNat 344, Int.negSucc 505, Int.ofNat 309, Int.negSucc 364, Int.ofNat 248, Int.negSucc 137,
    Int.ofNat 167, Int.ofNat 135, Int.ofNat 73, Int.ofNat 335, Int.negSucc 42, Int.ofNat 312, Int.negSucc 202, Int.ofNat 75,
    Int.negSucc 334, Int.negSucc 65, Int.negSucc 191, Int.ofNat 93, Int.ofNat 258, Int.ofNat 29, Int.ofNat 277, Int.negSucc 367,
    Int.negSucc 280, Int.ofNat 254, Int.ofNat 111, Int.ofNat 19, Int.negSucc 100, Int.negSucc 78, Int.ofNat 94, Int.ofNat 29,
    Int.negSucc 51, Int.negSucc 0, Int.ofNat 16, Int.negSucc 3, Int.negSucc 3, Int.ofNat 1, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 110, Int.negSucc 282, Int.ofNat 193, Int.negSucc 235, Int.ofNat 110, Int.negSucc 136, Int.negSucc 22, Int.ofNat 13,
    Int.negSucc 180, Int.ofNat 189, Int.negSucc 300, Int.ofNat 326, Int.negSucc 302, Int.ofNat 328, Int.negSucc 155, Int.ofNat 140,
    Int.ofNat 44, Int.negSucc 133, Int.ofNat 120, Int.negSucc 212, Int.ofNat 48, Int.ofNat 17, Int.ofNat 15, Int.ofNat 106,
    Int.ofNat 10, Int.negSucc 139, Int.negSucc 89, Int.ofNat 184, Int.ofNat 44, Int.negSucc 143, Int.ofNat 14, Int.ofNat 62,
    Int.negSucc 22, Int.negSucc 15, Int.ofNat 10, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 51, Int.ofNat 164, Int.negSucc 96, Int.ofNat 143, Int.negSucc 78, Int.ofNat 96, Int.negSucc 47, Int.ofNat 22,
    Int.negSucc 11, Int.negSucc 62, Int.ofNat 20, Int.negSucc 123, Int.ofNat 43, Int.negSucc 112, Int.ofNat 62, Int.negSucc 29,
    Int.ofNat 74, Int.ofNat 33, Int.ofNat 35, Int.negSucc 0, Int.negSucc 69, Int.negSucc 8, Int.negSucc 73, Int.ofNat 80,
    Int.ofNat 73, Int.negSucc 52, Int.negSucc 17, Int.negSucc 22, Int.ofNat 17, Int.ofNat 35, Int.negSucc 23, Int.negSucc 14,
    Int.ofNat 14, Int.ofNat 2, Int.negSucc 5, Int.ofNat 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def cd_HH_l3b_c7_snd_p6 : List (List Int) := [
  [
    Int.negSucc 38, Int.ofNat 99, Int.negSucc 73, Int.ofNat 89, Int.negSucc 61, Int.ofNat 67, Int.negSucc 39, Int.ofNat 30,
    Int.negSucc 8, Int.negSucc 18, Int.ofNat 24, Int.negSucc 62, Int.ofNat 46, Int.negSucc 72, Int.ofNat 47, Int.negSucc 35,
    Int.ofNat 27, Int.ofNat 17, Int.negSucc 3, Int.ofNat 24, Int.negSucc 26, Int.negSucc 4, Int.negSucc 17, Int.ofNat 10,
    Int.ofNat 11, Int.ofNat 9, Int.ofNat 3, Int.negSucc 34, Int.ofNat 7, Int.ofNat 27, Int.negSucc 12, Int.negSucc 9,
    Int.ofNat 8, Int.ofNat 1, Int.negSucc 2, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 17, Int.negSucc 52, Int.ofNat 33, Int.negSucc 46, Int.ofNat 28, Int.negSucc 33, Int.ofNat 21, Int.negSucc 12,
    Int.ofNat 11, Int.ofNat 12, Int.ofNat 1, Int.ofNat 32, Int.negSucc 9, Int.ofNat 31, Int.negSucc 20, Int.ofNat 9,
    Int.negSucc 26, Int.negSucc 7, Int.negSucc 12, Int.ofNat 2, Int.ofNat 21, Int.ofNat 2, Int.ofNat 22, Int.negSucc 26,
    Int.negSucc 21, Int.ofNat 16, Int.ofNat 7, Int.ofNat 6, Int.negSucc 7, Int.negSucc 9, Int.ofNat 8, Int.ofNat 3,
    Int.negSucc 4, Int.negSucc 0, Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 9, Int.negSucc 24, Int.ofNat 19, Int.negSucc 22, Int.ofNat 17, Int.negSucc 18, Int.ofNat 15, Int.negSucc 11,
    Int.ofNat 10, Int.negSucc 1, Int.ofNat 3, Int.ofNat 8, Int.negSucc 4, Int.ofNat 12, Int.negSucc 10, Int.ofNat 7,
    Int.negSucc 11, Int.negSucc 0, Int.negSucc 3, Int.negSucc 0, Int.ofNat 7, Int.ofNat 1, Int.ofNat 5, Int.negSucc 7,
    Int.negSucc 4, Int.ofNat 1, Int.ofNat 2, Int.ofNat 5, Int.negSucc 4, Int.negSucc 3, Int.ofNat 4, Int.ofNat 1,
    Int.negSucc 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 5, Int.ofNat 15, Int.negSucc 10, Int.ofNat 13, Int.negSucc 9, Int.ofNat 10, Int.negSucc 8, Int.ofNat 5,
    Int.negSucc 6, Int.negSucc 0, Int.negSucc 3, Int.negSucc 6, Int.ofNat 0, Int.negSucc 7, Int.ofNat 5, Int.negSucc 2,
    Int.ofNat 9, Int.ofNat 0, Int.ofNat 4, Int.negSucc 2, Int.negSucc 6, Int.negSucc 0, Int.negSucc 6, Int.ofNat 8,
    Int.ofNat 5, Int.negSucc 5, Int.negSucc 3, Int.negSucc 0, Int.ofNat 3, Int.ofNat 1, Int.negSucc 2, Int.negSucc 0,
    Int.ofNat 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1, Int.ofNat 4, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 3, Int.negSucc 3, Int.ofNat 2,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 1, Int.ofNat 1, Int.negSucc 1,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, Int.ofNat 1,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1, Int.negSucc 3, Int.ofNat 2, Int.negSucc 3, Int.ofNat 2, Int.negSucc 2, Int.ofNat 2, Int.negSucc 1,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 1, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.negSucc 1, Int.ofNat 0,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.ofNat 1, Int.ofNat 0, Int.ofNat 1, Int.negSucc 2,
    Int.negSucc 1, Int.ofNat 1, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
],
  [
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.negSucc 0,
    Int.negSucc 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

def cd_HH_l3b_c7_snd_M : List (List Int) := cd_HH_l3b_c7_snd_p0 ++ cd_HH_l3b_c7_snd_p1 ++ cd_HH_l3b_c7_snd_p2 ++ cd_HH_l3b_c7_snd_p3 ++ cd_HH_l3b_c7_snd_p4 ++ cd_HH_l3b_c7_snd_p5 ++ cd_HH_l3b_c7_snd_p6
def cd_HH_l3b_c7_snd : List (List Int) × Nat := (cd_HH_l3b_c7_snd_M, 1082635852)

def cd_HH_l3b_c7 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_HH_l3b_c7_fst, cd_HH_l3b_c7_snd)
theorem cert_cd_HH_l3b_c7 :
    bTube2DPairEq (fBuildCdChunk false false 28 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      cd_HH_l3b_c7 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
