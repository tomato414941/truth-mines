import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_ccc3_p0 : List (List Int) := [
  [
    Int.ofNat 7590618977707, Int.negSucc 14107198411544, Int.ofNat 11221119259703, Int.negSucc 7389099766529, Int.ofNat 3652925852022, Int.negSucc 837436958554, Int.negSucc 701007753780, Int.ofNat 1093988726823,
    Int.negSucc 781843837760, Int.ofNat 257527051871, Int.ofNat 134614890374, Int.negSucc 271969288208, Int.ofNat 206855658446, Int.negSucc 62898978568, Int.negSucc 56089442395, Int.ofNat 106821802565,
    Int.negSucc 98857241266, Int.ofNat 64262967190, Int.negSucc 30749010968, Int.ofNat 10538359646, Int.negSucc 2891570313, Int.ofNat 1828767955, Int.negSucc 2161387182, Int.ofNat 1617060704,
    Int.negSucc 229284972, Int.negSucc 1082216865, Int.ofNat 1579798432, Int.negSucc 1150760438, Int.ofNat 237515023, Int.ofNat 531572820, Int.negSucc 754275643, Int.ofNat 458821054,
    Int.ofNat 10903764, Int.negSucc 298573717, Int.ofNat 280412399, Int.negSucc 81689983, Int.negSucc 91043063, Int.ofNat 125808180, Int.negSucc 54638520, Int.negSucc 25221078,
    Int.ofNat 49811309, Int.negSucc 25158751, Int.negSucc 7034192, Int.ofNat 18570237, Int.negSucc 10293277, Int.negSucc 1377888, Int.ofNat 6467426, Int.negSucc 5442422,
    Int.ofNat 806974, Int.ofNat 3125867, Int.negSucc 4688215, Int.ofNat 1181253, Int.ofNat 5891230, Int.negSucc 2459615, Int.negSucc 4846055, Int.ofNat 1416465,
    Int.ofNat 2371398, Int.negSucc 617400, Int.negSucc 335211, Int.ofNat 556098, Int.negSucc 531311, Int.negSucc 712371, Int.ofNat 584837, Int.ofNat 827283,
    Int.negSucc 212539, Int.negSucc 782421, Int.negSucc 375257, Int.ofNat 279360, Int.ofNat 542327, Int.ofNat 313207, Int.negSucc 24581, Int.negSucc 161601,
    Int.negSucc 146016, Int.negSucc 77658, Int.negSucc 19784, Int.ofNat 2315, Int.ofNat 7205, Int.ofNat 5081, Int.ofNat 2420, Int.ofNat 997
],
  [
    Int.ofNat 5799643061878, Int.negSucc 10972486525650, Int.ofNat 9260716165095, Int.negSucc 6904586283008, Int.ofNat 4452137642471, Int.negSucc 2371490086670, Int.ofNat 921161860789, Int.negSucc 122100920386,
    Int.negSucc 177694618146, Int.ofNat 194786459387, Int.negSucc 114779036107, Int.ofNat 44811914833, Int.negSucc 16429580930, Int.ofNat 17296843679, Int.negSucc 25015733907, Int.ofNat 26473593726,
    Int.negSucc 20734893858, Int.ofNat 12903572752, Int.negSucc 7480374086, Int.ofNat 5564626589, Int.negSucc 5644311171, Int.ofNat 5655596692, Int.negSucc 4447247032, Int.ofNat 2111886976,
    Int.ofNat 446812421, Int.negSucc 2200411156, Int.ofNat 2568750809, Int.negSucc 1686478604, Int.ofNat 267843758, Int.ofNat 840571553, Int.negSucc 1143905820, Int.ofNat 717681618,
    Int.negSucc 36879317, Int.negSucc 410396463, Int.ofNat 433927485, Int.negSucc 174975415, Int.negSucc 91611740, Int.ofNat 185852555, Int.negSucc 114028858, Int.negSucc 6142628,
    Int.ofNat 69524554, Int.negSucc 55618879, Int.ofNat 8098751, Int.ofNat 24997520, Int.negSucc 25819467, Int.ofNat 8179634, Int.ofNat 8929490, Int.negSucc 15051636,
    Int.ofNat 6728374, Int.ofNat 5635129, Int.negSucc 12144920, Int.ofNat 4476765, Int.ofNat 12247920, Int.negSucc 6606557, Int.negSucc 9044911, Int.ofNat 3599475,
    Int.ofNat 3936552, Int.negSucc 1309352, Int.negSucc 123821, Int.ofNat 878436, Int.negSucc 1292316, Int.negSucc 1165507, Int.ofNat 1183538, Int.ofNat 1502471,
    Int.negSucc 355926, Int.negSucc 1534613, Int.negSucc 807003, Int.ofNat 593994, Int.ofNat 1096131, Int.ofNat 600003, Int.negSucc 39349, Int.negSucc 325958,
    Int.negSucc 294821, Int.negSucc 150863, Int.negSucc 41090, Int.ofNat 5580, Int.ofNat 14283, Int.ofNat 10091, Int.ofNat 4869, Int.ofNat 1949
],
  [
    Int.negSucc 8945044422942, Int.ofNat 16429760306527, Int.negSucc 12520561326306, Int.ofNat 7378665665576, Int.negSucc 2466288352495, Int.negSucc 1063825294299, Int.ofNat 2729093810239, Int.negSucc 2750757516552,
    Int.ofNat 1801138399371, Int.negSucc 632248445264, Int.negSucc 225420598259, Int.ofNat 582081218472, Int.negSucc 528258209709, Int.ofNat 280430401894, Int.negSucc 34924775162, Int.negSucc 107237689335,
    Int.ofNat 139305537568, Int.negSucc 105306124101, Int.ofNat 54314264445, Int.negSucc 15681046931, Int.negSucc 3220001790, Int.ofNat 7547758956, Int.negSucc 5119190324, Int.ofNat 1363039957,
    Int.ofNat 1318304517, Int.negSucc 2393442247, Int.ofNat 2138566124, Int.negSucc 1133650995, Int.ofNat 25300004, Int.ofNat 687676864, Int.negSucc 819417622, Int.ofNat 508263352,
    Int.negSucc 61543098, Int.negSucc 245452030, Int.ofNat 301882527, Int.negSucc 167587781, Int.negSucc 12758092, Int.ofNat 116244447, Int.negSucc 107834587, Int.ofNat 32295368,
    Int.ofNat 36499008, Int.negSucc 54749563, Int.ofNat 27668074, Int.ofNat 10636955, Int.negSucc 27740355, Int.ofNat 18232694, Int.ofNat 3308344, Int.negSucc 17528882,
    Int.ofNat 11817846, Int.ofNat 3897233, Int.negSucc 14189109, Int.ofNat 6958064, Int.ofNat 12051746, Int.negSucc 8231476, Int.negSucc 8089407, Int.ofNat 4177367,
    Int.ofNat 3114299, Int.negSucc 1226896, Int.ofNat 321181, Int.ofNat 571573, Int.negSucc 1430075, Int.negSucc 903419, Int.ofNat 1163217, Int.ofNat 1378922,
    Int.negSucc 303315, Int.negSucc 1534582, Int.negSucc 832828, Int.ofNat 646869, Int.ofNat 1097846, Int.ofNat 571250, Int.negSucc 36903, Int.negSucc 332061,
    Int.negSucc 294723, Int.negSucc 145535, Int.negSucc 41312, Int.ofNat 6898, Int.ofNat 14121, Int.ofNat 10000, Int.ofNat 4825, Int.ofNat 1886
],
  [
    Int.negSucc 13925217569665, Int.ofNat 26061148773344, Int.negSucc 21206403158498, Int.ofNat 14624769031811, Int.negSucc 7972596628703, Int.ofNat 2642502278931, Int.ofNat 642862876926, Int.negSucc 1919272304725,
    Int.ofNat 1771622776719, Int.negSucc 975140911027, Int.ofNat 169860399869, Int.ofNat 308140536985, Int.negSucc 418426407604, Int.ofNat 295352109567, Int.negSucc 108046484153, Int.negSucc 30515885132,
    Int.ofNat 86286160332, Int.negSucc 79540823737, Int.ofNat 47211270959, Int.negSucc 16907965250, Int.negSucc 537465763, Int.ofNat 6203276173, Int.negSucc 5304763544, Int.ofNat 2269508256,
    Int.ofNat 520916469, Int.negSucc 2141123621, Int.ofNat 2408549844, Int.negSucc 1602914438, Int.ofNat 343465149, Int.ofNat 671635435, Int.negSucc 1011828254, Int.ofNat 704583508,
    Int.negSucc 123796774, Int.negSucc 310373844, Int.ofNat 396015752, Int.negSucc 207929723, Int.negSucc 35546127, Int.ofNat 157824833, Int.negSucc 126380402, Int.ofNat 21961100,
    Int.ofNat 54750328, Int.negSucc 61630246, Int.ofNat 21819234, Int.ofNat 18573119, Int.negSucc 29549819, Int.ofNat 14753473, Int.ofNat 6498666, Int.negSucc 17457098,
    Int.ofNat 9956506, Int.ofNat 4890099, Int.negSucc 13690951, Int.ofNat 6336734, Int.ofNat 12213110, Int.negSucc 8259459, Int.negSucc 8396986, Int.ofNat 4510461,
    Int.ofNat 3321232, Int.negSucc 1521607, Int.ofNat 281511, Int.ofNat 718095, Int.negSucc 1508239, Int.negSucc 932841, Int.ofNat 1280892, Int.ofNat 1356297,
    Int.negSucc 405237, Int.negSucc 1520071, Int.negSucc 782045, Int.ofNat 663379, Int.ofNat 1105745, Int.ofNat 552203, Int.negSucc 58958, Int.negSucc 331812,
    Int.negSucc 293053, Int.negSucc 141483, Int.negSucc 37899, Int.ofNat 7068, Int.ofNat 14596, Int.ofNat 9642, Int.ofNat 4778, Int.ofNat 1791
],
  [
    Int.negSucc 5505049100011, Int.ofNat 10940743935716, Int.negSucc 10635286115085, Int.ofNat 9874306887721, Int.negSucc 8486926340947, Int.ofNat 6507851403489, Int.negSucc 4219455773563, Int.ofNat 2051789916619,
    Int.negSucc 400880006317, Int.negSucc 530240897027, Int.ofNat 786156788044, Int.negSucc 595592503854, Int.ofNat 241632067723, Int.ofNat 58019480000, Int.negSucc 207240113910, Int.ofNat 217232538908,
    Int.negSucc 152410603313, Int.ofNat 76673199122, Int.negSucc 25096165590, Int.ofNat 3056601486, Int.ofNat 64877235, Int.ofNat 3113271505, Int.negSucc 5071773721, Int.ofNat 3911981905,
    Int.negSucc 926724850, Int.negSucc 1843952516, Int.ofNat 3024928259, Int.negSucc 2397983900, Int.ofNat 739137148, Int.ofNat 790555669, Int.negSucc 1375248724, Int.ofNat 964038988,
    Int.negSucc 126977683, Int.negSucc 468357928, Int.ofNat 527982099, Int.negSucc 215917865, Int.negSucc 110197614, Int.ofNat 218238506, Int.negSucc 124293157, Int.negSucc 16819865,
    Int.ofNat 80401709, Int.negSucc 54785994, Int.ofNat 1110492, Int.ofNat 27885226, Int.negSucc 22468412, Int.ofNat 4209815, Int.ofNat 8560740, Int.negSucc 11905615,
    Int.ofNat 5285998, Int.ofNat 4028307, Int.negSucc 10177406, Int.ofNat 5134709, Int.ofNat 10786293, Int.negSucc 7019787, Int.negSucc 8505759, Int.ofNat 3902226,
    Int.ofNat 4030818, Int.negSucc 1439712, Int.negSucc 335628, Int.ofNat 895559, Int.negSucc 1238638, Int.negSucc 1152455, Int.ofNat 1310635, Int.ofNat 1500863,
    Int.negSucc 574156, Int.negSucc 1581109, Int.negSucc 640312, Int.ofNat 682171, Int.ofNat 1082163, Int.ofNat 551714, Int.negSucc 95599, Int.negSucc 337033,
    Int.negSucc 282825, Int.negSucc 140113, Int.negSucc 32122, Int.ofNat 7626, Int.ofNat 14577, Int.ofNat 9602, Int.ofNat 4475, Int.ofNat 1763
],
  [
    Int.ofNat 10657317812301, Int.negSucc 19320579579253, Int.ofNat 14012880454257, Int.negSucc 7122493758012, Int.ofNat 708050179574, Int.ofNat 3648369997694, Int.negSucc 5348701807630, Int.ofNat 4800991984497,
    Int.negSucc 3027228966083, Int.ofNat 1113749378696, Int.ofNat 216026852303, Int.negSucc 749838299963, Int.ofNat 672562638114, Int.negSucc 326549450394, Int.negSucc 621256613, Int.ofNat 174205854919,
    Int.negSucc 197403745955, Int.ofNat 139869353428, Int.negSucc 70264780312, Int.ofNat 24135922351, Int.negSucc 5339390354, Int.ofNat 2554999016, Int.negSucc 4038381380, Int.ofNat 3888338299,
    Int.negSucc 1528668325, Int.negSucc 1259413602, Int.ofNat 2777558812, Int.negSucc 2489703582, Int.ofNat 1004596612, Int.ofNat 548208847, Int.negSucc 1280764655, Int.ofNat 1020781035,
    Int.negSucc 246094495, Int.negSucc 385471047, Int.ofNat 520947664, Int.negSucc 258085046, Int.negSucc 69045243, Int.ofNat 206647160, Int.negSucc 137071868, Int.negSucc 435241,
    Int.ofNat 74299783, Int.negSucc 58466744, Int.ofNat 6943566, Int.ofNat 25334459, Int.negSucc 23386976, Int.ofNat 6150084, Int.ofNat 7342319, Int.negSucc 11899651,
    Int.ofNat 6096667, Int.ofNat 3160813, Int.negSucc 9982895, Int.ofNat 6050087, Int.ofNat 10145606, Int.negSucc 7749796, Int.negSucc 8034709, Int.ofNat 4355970,
    Int.ofNat 3858332, Int.negSucc 1611341, Int.negSucc 287100, Int.ofNat 890204, Int.negSucc 1298753, Int.negSucc 1084534, Int.ofNat 1410098, Int.ofNat 1444006,
    Int.negSucc 691790, Int.negSucc 1582421, Int.negSucc 555821, Int.ofNat 736779, Int.ofNat 1073892, Int.ofNat 515270, Int.negSucc 123827, Int.negSucc 343694,
    Int.negSucc 275189, Int.negSucc 132961, Int.negSucc 27787, Int.ofNat 9264, Int.ofNat 14324, Int.ofNat 9486, Int.ofNat 4158, Int.ofNat 1694
],
  [
    Int.ofNat 16400322409612, Int.negSucc 31163403880648, Int.ofNat 26629160444324, Int.negSucc 20209024484898, Int.ofNat 13231254663060, Int.negSucc 6950853180667, Int.ofNat 2226948369894, Int.ofNat 629372139536,
    Int.negSucc 1811026671922, Int.ofNat 1826538057979, Int.negSucc 1263595639709, Int.ofNat 598192325838, Int.negSucc 102645286227, Int.negSucc 146636095117, Int.ofNat 199524244358, Int.negSucc 149964512835,
    Int.ofNat 77307912480, Int.negSucc 23285287056, Int.negSucc 3355290299, Int.ofNat 10745064761, Int.negSucc 9683255087, Int.ofNat 6863552829, Int.negSucc 4474350974, Int.ofNat 2471249044,
    Int.negSucc 582492807, Int.negSucc 992769993, Int.ofNat 1826166995, Int.negSucc 1718658434, Int.ofNat 905106101, Int.ofNat 80237666, Int.negSucc 717751244, Int.ofNat 779828130,
    Int.negSucc 400930894, Int.negSucc 71720867, Int.ofNat 332554147, Int.negSucc 293979782, Int.ofNat 83233224, Int.ofNat 101081382, Int.negSucc 145731528, Int.ofNat 71392994,
    Int.ofNat 24197645, Int.negSucc 64382469, Int.ofNat 41510938, Int.ofNat 4190940, Int.negSucc 29241444, Int.ofNat 22838191, Int.negSucc 616410, Int.negSucc 16679841,
    Int.ofNat 14158674, Int.ofNat 722431, Int.negSucc 13273411, Int.ofNat 10178050, Int.ofNat 9678375, Int.negSucc 10806268, Int.negSucc 6297374, Int.ofNat 5724884,
    Int.ofNat 2383785, Int.negSucc 1712692, Int.ofNat 544220, Int.ofNat 429446, Int.negSucc 1622872, Int.negSucc 592570, Int.ofNat 1470518, Int.ofNat 1162017,
    Int.negSucc 689874, Int.negSucc 1547786, Int.negSucc 542332, Int.ofNat 846350, Int.ofNat 1071920, Int.ofNat 438950, Int.negSucc 138539, Int.negSucc 352175,
    Int.negSucc 270859, Int.negSucc 119103, Int.negSucc 25295, Int.ofNat 11657, Int.ofNat 14169, Int.ofNat 9020, Int.ofNat 3983, Int.ofNat 1518
],
  [
    Int.ofNat 5196582614972, Int.negSucc 11023299858147, Int.ofNat 12527191799681, Int.negSucc 13949789182055, Int.ofNat 14266072142284, Int.negSucc 12898643270033, Int.ofNat 9982730073670, Int.negSucc 6263558994306,
    Int.ofNat 2717702635536, Int.negSucc 122378317535, Int.negSucc 1211223773051, Int.ofNat 1447029812726, Int.negSucc 1030405217623, Int.ofNat 433429445865, Int.ofNat 27573252823, Int.negSucc 243925796930,
    Int.ofNat 259906541567, Int.negSucc 178250162942, Int.ofNat 85797782813, Int.negSucc 24199475523, Int.negSucc 2855762043, Int.ofNat 8561094804, Int.negSucc 6233655512, Int.ofNat 2958785425,
    Int.negSucc 660942693, Int.negSucc 774110184, Int.ofNat 1553822829, Int.negSucc 1637038831, Int.ofNat 1070801770, Int.negSucc 187571469, Int.negSucc 537073376, Int.ofNat 775589624,
    Int.negSucc 524628923, Int.ofNat 58771770, Int.ofNat 286658900, Int.negSucc 336435694, Int.ofNat 151665602, Int.ofNat 68134969, Int.negSucc 160754367, Int.ofNat 103824024,
    Int.ofNat 8028238, Int.negSucc 71746122, Int.ofNat 56625920, Int.negSucc 2146735, Int.negSucc 33792060, Int.ofNat 29668591, Int.negSucc 2678989, Int.negSucc 19382978,
    Int.ofNat 17287870, Int.ofNat 152443, Int.negSucc 14704116, Int.ofNat 12114053, Int.ofNat 9368245, Int.negSucc 12773379, Int.negSucc 5314995, Int.ofNat 6977863,
    Int.ofNat 1499228, Int.negSucc 2100968, Int.ofNat 1128606, Int.ofNat 258588, Int.negSucc 1948376, Int.negSucc 249758, Int.ofNat 1633463, Int.ofNat 898447,
    Int.negSucc 787083, Int.negSucc 1473581, Int.negSucc 481565, Int.ofNat 928796, Int.ofNat 1074083, Int.ofNat 359070, Int.negSucc 167901, Int.negSucc 352399,
    Int.negSucc 266474, Int.negSucc 104490, Int.negSucc 20742, Int.ofNat 12862, Int.ofNat 14646, Int.ofNat 8128, Int.ofNat 3917, Int.ofNat 1275
]
]

private def st_LHA_ccc3_p1 : List (List Int) := [
  [
    Int.negSucc 10632525200021, Int.ofNat 19194928007361, Int.negSucc 13634799339915, Int.ofNat 6276524195576, Int.ofNat 802067814283, Int.negSucc 5890505256495, Int.ofNat 8173551262123, Int.negSucc 7843615272638,
    Int.ofNat 5816593980260, Int.negSucc 3241089952076, Int.ofNat 1044707107505, Int.ofNat 308856562323, Int.negSucc 812965564753, Int.ofNat 741648842545, Int.negSucc 433032154285, Int.ofNat 136436689461,
    Int.ofNat 38474416014, Int.negSucc 92384248743, Int.ofNat 75820382964, Int.negSucc 39164966379, Int.ofNat 10463441320, Int.ofNat 3552291408, Int.negSucc 6899700062, Int.ofNat 5269873784,
    Int.negSucc 2295444561, Int.negSucc 366003716, Int.ofNat 1981255124, Int.negSucc 2268414249, Int.ofNat 1445291238, Int.negSucc 188209096, Int.negSucc 739744835, Int.ofNat 939698607,
    Int.negSucc 538148298, Int.negSucc 21424760, Int.ofNat 345824316, Int.negSucc 324358497, Int.ofNat 105417934, Int.ofNat 89754268, Int.negSucc 142346227, Int.ofNat 75154296,
    Int.ofNat 15387634, Int.negSucc 56363598, Int.ofNat 40301080, Int.negSucc 1290473, Int.negSucc 23014633, Int.ofNat 21419971, Int.negSucc 4638011, Int.negSucc 12260937,
    Int.ofNat 14043288, Int.negSucc 2822364, Int.negSucc 10445719, Int.ofNat 12167267, Int.ofNat 6412869, Int.negSucc 12001839, Int.negSucc 4192908, Int.ofNat 6396303,
    Int.ofNat 1616706, Int.negSucc 1830502, Int.ofNat 647995, Int.ofNat 194640, Int.negSucc 1639619, Int.negSucc 275732, Int.ofNat 1625378, Int.ofNat 929479,
    Int.negSucc 987327, Int.negSucc 1508262, Int.negSucc 268099, Int.ofNat 989964, Int.ofNat 1017005, Int.ofNat 318046, Int.negSucc 216716, Int.negSucc 356678,
    Int.negSucc 248137, Int.negSucc 96162, Int.negSucc 13051, Int.ofNat 13880, Int.ofNat 14373, Int.ofNat 7707, Int.ofNat 3519, Int.ofNat 1155
],
  [
    Int.negSucc 15460192919314, Int.ofNat 29879540209743, Int.negSucc 26831592700414, Int.ofNat 22041347158737, Int.negSucc 16040402484006, Int.ofNat 9637036314888, Int.negSucc 3784892735083, Int.negSucc 670127241998,
    Int.ofNat 3252926746657, Int.negSucc 3996496864618, Int.ofNat 3380447545898, Int.negSucc 2105134232656, Int.ofNat 818178356683, Int.ofNat 80084962281, Int.negSucc 485467285709, Int.ofNat 510310357743,
    Int.negSucc 348844533847, Int.ofNat 164746388538, Int.negSucc 41315941863, Int.negSucc 10382933914, Int.ofNat 16010006320, Int.negSucc 5228168788, Int.negSucc 4129336507, Int.ofNat 6829588950,
    Int.negSucc 4574210662, Int.ofNat 762727633, Int.ofNat 2071827824, Int.negSucc 2889326748, Int.ofNat 1958990089, Int.negSucc 334352719, Int.negSucc 869892079, Int.ofNat 1111880928,
    Int.negSucc 594883822, Int.negSucc 72881766, Int.ofNat 405074288, Int.negSucc 323459417, Int.ofNat 62132420, Int.ofNat 117235561, Int.negSucc 127434649, Int.ofNat 42202477,
    Int.ofNat 29264879, Int.negSucc 42061350, Int.ofNat 19200697, Int.ofNat 4097402, Int.negSucc 11988325, Int.ofNat 9586986, Int.negSucc 4140580, Int.negSucc 4254175,
    Int.ofNat 8398683, Int.negSucc 4851726, Int.negSucc 5046436, Int.ofNat 10923692, Int.ofNat 3379856, Int.negSucc 10470004, Int.negSucc 3451318, Int.ofNat 5698212,
    Int.ofNat 2114345, Int.negSucc 1784080, Int.negSucc 17055, Int.ofNat 382826, Int.negSucc 1329381, Int.negSucc 432114, Int.ofNat 1698120, Int.ofNat 967221,
    Int.negSucc 1267585, Int.negSucc 1498573, Int.negSucc 9541, Int.ofNat 1025967, Int.ofNat 949760, Int.ofNat 275349, Int.negSucc 271921, Int.negSucc 357650,
    Int.negSucc 225229, Int.negSucc 88323, Int.negSucc 4766, Int.ofNat 15016, Int.ofNat 13502, Int.ofNat 7560, Int.ofNat 2907, Int.ofNat 1116
],
  [
    Int.negSucc 4728705588702, Int.ofNat 10511372232522, Int.negSucc 13114826664912, Int.ofNat 15872832104004, Int.negSucc 17243238213123, Int.ofNat 16268775294531, Int.negSucc 12982110035955, Int.ofNat 8312606516306,
    Int.negSucc 3596590447187, Int.negSucc 19716515767, Int.ofNat 1986848275107, Int.negSucc 2418752061502, Int.ofNat 1866974091406, Int.negSucc 979753426834, Int.ofNat 231342377136, Int.ofNat 181198877064,
    Int.negSucc 287512192112, Int.ofNat 221684554537, Int.negSucc 113026425159, Int.ofNat 33473501991, Int.ofNat 1511298862, Int.negSucc 6490227625, Int.ofNat 733051186, Int.ofNat 4070095453,
    Int.negSucc 4667584298, Int.ofNat 2385414581, Int.ofNat 421927812, Int.negSucc 2111148098, Int.ofNat 2183942018, Int.negSucc 1104575445, Int.negSucc 192062164, Int.ofNat 914324229,
    Int.negSucc 834202666, Int.ofNat 281825070, Int.ofNat 224184242, Int.negSucc 376324496, Int.ofNat 214817683, Int.ofNat 21332048, Int.negSucc 138258569, Int.ofNat 105186997,
    Int.negSucc 12138074, Int.negSucc 46966569, Int.ofNat 45785335, Int.negSucc 11718989, Int.negSucc 15837409, Int.ofNat 20811619, Int.negSucc 9680984, Int.negSucc 6680440,
    Int.ofNat 13121363, Int.negSucc 6855310, Int.negSucc 5939729, Int.ofNat 13556665, Int.ofNat 1660619, Int.negSucc 12384276, Int.negSucc 1294979, Int.ofNat 6644989,
    Int.ofNat 691209, Int.negSucc 1887200, Int.ofNat 629228, Int.ofNat 10263, Int.negSucc 1536603, Int.ofNat 41479, Int.ofNat 1758524, Int.ofNat 617856,
    Int.negSucc 1357473, Int.negSucc 1380936, Int.ofNat 120946, Int.ofNat 1114276, Int.ofNat 895104, Int.ofNat 176152, Int.negSucc 300745, Int.negSucc 355719,
    Int.negSucc 208388, Int.negSucc 72138, Int.negSucc 101, Int.ofNat 16706, Int.ofNat 12689, Int.ofNat 6999, Int.ofNat 2506, Int.ofNat 973
],
  [
    Int.ofNat 9109937331701, Int.negSucc 16534887096593, Int.ofNat 11945622725133, Int.negSucc 5691670638304, Int.negSucc 625957628485, Int.ofNat 5556417449924, Int.negSucc 8221199850248, Int.ofNat 8501929142128,
    Int.negSucc 6949303229434, Int.ofNat 4481453692478, Int.negSucc 2014984065940, Int.ofNat 178209524848, Int.ofNat 802829531252, Int.negSucc 1043934300480, Int.ofNat 838933433631, Int.negSucc 488316102004,
    Int.ofNat 191235516881, Int.negSucc 21361059281, Int.negSucc 37111988539, Int.ofNat 34701903590, Int.negSucc 15714917371, Int.ofNat 2546865967, Int.ofNat 931438370, Int.ofNat 776162642,
    Int.negSucc 2757480474, Int.ofNat 2813069347, Int.negSucc 1198848947, Int.negSucc 755570197, Int.ofNat 1851846371, Int.negSucc 1665025049, Int.ofNat 610069346, Int.ofNat 472896324,
    Int.negSucc 921803171, Int.ofNat 644465996, Int.negSucc 50361803, Int.negSucc 357745405, Int.ofNat 363428031, Int.negSucc 109344792, Int.negSucc 123010162, Int.ofNat 168704894,
    Int.negSucc 66629381, Int.negSucc 44902321, Int.ofNat 75093345, Int.negSucc 32037764, Int.negSucc 19306625, Int.ofNat 34294634, Int.negSucc 16157230, Int.negSucc 10278179,
    Int.ofNat 18942734, Int.negSucc 8442684, Int.negSucc 7730523, Int.ofNat 16331685, Int.ofNat 262263, Int.negSucc 14712929, Int.ofNat 1087675, Int.ofNat 7967863,
    Int.negSucc 1187747, Int.negSucc 2138837, Int.ofNat 1668462, Int.negSucc 440742, Int.negSucc 1950108, Int.ofNat 703884, Int.ofNat 1855569, Int.ofNat 88149,
    Int.negSucc 1400621, Int.negSucc 1162234, Int.ofNat 205805, Int.ofNat 1194800, Int.ofNat 851402, Int.ofNat 45373, Int.negSucc 320183, Int.negSucc 342913,
    Int.negSucc 197144, Int.negSucc 50787, Int.ofNat 3072, Int.ofNat 17489, Int.ofNat 12586, Int.ofNat 5758, Int.ofNat 2435, Int.ofNat 691
],
  [
    Int.ofNat 11985074399738, Int.negSucc 23623803239608, Int.ofNat 22405867008954, Int.negSucc 19935829416655, Int.ofNat 15993470410747, Int.negSucc 10838653626887, Int.ofNat 5266216564480, Int.negSucc 343553493185,
    Int.negSucc 3022908892624, Int.ofNat 4448566928287, Int.negSucc 4172131334513, Int.ofNat 2872355269121, Int.negSucc 1329821986719, Int.ofNat 121784031209, Int.ofNat 517607474786, Int.negSucc 653769811819,
    Int.ofNat 501870371431, Int.negSucc 275260714225, Int.ofNat 101043665760, Int.negSucc 12664915265, Int.negSucc 12388452616, Int.ofNat 9688783988, Int.negSucc 3191130374, Int.ofNat 974119267,
    Int.negSucc 1791897926, Int.ofNat 2485759343, Int.negSucc 1669553340, Int.negSucc 72951555, Int.ofNat 1470532454, Int.negSucc 1725592739, Int.ofNat 940640384, Int.ofNat 153906736,
    Int.negSucc 806130323, Int.ofNat 737096253, Int.negSucc 216613886, Int.negSucc 259119542, Int.ofNat 376822243, Int.negSucc 180701496, Int.negSucc 71214818, Int.ofNat 168551403,
    Int.negSucc 96292236, Int.negSucc 22365394, Int.ofNat 75348981, Int.negSucc 44916445, Int.negSucc 10355884, Int.ofNat 35158174, Int.negSucc 22085604, Int.negSucc 6414406,
    Int.ofNat 19802639, Int.negSucc 11610708, Int.negSucc 5335247, Int.ofNat 17489847, Int.negSucc 3163531, Int.negSucc 14782602, Int.ofNat 3804740, Int.ofNat 7688345,
    Int.negSucc 2546294, Int.negSucc 1678054, Int.ofNat 1996989, Int.negSucc 980211, Int.negSucc 1836770, Int.ofNat 1187297, Int.ofNat 1717454, Int.negSucc 261610,
    Int.negSucc 1438436, Int.negSucc 1009880, Int.ofNat 382290, Int.ofNat 1253384, Int.ofNat 749681, Int.negSucc 57940, Int.negSucc 343293, Int.negSucc 329758,
    Int.negSucc 176312, Int.negSucc 33925, Int.ofNat 7398, Int.ofNat 17590, Int.ofNat 12175, Int.ofNat 4634, Int.ofNat 2294, Int.ofNat 449
],
  [
    Int.ofNat 3772971387038, Int.negSucc 8488704760786, Int.ofNat 10862593193278, Int.negSucc 13516910838495, Int.ofNat 15134322992703, Int.negSucc 14813686398287, Int.ofNat 12429002750658, Int.negSucc 8617533997805,
    Int.ofNat 4443562157507, Int.negSucc 932892756896, Int.negSucc 1295299773028, Int.ofNat 2157818386555, Int.negSucc 1995048706132, Int.ofNat 1324884784969, Int.negSucc 604026705304, Int.ofNat 94478255110,
    Int.ofNat 144622880910, Int.negSucc 182967999285, Int.ofNat 127292488226, Int.negSucc 58943423316, Int.ofNat 14427278929, Int.ofNat 3693492681, Int.negSucc 6626749767, Int.ofNat 4801383691,
    Int.negSucc 3004955193, Int.ofNat 1875117579, Int.negSucc 846239987, Int.negSucc 224105276, Int.ofNat 985384036, Int.negSucc 1125994682, Int.ofNat 704555421, Int.negSucc 77501132,
    Int.negSucc 373470472, Int.ofNat 465766210, Int.negSucc 265722790, Int.negSucc 15616880, Int.ofNat 183304345, Int.negSucc 173220332, Int.ofNat 52651300, Int.ofNat 58754232,
    Int.negSucc 86858836, Int.ofNat 41312256, Int.ofNat 19696187, Int.negSucc 43471553, Int.ofNat 23978984, Int.ofNat 8993389, Int.negSucc 25437464, Int.ofNat 13167689,
    Int.ofNat 8453990, Int.negSucc 16873094, Int.ofNat 6358883, Int.ofNat 13867635, Int.negSucc 9851005, Int.negSucc 9538713, Int.ofNat 5682054, Int.ofNat 4389425,
    Int.negSucc 1704550, Int.negSucc 520931, Int.ofNat 493598, Int.negSucc 974424, Int.negSucc 813184, Int.ofNat 898242, Int.ofNat 1418176, Int.negSucc 142070,
    Int.negSucc 1662238, Int.negSucc 950419, Int.ofNat 763418, Int.ofNat 1221799, Int.ofNat 574105, Int.negSucc 93152, Int.negSucc 387093, Int.negSucc 317340,
    Int.negSucc 137639, Int.negSucc 28267, Int.ofNat 14565, Int.ofNat 17558, Int.ofNat 10304, Int.ofNat 4532, Int.ofNat 1610, Int.ofNat 459
],
  [
    Int.negSucc 6276095455421, Int.ofNat 11429220850549, Int.negSucc 8314708109019, Int.ofNat 3911839877657, Int.ofNat 798342015489, Int.negSucc 4806646397619, Int.ofNat 7342524643263, Int.negSucc 8075133823789,
    Int.ofNat 7174762083220, Int.negSucc 5208125280685, Int.ofNat 2909601833059, Int.negSucc 924188934911, Int.negSucc 374492977527, Int.ofNat 931072148634, Int.negSucc 928446827192, Int.ofNat 643755043064,
    Int.negSucc 317022900090, Int.ofNat 82698283717, Int.ofNat 29680912155, Int.negSucc 53256186716, Int.ofNat 36397758081, Int.negSucc 13691111442, Int.negSucc 617586565, Int.ofNat 5816313485,
    Int.negSucc 5746518908, Int.ofNat 3695318480, Int.negSucc 1370024858, Int.negSucc 432782840, Int.ofNat 1317952019, Int.negSucc 1266078790, Int.ofNat 645612733, Int.ofNat 20239423,
    Int.negSucc 374139344, Int.ofNat 369559657, Int.negSucc 174673508, Int.negSucc 18144573, Int.ofNat 109620716, Int.negSucc 101953421, Int.ofNat 43291735, Int.ofNat 15581798,
    Int.negSucc 43399155, Int.ofNat 34919316, Int.negSucc 4553341, Int.negSucc 20356319, Int.ofNat 22417490, Int.negSucc 5153786, Int.negSucc 14225925, Int.ofNat 14883116,
    Int.negSucc 258483, Int.negSucc 12324054, Int.ofNat 10181453, Int.ofNat 8819833, Int.negSucc 10992280, Int.negSucc 6787570, Int.ofNat 5932991, Int.ofNat 3838746,
    Int.negSucc 1674829, Int.negSucc 858495, Int.ofNat 403123, Int.negSucc 712081, Int.negSucc 768495, Int.ofNat 989005, Int.ofNat 1447087, Int.negSucc 482767,
    Int.negSucc 1801772, Int.negSucc 630420, Int.ofNat 984536, Int.ofNat 1152173, Int.ofNat 454271, Int.negSucc 176697, Int.negSucc 412800, Int.negSucc 286173,
    Int.negSucc 111137, Int.negSucc 17013, Int.ofNat 19542, Int.ofNat 16284, Int.ofNat 9256, Int.ofNat 3869, Int.ofNat 1207, Int.ofNat 393
],
  [
    Int.negSucc 9974694735638, Int.ofNat 19929374628806, Int.negSucc 19577941988686, Int.ofNat 18224519582706, Int.negSucc 15301197540838, Int.ofNat 10799428818563, Int.negSucc 5417601507387, Int.ofNat 310099471603,
    Int.ofNat 3412309059407, Int.negSucc 5147666733259, Int.ofNat 4994638225279, Int.negSucc 3607545439766, Int.ofNat 1837571660626, Int.negSucc 370776066456, Int.negSucc 469494097683, Int.ofNat 710617346703,
    Int.negSucc 579135850567, Int.ofNat 325776676857, Int.negSucc 114834722733, Int.ofNat 1538229936, Int.ofNat 31621489138, Int.negSucc 25110952664, Int.ofNat 10041652579, Int.ofNat 242985984,
    Int.negSucc 4330561761, Int.ofNat 4663158424, Int.negSucc 3292560308, Int.ofNat 1326598623, Int.ofNat 453748892, Int.negSucc 1416291756, Int.ofNat 1356542779, Int.negSucc 622686903,
    Int.negSucc 164982581, Int.ofNat 548078734, Int.negSucc 459162787, Int.ofNat 133785556, Int.ofNat 137646205, Int.negSucc 209614323, Int.ofNat 115905850, Int.ofNat 16806719,
    Int.negSucc 84196287, Int.ofNat 65585263, Int.negSucc 5298886, Int.negSucc 36832387, Int.ofNat 35060253, Int.negSucc 5505349, Int.negSucc 21130550, Int.ofNat 20710530,
    Int.negSucc 813866, Int.negSucc 15483792, Int.ofNat 14197436, Int.ofNat 7807517, Int.negSucc 15183593, Int.negSucc 4092155, Int.ofNat 8580293, Int.ofNat 1647992,
    Int.negSucc 2480962, Int.ofNat 316206, Int.ofNat 66775, Int.negSucc 1212248, Int.negSucc 131389, Int.ofNat 1229040, Int.ofNat 999585, Int.negSucc 714307,
    Int.negSucc 1724454, Int.negSucc 412634, Int.ofNat 1197307, Int.ofNat 1105242, Int.ofNat 271808, Int.negSucc 245650, Int.negSucc 411717, Int.negSucc 265152,
    Int.negSucc 77384, Int.negSucc 7312, Int.ofNat 21213, Int.ofNat 16637, Int.ofNat 6908, Int.ofNat 3801, Int.ofNat 622, Int.ofNat 415
]
]

private def st_LHA_ccc3_p2 : List (List Int) := [
  [
    Int.negSucc 2572075603012, Int.ofNat 6151346830623, Int.negSucc 8770239115266, Int.ofNat 11950209838545, Int.negSucc 14401117605699, Int.ofNat 15086627494844, Int.negSucc 13602889903211, Int.ofNat 10293946290871,
    Int.negSucc 6070609287860, Int.ofNat 2027993604024, Int.ofNat 962180001142, Int.negSucc 2513318571879, Int.ofNat 2753273330673, Int.negSucc 2151114057252, Int.ofNat 1256887358849, Int.negSucc 485091498641,
    Int.ofNat 21111330245, Int.ofNat 148349585830, Int.negSucc 137652714512, Int.ofNat 66340837360, Int.negSucc 7177088322, Int.negSucc 18362817081, Int.ofNat 18702689119, Int.negSucc 9223185869,
    Int.ofNat 246275956, Int.ofNat 4517876543, Int.negSucc 5180735624, Int.ofNat 3236194837, Int.negSucc 491895137, Int.negSucc 1476406541, Int.ofNat 1894346401, Int.negSucc 1053017073,
    Int.negSucc 88243977, Int.ofNat 690367326, Int.negSucc 571282358, Int.ofNat 115338584, Int.ofNat 206518068, Int.negSucc 220397149, Int.ofNat 61590431, Int.ofNat 63017849,
    Int.negSucc 71293867, Int.ofNat 16901006, Int.ofNat 21552507, Int.negSucc 19567209, Int.ofNat 2175145, Int.ofNat 5862096, Int.negSucc 5391768, Int.ofNat 1762029,
    Int.ofNat 680809, Int.negSucc 3036579, Int.ofNat 6286277, Int.ofNat 3892843, Int.negSucc 9729741, Int.negSucc 5427515, Int.ofNat 7716321, Int.ofNat 4385644,
    Int.negSucc 4248567, Int.negSucc 1406787, Int.ofNat 2151901, Int.negSucc 1064275, Int.negSucc 1366082, Int.ofNat 2070217, Int.ofNat 1274811, Int.negSucc 1763237,
    Int.negSucc 1535950, Int.ofNat 280271, Int.ofNat 1073577, Int.ofNat 993592, Int.ofNat 244122, Int.negSucc 414700, Int.negSucc 383134, Int.negSucc 205191,
    Int.negSucc 78528, Int.ofNat 17113, Int.ofNat 19161, Int.ofNat 13656, Int.ofNat 7865, Int.ofNat 1663, Int.ofNat 1106, Int.ofNat 41
],
  [
    Int.ofNat 6207290666351, Int.negSucc 12105665574281, Int.ofNat 11021429520426, Int.negSucc 8844397139981, Int.ofNat 5449818693533, Int.negSucc 1198042694937, Int.negSucc 3057419942068, Int.ofNat 6282088152177,
    Int.negSucc 7718493827785, Int.ofNat 7223870489385, Int.negSucc 5302011456987, Int.ofNat 2832126094136, Int.negSucc 665632964406, Int.negSucc 690678228699, Int.ofNat 1170304094821, Int.negSucc 1029244882012,
    Int.ofNat 629089168997, Int.negSucc 253055038516, Int.ofNat 28817974494, Int.ofNat 47346443044, Int.negSucc 39506147249, Int.ofNat 9682462576, Int.ofNat 9690793164, Int.negSucc 13110175164,
    Int.ofNat 7504435123, Int.negSucc 564700907, Int.negSucc 3645732395, Int.ofNat 4366413774, Int.negSucc 2641171242, Int.ofNat 177386802, Int.ofNat 1495423141, Int.negSucc 1696742449,
    Int.ofNat 791251629, Int.ofNat 270834849, Int.negSucc 733273677, Int.ofNat 502478856, Int.negSucc 9827025, Int.negSucc 280115023, Int.ofNat 232249536, Int.negSucc 24565831,
    Int.negSucc 110962643, Int.ofNat 96290815, Int.negSucc 7568364, Int.negSucc 48676237, Int.ofNat 39026518, Int.negSucc 441791, Int.negSucc 24197884, Int.ofNat 18305071,
    Int.ofNat 1759675, Int.negSucc 13643211, Int.ofNat 13343288, Int.ofNat 4702431, Int.negSucc 17275981, Int.negSucc 580548, Int.ofNat 12170051, Int.negSucc 1074327,
    Int.negSucc 5147348, Int.ofNat 2190037, Int.ofNat 841391, Int.negSucc 2584191, Int.ofNat 477591, Int.ofNat 2297267, Int.negSucc 49228, Int.negSucc 1617155,
    Int.negSucc 1074763, Int.ofNat 261437, Int.ofNat 1277588, Int.ofNat 942045, Int.negSucc 37900, Int.negSucc 422262, Int.negSucc 349869, Int.negSucc 191519,
    Int.negSucc 38043, Int.ofNat 20215, Int.ofNat 18786, Int.ofNat 13313, Int.ofNat 5787, Int.ofNat 1381, Int.ofNat 844, Int.negSucc 32
],
  [
    Int.ofNat 4208373601332, Int.negSucc 8718550060001, Int.ofNat 9417223811671, Int.negSucc 9992636149165, Int.ofNat 9863045022736, Int.negSucc 8667394993044, Int.ofNat 6444128352338, Int.negSucc 3625620092731,
    Int.ofNat 858510382634, Int.ofNat 1257506213160, Int.negSucc 2388064914964, Int.ofNat 2547297513076, Int.negSucc 2027937739064, Int.ofNat 1234726618996, Int.negSucc 512837290979, Int.ofNat 46632209921,
    Int.ofNat 146445899195, Int.negSucc 153247787568, Int.ofNat 84441548715, Int.negSucc 18675102421, Int.negSucc 13501705744, Int.ofNat 16285211708, Int.negSucc 6329912819, Int.negSucc 2992069328,
    Int.ofNat 6481150960, Int.negSucc 4922165767, Int.ofNat 1270962356, Int.ofNat 1836452635, Int.negSucc 3013940224, Int.ofNat 2223219427, Int.negSucc 438064767, Int.negSucc 1049372591,
    Int.ofNat 1426508768, Int.negSucc 778960085, Int.negSucc 156537424, Int.ofNat 652627245, Int.negSucc 509283810, Int.ofNat 51624056, Int.ofNat 269461593, Int.negSucc 259634431,
    Int.ofNat 50539045, Int.ofNat 117112277, Int.negSucc 122706583, Int.ofNat 22874576, Int.ofNat 57971524, Int.negSucc 58013562, Int.ofNat 5205114, Int.ofNat 34134059,
    Int.negSucc 27930394, Int.negSucc 3088968, Int.ofNat 25707138, Int.negSucc 11969831, Int.negSucc 16291351, Int.ofNat 10806179, Int.ofNat 6537326, Int.negSucc 5021882,
    Int.negSucc 192740, Int.ofNat 1451880, Int.negSucc 1859881, Int.negSucc 519602, Int.ofNat 1338539, Int.ofNat 850776, Int.negSucc 36095, Int.negSucc 1293329,
    Int.negSucc 1312319, Int.ofNat 653517, Int.ofNat 1543066, Int.ofNat 583830, Int.negSucc 190173, Int.negSucc 386107, Int.negSucc 365175, Int.negSucc 142618,
    Int.negSucc 4123, Int.ofNat 14048, Int.ofNat 22943, Int.ofNat 10997, Int.ofNat 3468, Int.ofNat 1950, Int.ofNat 68, Int.ofNat 190
],
  [
    Int.ofNat 951185024287, Int.negSucc 2206086589759, Int.ofNat 2991948363203, Int.negSucc 3934201945556, Int.ofNat 4635938526443, Int.negSucc 4783574852555, Int.ofNat 4262806580144, Int.negSucc 3190405950012,
    Int.ofNat 1853981615477, Int.negSucc 591788901432, Int.negSucc 331963717400, Int.ofNat 804596480916, Int.negSucc 870838439726, Int.ofNat 678033005387, Int.negSucc 396449813491, Int.ofNat 153860646459,
    Int.negSucc 7552137877, Int.negSucc 46359098544, Int.ofNat 43321529300, Int.negSucc 20970395069, Int.ofNat 2686826696, Int.ofNat 4448451771, Int.negSucc 3372882960, Int.negSucc 334099521,
    Int.ofNat 2823706758, Int.negSucc 2955427727, Int.ofNat 1430057802, Int.ofNat 434362743, Int.negSucc 1571117057, Int.ofNat 1586197006, Int.negSucc 773854314, Int.negSucc 195876533,
    Int.ofNat 731001461, Int.negSucc 654727894, Int.ofNat 211554797, Int.ofNat 196384460, Int.negSucc 318307964, Int.ofNat 179593565, Int.ofNat 26894357, Int.negSucc 129389573,
    Int.ofNat 95065129, Int.negSucc 3528053, Int.negSucc 53356242, Int.ofNat 44729546, Int.negSucc 2501313, Int.negSucc 26263452, Int.ofNat 20423283, Int.ofNat 2918203,
    Int.negSucc 15900891, Int.ofNat 9593137, Int.ofNat 9917326, Int.negSucc 12154150, Int.negSucc 7985194, Int.ofNat 7600131, Int.ofNat 5727670, Int.negSucc 2894491,
    Int.negSucc 2521955, Int.ofNat 1132724, Int.ofNat 154778, Int.negSucc 1236439, Int.ofNat 758964, Int.ofNat 1726595, Int.negSucc 526052, Int.negSucc 1956245,
    Int.negSucc 610601, Int.ofNat 1083002, Int.ofNat 1280922, Int.ofNat 444464, Int.negSucc 288264, Int.negSucc 455170, Int.negSucc 296515, Int.negSucc 98395,
    Int.ofNat 3793, Int.ofNat 23694, Int.ofNat 19376, Int.ofNat 8587, Int.ofNat 3223, Int.ofNat 1002, Int.ofNat 193, Int.ofNat 65
],
  [
    Int.negSucc 403346588444, Int.ofNat 527584455161, Int.ofNat 307439588756, Int.negSucc 1644027934006, Int.ofNat 3281417899541, Int.negSucc 4835158040394, Int.ofNat 5829100286446, Int.negSucc 5891948941818,
    Int.ofNat 4946374483392, Int.negSucc 3269004022151, Int.ofNat 1376014253023, Int.ofNat 203334880129, Int.negSucc 1139120790211, Int.ofNat 1392121732334, Int.negSucc 1158285425784, Int.ofNat 724142189762,
    Int.negSucc 325449046293, Int.ofNat 75729365898, Int.ofNat 24701656375, Int.negSucc 33803623380, Int.ofNat 12460228008, Int.ofNat 4157851026, Int.negSucc 7464660674, Int.ofNat 2813721304,
    Int.ofNat 2510989572, Int.negSucc 4716070903, Int.ofNat 3621353449, Int.negSucc 893424471, Int.negSucc 1531702868, Int.ofNat 2420337429, Int.negSucc 1679555111, Int.ofNat 186402749,
    Int.ofNat 923282395, Int.negSucc 1052257413, Int.ofNat 430778407, Int.ofNat 253768064, Int.negSucc 486952550, Int.ofNat 263394576, Int.ofNat 72707740, Int.negSucc 212633344,
    Int.ofNat 120916125, Int.ofNat 35084673, Int.negSucc 97937950, Int.ofNat 49393011, Int.ofNat 24383067, Int.negSucc 48641541, Int.ofNat 18985261, Int.ofNat 19186826,
    Int.negSucc 26379470, Int.ofNat 7039338, Int.ofNat 17876695, Int.negSucc 19048028, Int.negSucc 9162292, Int.ofNat 16183627, Int.ofNat 2600529, Int.negSucc 8156941,
    Int.ofNat 1538125, Int.ofNat 2383660, Int.negSucc 2920010, Int.negSucc 206296, Int.ofNat 2404327, Int.ofNat 302388, Int.negSucc 1168885, Int.negSucc 1224521,
    Int.negSucc 453527, Int.ofNat 1181851, Int.ofNat 1392436, Int.ofNat 124859, Int.negSucc 448835, Int.negSucc 374233, Int.negSucc 273525, Int.negSucc 63792,
    Int.ofNat 31135, Int.ofNat 15731, Int.ofNat 19734, Int.ofNat 7085, Int.ofNat 1200, Int.ofNat 1504, Int.negSucc 320, Int.ofNat 217
],
  [
    Int.negSucc 5328874491782, Int.ofNat 10877039790338, Int.negSucc 11232263679341, Int.ofNat 11004021964828, Int.negSucc 9509329823849, Int.ofNat 6551107995134, Int.negSucc 2602923413426, Int.negSucc 1371204348351,
    Int.ofNat 4351009414571, Int.negSucc 5704033238184, Int.ofNat 5411617555516, Int.negSucc 3990154164310, Int.ofNat 2191213849457, Int.negSucc 662913690782, Int.negSucc 261540126083, Int.ofNat 583076183892,
    Int.negSucc 510274818147, Int.ofNat 291934264014, Int.negSucc 100124826809, Int.negSucc 1878659105, Int.ofNat 27909710918, Int.negSucc 18129361164, Int.ofNat 3707305748, Int.ofNat 3218587623,
    Int.negSucc 3317077104, Int.ofNat 850023647, Int.ofNat 1259434342, Int.negSucc 2011323299, Int.ofNat 1456081801, Int.negSucc 154921015, Int.negSucc 1036781266, Int.ofNat 1382662614,
    Int.negSucc 774184316, Int.negSucc 205178007, Int.ofNat 783815702, Int.negSucc 639662131, Int.ofNat 75468734, Int.ofNat 360290783, Int.negSucc 368477582, Int.ofNat 82811947,
    Int.ofNat 166656555, Int.negSucc 187056566, Int.ofNat 39870808, Int.ofNat 88304514, Int.negSucc 90612693, Int.ofNat 9071770, Int.ofNat 52452231, Int.negSucc 41611974,
    Int.negSucc 6638185, Int.ofNat 34167229, Int.negSucc 13908722, Int.negSucc 18629559, Int.ofNat 11563658, Int.ofNat 5611006, Int.negSucc 3373540, Int.ofNat 1119943,
    Int.negSucc 1201341, Int.negSucc 2060351, Int.ofNat 1735658, Int.ofNat 356606, Int.negSucc 516461, Int.ofNat 1413695, Int.negSucc 617661, Int.negSucc 2431179,
    Int.ofNat 324984, Int.ofNat 1918630, Int.ofNat 687178, Int.negSucc 57593, Int.negSucc 338086, Int.negSucc 496191, Int.negSucc 174890, Int.negSucc 2990,
    Int.ofNat 5688, Int.ofNat 33712, Int.ofNat 12002, Int.ofNat 4247, Int.ofNat 2472, Int.negSucc 51, Int.ofNat 228, Int.negSucc 21
],
  [
    Int.negSucc 2285782444701, Int.ofNat 4984801176288, Int.negSucc 6155290871031, Int.ofNat 7847279075735, Int.negSucc 9620137348209, Int.ofNat 10874001667815, Int.negSucc 11028277574996, Int.ofNat 9773905388712,
    Int.negSucc 7257125936143, Int.ofNat 4066859594689, Int.negSucc 1008039435841, Int.negSucc 1226301214061, Int.ofNat 2311650892916, Int.negSucc 2354192386166, Int.ofNat 1754602482244, Int.negSucc 976302340661,
    Int.ofNat 351079163690, Int.negSucc 3965328774, Int.negSucc 105251288321, Int.ofNat 85924219282, Int.negSucc 34151675225, Int.negSucc 1750931412, Int.ofNat 14013669277, Int.negSucc 12356813396,
    Int.ofNat 6678437536, Int.negSucc 1699748291, Int.negSucc 1309818461, Int.ofNat 2213986743, Int.negSucc 1430722345, Int.ofNat 20296204, Int.ofNat 817500161, Int.negSucc 613161111,
    Int.negSucc 136386582, Int.ofNat 595301425, Int.negSucc 405868451, Int.negSucc 106278136, Int.ofNat 404327245, Int.negSucc 277807377, Int.negSucc 46223936, Int.ofNat 228785323,
    Int.negSucc 156307433, Int.negSucc 25468246, Int.ofNat 119362679, Int.negSucc 72150422, Int.negSucc 22601680, Int.ofNat 59495000, Int.negSucc 25216920, Int.negSucc 19109734,
    Int.ofNat 27360827, Int.negSucc 1574628, Int.negSucc 14137768, Int.ofNat 710977, Int.ofNat 1165479, Int.ofNat 4016534, Int.ofNat 4303356, Int.negSucc 5227546,
    Int.negSucc 3191306, Int.ofNat 4005981, Int.ofNat 18508, Int.negSucc 2398629, Int.ofNat 2162382, Int.ofNat 1405781, Int.negSucc 2676020, Int.negSucc 1447800,
    Int.ofNat 1378141, Int.ofNat 1360835, Int.ofNat 508475, Int.negSucc 71367, Int.negSucc 541005, Int.negSucc 410711, Int.negSucc 79710, Int.negSucc 9507,
    Int.ofNat 22454, Int.ofNat 32644, Int.ofNat 5352, Int.ofNat 4664, Int.ofNat 1603, Int.negSucc 514, Int.ofNat 496, Int.negSucc 203
],
  [
    Int.ofNat 5208799425992, Int.negSucc 10514449550131, Int.ofNat 10553378508857, Int.negSucc 9944533607615, Int.ofNat 8154830999094, Int.negSucc 5094590682787, Int.ofNat 1264790123749, Int.ofNat 2421233401054,
    Int.negSucc 5038224640863, Int.ofNat 6049024198096, Int.negSucc 5498001566838, Int.ofNat 3921906607381, Int.negSucc 2058953371375, Int.ofNat 527752849951, Int.ofNat 368498016067, Int.negSucc 652710315472,
    Int.ofNat 545703894855, Int.negSucc 300930240654, Int.ofNat 90816492830, Int.ofNat 22448799137, Int.negSucc 53503369788, Int.ofNat 42728087771, Int.negSucc 21785378312, Int.ofNat 4688249174,
    Int.ofNat 5792453349, Int.negSucc 10148464763, Int.ofNat 9162799633, Int.negSucc 4553903214, Int.negSucc 662610523, Int.ofNat 3600549349, Int.negSucc 3317235974, Int.ofNat 1112241089,
    Int.ofNat 881228879, Int.negSucc 1409663044, Int.ofNat 704060663, Int.ofNat 205470455, Int.negSucc 547983018, Int.ofNat 301778894, Int.ofNat 83126375, Int.negSucc 230444365,
    Int.ofNat 117695314, Int.ofNat 49459691, Int.negSucc 104336736, Int.ofNat 44895559, Int.ofNat 28661364, Int.negSucc 46885746, Int.ofNat 18819538, Int.ofNat 14832335,
    Int.negSucc 21492709, Int.ofNat 10093593, Int.ofNat 4259689, Int.negSucc 19337287, Int.ofNat 6876099, Int.ofNat 15366327, Int.negSucc 8445589, Int.negSucc 6759885,
    Int.ofNat 6132851, Int.ofNat 433590, Int.negSucc 3776225, Int.ofNat 1905965, Int.ofNat 2409490, Int.negSucc 1553089, Int.negSucc 1896686, Int.negSucc 171902,
    Int.ofNat 972464, Int.ofNat 1353930, Int.ofNat 538132, Int.negSucc 488830, Int.negSucc 540533, Int.negSucc 237502, Int.negSucc 95662, Int.ofNat 22143,
    Int.ofNat 40181, Int.ofNat 12511, Int.ofNat 10467, Int.ofNat 1844, Int.ofNat 480, Int.ofNat 271, Int.negSucc 53, Int.ofNat 20
]
]

private def st_LHA_ccc3_p3 : List (List Int) := [
  [
    Int.ofNat 2474227641958, Int.negSucc 5226997079856, Int.ofNat 5996597091450, Int.negSucc 7050942303866, Int.ofNat 8044517378963, Int.negSucc 8553376356816, Int.ofNat 8213637631421, Int.negSucc 6888362765571,
    Int.ofNat 4767647287700, Int.negSucc 2326492413919, Int.ofNat 144072986567, Int.ofNat 1327136669627, Int.negSucc 1922932288261, Int.ofNat 1783834125989, Int.negSucc 1236859737318, Int.ofNat 623547783916,
    Int.negSucc 168301031773, Int.negSucc 61513949376, Int.ofNat 113780518844, Int.negSucc 77369206776, Int.ofNat 24155914794, Int.ofNat 11690934155, Int.negSucc 25280605954, Int.ofNat 23741436991,
    Int.negSucc 14829400331, Int.ofNat 4032118915, Int.ofNat 4610132944, Int.negSucc 8379347558, Int.ofNat 6901746947, Int.negSucc 2420843417, Int.negSucc 1710586587, Int.ofNat 3253566646,
    Int.negSucc 2227090420, Int.ofNat 252982283, Int.ofNat 1025228572, Int.negSucc 1054847720, Int.ofNat 353377583, Int.ofNat 271396986, Int.negSucc 409420619, Int.ofNat 181629483,
    Int.ofNat 75141379, Int.negSucc 154089725, Int.ofNat 75485148, Int.ofNat 27311478, Int.negSucc 62323031, Int.ofNat 30837525, Int.ofNat 15216832, Int.negSucc 29106256,
    Int.ofNat 13203896, Int.ofNat 11463568, Int.negSucc 20769321, Int.negSucc 2762468, Int.ofNat 14855000, Int.ofNat 1375669, Int.negSucc 6464608, Int.negSucc 1105151,
    Int.ofNat 1869876, Int.ofNat 242668, Int.negSucc 979394, Int.ofNat 655627, Int.ofNat 1542651, Int.negSucc 984069, Int.negSucc 2201772, Int.ofNat 87884,
    Int.ofNat 1680987, Int.ofNat 1066511, Int.ofNat 82018, Int.negSucc 509393, Int.negSucc 515479, Int.negSucc 182572, Int.negSucc 28063, Int.ofNat 26085,
    Int.ofNat 39416, Int.ofNat 9323, Int.ofNat 6856, Int.ofNat 2036, Int.negSucc 686, Int.ofNat 797, Int.negSucc 389, Int.ofNat 170
],
  [
    Int.negSucc 2134095255757, Int.ofNat 4309127332621, Int.negSucc 4286638956382, Int.ofNat 3868022866088, Int.negSucc 2776355623545, Int.ofNat 1017571247352, Int.ofNat 1053766910140, Int.negSucc 2873280927158,
    Int.ofNat 3928375920573, Int.negSucc 3992033642149, Int.ofNat 3204067808508, Int.negSucc 1971573586551, Int.ofNat 761896491079, Int.ofNat 92472036412, Int.negSucc 485526478624, Int.ofNat 507051544601,
    Int.negSucc 337610462494, Int.ofNat 141565899045, Int.negSucc 9053859756, Int.negSucc 44415762364, Int.ofNat 44854642682, Int.negSucc 24772551862, Int.ofNat 4769275198, Int.ofNat 7815010752,
    Int.negSucc 12693470679, Int.ofNat 11530559889, Int.negSucc 6482560973, Int.ofNat 341551169, Int.ofNat 3999666593, Int.negSucc 4930939517, Int.ofNat 2961481528, Int.negSucc 103012690,
    Int.negSucc 1692411056, Int.ofNat 1749602226, Int.negSucc 711482350, Int.negSucc 318834040, Int.ofNat 677409526, Int.negSucc 420597310, Int.negSucc 1536090, Int.ofNat 220890611,
    Int.negSucc 176431691, Int.ofNat 25256232, Int.ofNat 70053819, Int.negSucc 65200495, Int.ofNat 10709315, Int.ofNat 25924754, Int.negSucc 20473958, Int.ofNat 298011,
    Int.ofNat 11965176, Int.negSucc 5617213, Int.negSucc 10998459, Int.ofNat 1759016, Int.ofNat 11542157, Int.ofNat 1247479, Int.negSucc 8854769, Int.negSucc 463236,
    Int.ofNat 4860068, Int.negSucc 1621145, Int.negSucc 1963803, Int.ofNat 2685846, Int.ofNat 827253, Int.negSucc 2414758, Int.negSucc 1230774, Int.ofNat 821293,
    Int.ofNat 1472177, Int.ofNat 944440, Int.negSucc 229941, Int.negSucc 658965, Int.negSucc 357603, Int.negSucc 138327, Int.ofNat 3240, Int.ofNat 49498,
    Int.ofNat 20350, Int.ofNat 12100, Int.ofNat 3680, Int.ofNat 451, Int.ofNat 271, Int.ofNat 51, Int.negSucc 58, Int.ofNat 41
],
  [
    Int.negSucc 1470598768534, Int.ofNat 3053983677344, Int.negSucc 3334795942376, Int.ofNat 3628458532374, Int.negSucc 3732999490459, Int.ofNat 3474955884104, Int.negSucc 2786220741948, Int.ofNat 1748494555530,
    Int.negSucc 577291864390, Int.negSucc 455714897223, Int.ofNat 1129032218097, Int.negSucc 1354513749355, Int.ofNat 1196885533021, Int.negSucc 824715760467, Int.ofNat 424938509386, Int.negSucc 128030222846,
    Int.negSucc 22877160686, Int.ofNat 55868719896, Int.negSucc 29163152130, Int.negSucc 6591828977, Int.ofNat 25861402824, Int.negSucc 25852227879, Int.ofNat 14914768184, Int.negSucc 2311588224,
    Int.negSucc 6346057106, Int.ofNat 9298232480, Int.negSucc 7409823334, Int.ofNat 3013269735, Int.ofNat 1170787013, Int.negSucc 3207374088, Int.ofNat 2762153791, Int.negSucc 959076136,
    Int.negSucc 637275360, Int.ofNat 1127873672, Int.negSucc 659261164, Int.negSucc 32806693, Int.ofNat 357916517, Int.negSucc 246352333, Int.negSucc 6935452, Int.ofNat 125761140,
    Int.negSucc 69842890, Int.negSucc 30377546, Int.ofNat 58482273, Int.negSucc 14771770, Int.negSucc 31785784, Int.ofNat 33024179, Int.ofNat 1739759, Int.negSucc 25499977,
    Int.ofNat 19589275, Int.ofNat 3748236, Int.negSucc 25642144, Int.ofNat 11279846, Int.ofNat 18309692, Int.negSucc 12866844, Int.negSucc 6746853, Int.ofNat 8148210,
    Int.negSucc 877867, Int.negSucc 3580347, Int.ofNat 2868058, Int.ofNat 1318577, Int.negSucc 1591378, Int.negSucc 981050, Int.negSucc 728992, Int.ofNat 588758,
    Int.ofNat 1947380, Int.ofNat 586386, Int.negSucc 749762, Int.negSucc 498297, Int.negSucc 249606, Int.negSucc 131469, Int.ofNat 64782, Int.ofNat 45155,
    Int.ofNat 4968, Int.ofNat 16457, Int.negSucc 367, Int.negSucc 474, Int.ofNat 1430, Int.negSucc 904, Int.ofNat 435, Int.negSucc 167
],
  [
    Int.negSucc 538838094009, Int.ofNat 1085985314206, Int.negSucc 1138651746023, Int.ofNat 1288631352493, Int.negSucc 1548126449420, Int.ofNat 1842079846579, Int.negSucc 2023906685220, Int.ofNat 1950460347779,
    Int.negSucc 1568768733265, Int.ofNat 956769305524, Int.negSucc 290725919771, Int.negSucc 240049338728, Int.ofNat 519142106962, Int.negSucc 542305807422, Int.ofNat 396176215819, Int.negSucc 199165745111,
    Int.ofNat 43438816289, Int.ofNat 33322818880, Int.negSucc 41755640581, Int.ofNat 15402297013, Int.ofNat 14113107509, Int.negSucc 29637483464, Int.ofNat 28587988873, Int.negSucc 16859537122,
    Int.ofNat 2569400899, Int.ofNat 7844266195, Int.negSucc 11351530204, Int.ofNat 8555386134, Int.negSucc 2684412654, Int.negSucc 2408909547, Int.ofNat 4320564149, Int.negSucc 3079178432,
    Int.ofNat 524151005, Int.ofNat 1314803116, Int.negSucc 1548141613, Int.ofNat 652033259, Int.ofNat 310295963, Int.negSucc 634973916, Int.ofNat 345807729, Int.ofNat 85335864,
    Int.negSucc 264712370, Int.ofNat 153024458, Int.ofNat 41809021, Int.negSucc 123524940, Int.ofNat 64067234, Int.ofNat 30456909, Int.negSucc 61141662, Int.ofNat 24957704,
    Int.ofNat 24033947, Int.negSucc 35747825, Int.negSucc 54887, Int.ofNat 23806055, Int.negSucc 4971936, Int.negSucc 7963916, Int.ofNat 2370793, Int.negSucc 513649,
    Int.ofNat 324728, Int.ofNat 1516232, Int.negSucc 1154419, Int.ofNat 514595, Int.ofNat 796794, Int.negSucc 2416749, Int.negSucc 924373, Int.ofNat 2324628,
    Int.ofNat 1425722, Int.negSucc 321119, Int.negSucc 517874, Int.negSucc 465087, Int.negSucc 275502, Int.ofNat 23068, Int.ofNat 57881, Int.ofNat 20270,
    Int.ofNat 18826, Int.ofNat 5373, Int.negSucc 656, Int.ofNat 864, Int.ofNat 50, Int.negSucc 235, Int.ofNat 183, Int.negSucc 93
],
  [
    Int.negSucc 326960394457, Int.ofNat 617210794128, Int.negSucc 572065248386, Int.ofNat 662324477830, Int.negSucc 993367385841, Int.ofNat 1531346416650, Int.negSucc 2090847259925, Int.ofNat 2422897307002,
    Int.negSucc 2348716026664, Int.ofNat 1856571584378, Int.negSucc 1105860252681, Int.ofNat 342417741468, Int.ofNat 219573936257, Int.negSucc 482100502930, Int.ofNat 477047063011, Int.negSucc 317731354547,
    Int.ofNat 128092180647, Int.ofNat 9626492333, Int.negSucc 69853255903, Int.ofNat 68312842546, Int.negSucc 36167257914, Int.ofNat 511545470, Int.ofNat 23212215932, Int.negSucc 30400954163,
    Int.ofNat 23723070459, Int.negSucc 9824651238, Int.negSucc 3646604613, Int.ofNat 10980742277, Int.negSucc 10573404699, Int.ofNat 5005043297, Int.ofNat 1153053694, Int.negSucc 4328856412,
    Int.ofNat 3774818339, Int.negSucc 1199572491, Int.negSucc 1044833901, Int.ofNat 1669789779, Int.negSucc 929891689, Int.negSucc 113533511, Int.ofNat 613120290, Int.negSucc 448117728,
    Int.ofNat 28581922, Int.ofNat 222508755, Int.negSucc 187254199, Int.ofNat 16999889, Int.ofNat 90249377, Int.negSucc 72479759, Int.ofNat 1075426, Int.ofNat 40214354,
    Int.negSucc 26529388, Int.negSucc 10946613, Int.ofNat 15770697, Int.ofNat 3992588, Int.negSucc 987890, Int.negSucc 4532841, Int.negSucc 4087539, Int.ofNat 4862776,
    Int.ofNat 2161498, Int.negSucc 3957131, Int.ofNat 874551, Int.ofNat 2783726, Int.negSucc 2243893, Int.negSucc 2406163, Int.ofNat 1277799, Int.ofNat 2003806,
    Int.ofNat 641903, Int.negSucc 346923, Int.negSucc 632274, Int.negSucc 440349, Int.negSucc 114651, Int.ofNat 59627, Int.ofNat 43861, Int.ofNat 19235,
    Int.ofNat 16015, Int.negSucc 359, Int.ofNat 406, Int.ofNat 804, Int.negSucc 537, Int.ofNat 225, Int.negSucc 57, Int.ofNat 3
],
  [
    Int.ofNat 1178175140889, Int.negSucc 2438754177492, Int.ofNat 2593059914059, Int.negSucc 2593445095315, Int.ofNat 2211777582762, Int.negSucc 1356324538367, Int.ofNat 144239696911, Int.ofNat 1131703321030,
    Int.negSucc 2125550807945, Int.ofNat 2586544179576, Int.negSucc 2458560364594, Int.ofNat 1885147865008, Int.negSucc 1126746223809, Int.ofNat 440742506210, Int.ofNat 13405540265, Int.negSucc 205242195338,
    Int.ofNat 202022466267, Int.negSucc 107253887968, Int.ofNat 7072343984, Int.ofNat 53991897670, Int.negSucc 69121923917, Int.ofNat 52143657899, Int.negSucc 21866286229, Int.negSucc 6255417390,
    Int.ofNat 22780060509, Int.negSucc 24802026925, Int.ofNat 15538893371, Int.negSucc 2267132976, Int.negSucc 7524134028, Int.ofNat 9957855955, Int.negSucc 6148613274, Int.ofNat 389991916,
    Int.ofNat 3264309740, Int.negSucc 3423757649, Int.ofNat 1386106049, Int.ofNat 631409908, Int.negSucc 1308887300, Int.ofNat 778729300, Int.ofNat 40507030, Int.negSucc 427892796,
    Int.ofNat 304276781, Int.negSucc 11716628, Int.negSucc 137092721, Int.ofNat 93802506, Int.ofNat 6787150, Int.negSucc 45532047, Int.ofNat 18083127, Int.ofNat 13920676,
    Int.negSucc 14584976, Int.negSucc 8934465, Int.ofNat 13378956, Int.ofNat 10369319, Int.negSucc 10530249, Int.negSucc 6312486, Int.ofNat 6145631, Int.ofNat 1060735,
    Int.negSucc 2505569, Int.ofNat 1142807, Int.ofNat 899184, Int.negSucc 527478, Int.negSucc 1066693, Int.negSucc 1358044, Int.ofNat 1027231, Int.ofNat 2393608,
    Int.ofNat 206888, Int.negSucc 957875, Int.negSucc 393395, Int.negSucc 307085, Int.negSucc 109373, Int.ofNat 143580, Int.ofNat 15479, Int.ofNat 5655,
    Int.ofNat 24517, Int.negSucc 10221, Int.ofNat 3320, Int.ofNat 598, Int.negSucc 1272, Int.ofNat 865, Int.negSucc 411, Int.ofNat 154
],
  [
    Int.ofNat 1966811492486, Int.negSucc 3928237560570, Int.ofNat 3960866996941, Int.negSucc 4119246689929, Int.ofNat 4405276092270, Int.negSucc 4655932715518, Int.ofNat 4591654361417, Int.negSucc 3976107652078,
    Int.ofNat 2782196218459, Int.negSucc 1247534828213, Int.negSucc 223706563720, Int.ofNat 1253065866895, Int.negSucc 1657252698248, Int.ofNat 1501774825039, Int.negSucc 1025893811467, Int.ofNat 502264392697,
    Int.negSucc 118220962582, Int.negSucc 67640903933, Int.ofNat 96240439868, Int.negSucc 46902184684, Int.negSucc 12992760129, Int.ofNat 48414506654, Int.negSucc 52747399522, Int.ofNat 35005725123,
    Int.negSucc 9177012029, Int.negSucc 12060741552, Int.ofNat 21065907522, Int.negSucc 17228830375, Int.ofNat 6165556367, Int.ofNat 4179992944, Int.negSucc 8381794055, Int.ofNat 6143205545,
    Int.negSucc 1129517140, Int.negSucc 2497563166, Int.ofNat 2956687690, Int.negSucc 1243956147, Int.negSucc 550650108, Int.ofNat 1121352546, Int.negSucc 596313197, Int.negSucc 132020636,
    Int.ofNat 404410355, Int.negSucc 211811921, Int.negSucc 69254221, Int.ofNat 152947080, Int.negSucc 53980675, Int.negSucc 52640922, Int.ofNat 59424591, Int.negSucc 1222524,
    Int.negSucc 39408549, Int.ofNat 18293472, Int.ofNat 19965838, Int.negSucc 12937388, Int.negSucc 4028733, Int.ofNat 2981474, Int.negSucc 3213476, Int.ofNat 3203480,
    Int.ofNat 2610543, Int.negSucc 4405901, Int.ofNat 929899, Int.ofNat 2750077, Int.negSucc 3672685, Int.negSucc 1423877, Int.ofNat 3635312, Int.ofNat 1293838,
    Int.negSucc 1019823, Int.negSucc 358893, Int.negSucc 430500, Int.negSucc 376441, Int.ofNat 154723, Int.ofNat 80002, Int.negSucc 19710, Int.ofNat 38227,
    Int.ofNat 458, Int.negSucc 6243, Int.ofNat 5037, Int.negSucc 1687, Int.negSucc 104, Int.ofNat 504, Int.negSucc 367, Int.ofNat 179
],
  [
    Int.negSucc 425001855930, Int.ofNat 986135149916, Int.negSucc 1226952571067, Int.ofNat 1182434474744, Int.negSucc 506874777770, Int.negSucc 848373452984, Int.ofNat 2554209792244, Int.negSucc 4044763827296,
    Int.ofNat 4794832432911, Int.negSucc 4572012666527, Int.ofNat 3527205415049, Int.negSucc 2090266821365, Int.ofNat 748796170677, Int.ofNat 160298635840, Int.negSucc 546301481346, Int.ofNat 527060697342,
    Int.negSucc 311896909632, Int.ofNat 84970124432, Int.ofNat 55835292423, Int.negSucc 96988755643, Int.ofNat 72079290809, Int.negSucc 23517183881, Int.negSucc 18395089864, Int.ofNat 39494398572,
    Int.negSucc 38236339430, Int.ofNat 21428624062, Int.negSucc 270976102, Int.negSucc 14439412066, Int.ofNat 17205893450, Int.negSucc 9951743327, Int.negSucc 305186279, Int.ofNat 6668579608,
    Int.negSucc 6609795224, Int.ofNat 2424360101, Int.ofNat 1661277050, Int.negSucc 2954168044, Int.ofNat 1655911736, Int.ofNat 276228861, Int.negSucc 1170513231, Int.ofNat 785288544,
    Int.ofNat 44652800, Int.negSucc 476219134, Int.ofNat 325225637, Int.ofNat 36810818, Int.negSucc 208162344, Int.ofNat 121646253, Int.ofNat 35990424, Int.negSucc 96425649,
    Int.ofNat 37032422, Int.ofNat 31963036, Int.negSucc 31732757, Int.ofNat 9812198, Int.ofNat 6606188, Int.negSucc 19392134, Int.ofNat 9561015, Int.ofNat 11283636,
    Int.negSucc 12932352, Int.negSucc 950724, Int.ofNat 9402666, Int.negSucc 4539397, Int.negSucc 5276835, Int.ofNat 4304934, Int.ofNat 2521939, Int.negSucc 1091972,
    Int.ofNat 17235, Int.negSucc 344825, Int.negSucc 903168, Int.ofNat 113483, Int.ofNat 221008, Int.negSucc 99099, Int.ofNat 68227, Int.ofNat 25117,
    Int.negSucc 28748, Int.ofNat 16296, Int.negSucc 4213, Int.negSucc 715, Int.ofNat 1370, Int.negSucc 817, Int.ofNat 329, Int.negSucc 99
]
]

private def st_LHA_ccc3_p4 : List (List Int) := [
  [
    Int.negSucc 2372589167053, Int.ofNat 4787686746802, Int.negSucc 4906639984676, Int.ofNat 5052133405702, Int.negSucc 5092320955377, Int.ofNat 4821402534042, Int.negSucc 4049076284157, Int.ofNat 2731563933359,
    Int.negSucc 1053588070528, Int.negSucc 610920633057, Int.ofNat 1853287425430, Int.negSucc 2413951630668, Int.ofNat 2288670603498, Int.negSucc 1701640771346, Int.ofNat 974085329246, Int.negSucc 373690121984,
    Int.ofNat 25603087615, Int.ofNat 86355676482, Int.negSucc 56604798731, Int.negSucc 14597305049, Int.ofNat 64164382358, Int.negSucc 72535904059, Int.ofNat 48673354635, Int.negSucc 12144184263,
    Int.negSucc 18679304806, Int.ofNat 32539258012, Int.negSucc 27672386161, Int.ofNat 11073855715, Int.ofNat 5949078605, Int.negSucc 14314359638, Int.ofNat 11905378801, Int.negSucc 3450545925,
    Int.negSucc 3989770127, Int.ofNat 6128881692, Int.negSucc 3487938469, Int.negSucc 406305955, Int.ofNat 2425716361, Int.negSucc 1898821851, Int.ofNat 228211462, Int.ofNat 888055679,
    Int.negSucc 846498746, Int.ofNat 168958482, Int.ofNat 343076230, Int.negSucc 348204489, Int.ofNat 65635168, Int.ofNat 143233153, Int.negSucc 139433491, Int.ofNat 15691185,
    Int.ofNat 62971945, Int.negSucc 47533982, Int.ofNat 8212524, Int.ofNat 22092932, Int.negSucc 29639434, Int.ofNat 2900099, Int.ofNat 20576949, Int.negSucc 12115480,
    Int.negSucc 6661988, Int.ofNat 10802879, Int.negSucc 946894, Int.negSucc 6864637, Int.ofNat 1758669, Int.ofNat 3247326, Int.ofNat 128521, Int.ofNat 44266,
    Int.negSucc 231761, Int.negSucc 997510, Int.negSucc 310783, Int.ofNat 291415, Int.ofNat 12143, Int.negSucc 25207, Int.ofNat 77160, Int.negSucc 17711,
    Int.negSucc 9562, Int.ofNat 13688, Int.negSucc 7117, Int.ofNat 1415, Int.ofNat 815, Int.negSucc 981, Int.ofNat 583, Int.negSucc 255
],
  [
    Int.negSucc 621399216615, Int.ofNat 1090621976482, Int.negSucc 815951212702, Int.ofNat 831613860583, Int.negSucc 1473814220950, Int.ofNat 2728962155697, Int.negSucc 4179980595050, Int.ofNat 5209638505997,
    Int.negSucc 5331683342511, Int.ofNat 4445710211053, Int.negSucc 2871746778773, Int.ofNat 1164563043194, Int.ofNat 164388377373, Int.negSucc 856091080279, Int.ofNat 949791224144, Int.negSucc 680193826583,
    Int.ofNat 317018513698, Int.negSucc 43424275576, Int.negSucc 80828462705, Int.ofNat 86118984114, Int.negSucc 35395920153, Int.negSucc 18668179188, Int.ofNat 49033352109, Int.negSucc 50641662174,
    Int.ofNat 31354124327, Int.negSucc 4532857507, Int.negSucc 16566263767, Int.ofNat 23762321248, Int.negSucc 17056750334, Int.ofNat 3602906361, Int.ofNat 7374240071, Int.negSucc 10383700522,
    Int.ofNat 6194854960, Int.ofNat 212628467, Int.negSucc 4024117876, Int.ofNat 3721921373, Int.negSucc 1065290450, Int.negSucc 1218492593, Int.ofNat 1686496000, Int.negSucc 747157229,
    Int.negSucc 329033040, Int.ofNat 685000255, Int.negSucc 361352097, Int.negSucc 95265042, Int.ofNat 269427750, Int.negSucc 149105979, Int.negSucc 37601636, Int.ofNat 105083017,
    Int.negSucc 56218911, Int.negSucc 11581930, Int.ofNat 46924600, Int.negSucc 30159818, Int.negSucc 15613886, Int.ofNat 27388185, Int.negSucc 2824804, Int.negSucc 13242366,
    Int.ofNat 7351466, Int.ofNat 4106551, Int.negSucc 5912804, Int.negSucc 1496093, Int.ofNat 2779584, Int.ofNat 1214986, Int.ofNat 420743, Int.ofNat 211464,
    Int.negSucc 1066121, Int.negSucc 845961, Int.ofNat 306326, Int.ofNat 109184, Int.negSucc 96618, Int.ofNat 126792, Int.negSucc 9443, Int.negSucc 25044,
    Int.ofNat 23140, Int.negSucc 10140, Int.ofNat 2027, Int.ofNat 386, Int.negSucc 407, Int.ofNat 86, Int.ofNat 50, Int.negSucc 56
],
  [
    Int.ofNat 1805296542981, Int.negSucc 3697670097211, Int.ofNat 3894885155078, Int.negSucc 4028415051709, Int.ofNat 3871615469571, Int.negSucc 3237496318496, Int.ofNat 2080027099228, Int.negSucc 554036631260,
    Int.negSucc 1012306448332, Int.ofNat 2236530893219, Int.negSucc 2839981169101, Int.ofNat 2762233158119, Int.negSucc 2170564306365, Int.ofNat 1364444752555, Int.negSucc 634402823017, Int.ofNat 152866945700,
    Int.ofNat 55837842637, Int.negSucc 72012817447, Int.ofNat 6957593207, Int.ofNat 54846736982, Int.negSucc 76520022951, Int.ofNat 59311999706, Int.negSucc 22342194009, Int.negSucc 13588176058,
    Int.ofNat 34230263123, Int.negSucc 34751291798, Int.ofNat 19626866479, Int.ofNat 442396151, Int.negSucc 14322569822, Int.ofNat 16378865625, Int.negSucc 8801754243, Int.negSucc 1183441383,
    Int.ofNat 6874963710, Int.negSucc 6231310048, Int.ofNat 1905895949, Int.ofNat 1925065407, Int.negSucc 2889424925, Int.ofNat 1466738066, Int.ofNat 371962955, Int.negSucc 1133797378,
    Int.ofNat 719088532, Int.ofNat 45805986, Int.negSucc 421174478, Int.ofNat 293414130, Int.ofNat 7597767, Int.negSucc 158317228, Int.ofNat 103743876, Int.ofNat 9047480,
    Int.negSucc 57336521, Int.ofNat 39285964, Int.ofNat 7719145, Int.negSucc 35279832, Int.ofNat 9543949, Int.ofNat 19757992, Int.negSucc 11079000, Int.negSucc 8104685,
    Int.ofNat 9283092, Int.ofNat 1606653, Int.negSucc 7186936, Int.ofNat 459397, Int.ofNat 4013204, Int.ofNat 90128, Int.ofNat 50934, Int.ofNat 107036,
    Int.negSucc 1470221, Int.negSucc 358257, Int.ofNat 562465, Int.negSucc 126588, Int.negSucc 27162, Int.ofNat 149930, Int.negSucc 70135, Int.negSucc 405,
    Int.ofNat 25021, Int.negSucc 18794, Int.ofNat 6890, Int.negSucc 150, Int.negSucc 1616, Int.ofNat 1285, Int.negSucc 654, Int.ofNat 257
],
  [
    Int.ofNat 1219438670690, Int.negSucc 2296834985792, Int.ofNat 2029028669663, Int.negSucc 1988821443504, Int.ofNat 2446756367972, Int.negSucc 3354878371892, Int.ofNat 4321660930972, Int.negSucc 4819029190689,
    Int.ofNat 4485757298991, Int.negSucc 3333233345291, Int.ofNat 1733049976255, Int.negSucc 211076713354, Int.negSucc 813671229953, Int.ofNat 1194255458503, Int.negSucc 1055279585929, Int.ofNat 664246097601,
    Int.negSucc 274269649281, Int.ofNat 25953715078, Int.ofNat 62820709839, Int.negSucc 47504011307, Int.negSucc 2840830716, Int.ofNat 41717203554, Int.negSucc 52310688056, Int.ofNat 38350436491,
    Int.negSucc 12583704558, Int.negSucc 11231633949, Int.ofNat 23340786200, Int.negSucc 21066114843, Int.ofNat 9107449091, Int.ofNat 3811240233, Int.negSucc 10409785766, Int.ofNat 8846639260,
    Int.negSucc 2658219841, Int.negSucc 2815380757, Int.ofNat 4386512099, Int.negSucc 2486836405, Int.negSucc 278659841, Int.ofNat 1675958520, Int.negSucc 1286247479, Int.ofNat 139625763,
    Int.ofNat 594141444, Int.negSucc 540616116, Int.ofNat 89694203, Int.ofNat 225196031, Int.negSucc 209803477, Int.ofNat 23473642, Int.ofNat 98137343, Int.negSucc 77096031,
    Int.negSucc 1252676, Int.ofNat 49852952, Int.negSucc 35551165, Int.negSucc 19687125, Int.ofNat 34211319, Int.negSucc 162817, Int.negSucc 20854918, Int.ofNat 9119949,
    Int.ofNat 8220850, Int.negSucc 9529500, Int.negSucc 1403958, Int.ofNat 4803274, Int.negSucc 522315, Int.ofNat 640309, Int.ofNat 1350629, Int.negSucc 2017259,
    Int.negSucc 1001725, Int.ofNat 772826, Int.negSucc 88103, Int.negSucc 111236, Int.ofNat 218545, Int.negSucc 61636, Int.negSucc 21863, Int.ofNat 33129,
    Int.negSucc 15925, Int.ofNat 2631, Int.ofNat 1217, Int.negSucc 725, Int.negSucc 151, Int.ofNat 412, Int.negSucc 311, Int.ofNat 159
],
  [
    Int.negSucc 1061767998501, Int.ofNat 2216319350966, Int.negSucc 2416029282602, Int.ofNat 2522345817413, Int.negSucc 2307232897303, Int.ofNat 1630847202600, Int.negSucc 528432704393, Int.negSucc 777274070868,
    Int.ofNat 1952875108709, Int.negSucc 2689584617171, Int.ofNat 2831546879583, Int.negSucc 2432185597146, Int.ofNat 1712556792363, Int.negSucc 949895035050, Int.ofNat 359758619999, Int.negSucc 30169483989,
    Int.negSucc 71751011400, Int.ofNat 42959228213, Int.ofNat 19809417161, Int.negSucc 58459043816, Int.ofNat 58160064598, Int.negSucc 31151911910, Int.negSucc 2419576829, Int.ofNat 26501255592,
    Int.negSucc 33486763348, Int.ofNat 24363616068, Int.negSucc 6701570276, Int.negSucc 9321764228, Int.ofNat 16095442186, Int.negSucc 12345668049, Int.ofNat 2969994688, Int.ofNat 4983881526,
    Int.negSucc 7173834596, Int.ofNat 4116329441, Int.ofNat 421831550, Int.negSucc 2903709395, Int.ofNat 2405882352, Int.negSucc 420507407, Int.negSucc 1034706753, Int.ofNat 1098007060,
    Int.negSucc 292741185, Int.negSucc 394415216, Int.ofNat 463630738, Int.negSucc 116766360, Int.negSucc 182005215, Int.ofNat 195595285, Int.negSucc 27524385, Int.negSucc 96686108,
    Int.ofNat 87236468, Int.ofNat 2288542, Int.negSucc 66343722, Int.ofNat 34856644, Int.ofNat 24847768, Int.negSucc 32215356, Int.ofNat 3039561, Int.ofNat 16149057,
    Int.negSucc 11116967, Int.negSucc 3483070, Int.ofNat 6783384, Int.negSucc 2148429, Int.negSucc 178654, Int.ofNat 3859903, Int.negSucc 1761442, Int.negSucc 2540345,
    Int.ofNat 938534, Int.ofNat 356432, Int.negSucc 492842, Int.ofNat 286547, Int.ofNat 110174, Int.negSucc 165776, Int.ofNat 71865, Int.ofNat 8853,
    Int.negSucc 30649, Int.ofNat 20091, Int.negSucc 6458, Int.negSucc 291, Int.ofNat 1728, Int.negSucc 1233, Int.ofNat 585, Int.negSucc 217
],
  [
    Int.negSucc 1223434426619, Int.ofNat 2333972930512, Int.negSucc 2112450033223, Int.ofNat 2041579302482, Int.negSucc 2313675263390, Int.ofNat 2881182668736, Int.negSucc 3447143600327, Int.ofNat 3629866737821,
    Int.negSucc 3192015054223, Int.ofNat 2184394285837, Int.negSucc 918319268718, Int.negSucc 204481572952, Int.ofNat 890959756245, Int.negSucc 1069662403458, Int.ofNat 871947908755, Int.negSucc 520490155942,
    Int.ofNat 206821507114, Int.negSucc 23698001056, Int.negSucc 32040758581, Int.ofNat 13985374306, Int.ofNat 21726879313, Int.negSucc 42031695783, Int.ofNat 38988294607, Int.negSucc 19996229255,
    Int.negSucc 2565643744, Int.ofNat 18086964045, Int.negSucc 21303550946, Int.ofNat 13526817448, Int.negSucc 1202521944, Int.negSucc 8085566219, Int.ofNat 10021116026, Int.negSucc 5574514542,
    Int.negSucc 666420244, Int.ofNat 4266925705, Int.negSucc 3806406891, Int.ofNat 1012822973, Int.ofNat 1374613373, Int.negSucc 1847480812, Int.ofNat 796071843, Int.ofNat 412640138,
    Int.negSucc 807479890, Int.ofNat 412388459, Int.ofNat 149933562, Int.negSucc 360254565, Int.ofNat 181957584, Int.ofNat 77181447, Int.negSucc 164756029, Int.ofNat 77914883,
    Int.ofNat 51011131, Int.negSucc 88427629, Int.ofNat 16745728, Int.ofNat 41547977, Int.negSucc 28087472, Int.negSucc 2860968, Int.ofNat 14160669, Int.negSucc 9917780,
    Int.negSucc 640009, Int.ofNat 6175672, Int.negSucc 5243666, Int.ofNat 160789, Int.ofNat 6059069, Int.negSucc 1552510, Int.negSucc 3394672, Int.ofNat 757785,
    Int.ofNat 497247, Int.negSucc 570194, Int.ofNat 277014, Int.ofNat 199341, Int.negSucc 188820, Int.ofNat 48490, Int.ofNat 31587, Int.negSucc 34847,
    Int.ofNat 13666, Int.negSucc 351, Int.negSucc 2378, Int.ofNat 1113, Int.ofNat 56, Int.negSucc 385, Int.ofNat 295, Int.negSucc 148
],
  [
    Int.ofNat 536836814398, Int.negSucc 1142884056863, Int.ofNat 1288789778138, Int.negSucc 1357112098462, Int.ofNat 1180145024241, Int.negSucc 668521767163, Int.negSucc 128620885760, Int.ofNat 1027449805442,
    Int.negSucc 1779871594808, Int.ofNat 2178275614976, Int.negSucc 2142459336050, Int.ofNat 1745169778953, Int.negSucc 1166587431496, Int.ofNat 606712083437, Int.negSucc 204130958305, Int.negSucc 520846511,
    Int.ofNat 48841013552, Int.negSucc 18117197903, Int.negSucc 24010818761, Int.ofNat 42511053575, Int.negSucc 33418935180, Int.ofNat 9541539310, Int.ofNat 13721993858, Int.negSucc 26173828517,
    Int.ofNat 24841701111, Int.negSucc 13094620236, Int.negSucc 1786125654, Int.ofNat 12123303874, Int.negSucc 13668224114, Int.ofNat 7567074123, Int.ofNat 938821243, Int.negSucc 6280134698,
    Int.ofNat 6145130147, Int.negSucc 2257380007, Int.negSucc 1702492607, Int.ofNat 3096118925, Int.negSucc 1875853915, Int.negSucc 181952753, Int.ofNat 1303305022, Int.negSucc 1018752392,
    Int.ofNat 87185653, Int.ofNat 534967509, Int.negSucc 484607082, Int.ofNat 59585021, Int.ofNat 237918774, Int.negSucc 213767431, Int.ofNat 22835556, Int.ofNat 115866627,
    Int.negSucc 96578489, Int.negSucc 12123152, Int.ofNat 57211876, Int.negSucc 21049484, Int.negSucc 8980825, Int.ofNat 12901871, Int.negSucc 9934291, Int.ofNat 948868,
    Int.ofNat 7858882, Int.negSucc 7524421, Int.negSucc 1895718, Int.ofNat 7967241, Int.ofNat 274528, Int.negSucc 4409698, Int.negSucc 24976, Int.ofNat 1010322,
    Int.negSucc 685275, Int.ofNat 27421, Int.ofNat 498589, Int.negSucc 223485, Int.negSucc 69058, Int.ofNat 136276, Int.negSucc 67163, Int.negSucc 779,
    Int.ofNat 22495, Int.negSucc 16408, Int.ofNat 6193, Int.negSucc 676, Int.negSucc 802, Int.ofNat 687, Int.negSucc 338, Int.ofNat 125
],
  [
    Int.ofNat 897765395768, Int.negSucc 1719906261355, Int.ofNat 1567445492312, Int.negSucc 1502207876424, Int.ofNat 1644297218615, Int.negSucc 1960748375690, Int.ofNat 2262360980047, Int.negSucc 2311552202229,
    Int.ofNat 1968685853094, Int.negSucc 1280025150272, Int.ofNat 454033696736, Int.ofNat 252055206213, Int.negSucc 659773804881, Int.ofNat 737301907534, Int.negSucc 581072516474, Int.ofNat 339770241273,
    Int.negSucc 135083338689, Int.ofNat 21018730377, Int.ofNat 10466296448, Int.ofNat 2439442061, Int.negSucc 22855196933, Int.ofNat 30841207365, Int.negSucc 23456724938, Int.ofNat 7402376597,
    Int.ofNat 8240852594, Int.negSucc 16657693120, Int.ofNat 15517116349, Int.negSucc 7292642020, Int.negSucc 2431289208, Int.ofNat 8238798755, Int.negSucc 7884929073, Int.ofNat 3173629076,
    Int.ofNat 1895901814, Int.negSucc 4128146784, Int.ofNat 3004273255, Int.negSucc 357606992, Int.negSucc 1542139531, Int.ofNat 1677753167, Int.negSucc 597249289, Int.negSucc 472822780,
    Int.ofNat 765545923, Int.negSucc 374588523, Int.negSucc 138722409, Int.ofNat 326195112, Int.negSucc 174546740, Int.negSucc 47824869, Int.ofNat 135671269, Int.negSucc 72767201,
    Int.negSucc 29563705, Int.ofNat 52773990, Int.negSucc 13686754, Int.negSucc 5475539, Int.ofNat 9125765, Int.negSucc 12928800, Int.ofNat 4044212, Int.ofNat 9530860,
    Int.negSucc 9485346, Int.negSucc 3288163, Int.ofNat 8410336, Int.ofNat 1663365, Int.negSucc 3956078, Int.negSucc 752961, Int.ofNat 683211, Int.negSucc 560756,
    Int.ofNat 15457, Int.ofNat 526926, Int.negSucc 173552, Int.negSucc 104519, Int.ofNat 133117, Int.negSucc 48048, Int.negSucc 11710, Int.ofNat 20905,
    Int.negSucc 10157, Int.ofNat 1950, Int.ofNat 267, Int.ofNat 21, Int.negSucc 401, Int.ofNat 402, Int.negSucc 246, Int.ofNat 112
]
]

private def st_LHA_ccc3_p5 : List (List Int) := [
  [
    Int.negSucc 230948967916, Int.ofNat 506120742298, Int.negSucc 598740456443, Int.ofNat 640670614383, Int.negSucc 526960774286, Int.ofNat 206532058073, Int.ofNat 281662072105, Int.negSucc 815847479497,
    Int.ofNat 1240552951330, Int.negSucc 1433844813866, Int.ofNat 1358653635570, Int.negSucc 1072670897371, Int.ofNat 694401502447, Int.negSucc 346537897721, Int.ofNat 107561568326, Int.ofNat 6404382536,
    Int.negSucc 27654824602, Int.ofNat 6215897935, Int.ofNat 17496840044, Int.negSucc 24789427479, Int.ofNat 15806233811, Int.ofNat 226491633, Int.negSucc 13719920441, Int.ofNat 19071912488,
    Int.negSucc 15465248340, Int.ofNat 5983377046, Int.ofNat 4169661990, Int.negSucc 10094171051, Int.ofNat 9610879307, Int.negSucc 4258823966, Int.negSucc 1953100468, Int.ofNat 5270548733,
    Int.negSucc 4500859933, Int.ofNat 1270275496, Int.ofNat 1659920378, Int.negSucc 2503716986, Int.ofNat 1407662182, Int.ofNat 217015015, Int.negSucc 1066182205, Int.ofNat 832254276,
    Int.negSucc 102266882, Int.negSucc 398950623, Int.ofNat 392598068, Int.negSucc 91540987, Int.negSucc 143981763, Int.ofNat 160033908, Int.negSucc 43899041, Int.negSucc 54577193,
    Int.ofNat 54650461, Int.negSucc 9169380, Int.negSucc 8456151, Int.ofNat 14529318, Int.negSucc 13614957, Int.negSucc 2005411, Int.ofNat 12369838, Int.negSucc 5195203,
    Int.negSucc 6943039, Int.ofNat 5640870, Int.ofNat 4766307, Int.negSucc 2458948, Int.negSucc 2286971, Int.ofNat 404941, Int.negSucc 222333, Int.negSucc 282934,
    Int.ofNat 615063, Int.ofNat 18297, Int.negSucc 263808, Int.ofNat 151187, Int.ofNat 15647, Int.negSucc 70871, Int.ofNat 42327, Int.negSucc 5265,
    Int.negSucc 9515, Int.ofNat 8430, Int.negSucc 3775, Int.ofNat 885, Int.ofNat 76, Int.negSucc 182, Int.ofNat 99, Int.negSucc 35
],
  [
    Int.negSucc 560259075291, Int.ofNat 1073915899867, Int.negSucc 977887921991, Int.ofNat 928863357193, Int.negSucc 997263299174, Int.ofNat 1163726635342, Int.negSucc 1318120756058, Int.ofNat 1323709390439,
    Int.negSucc 1102917898436, Int.ofNat 687493471111, Int.negSucc 202404392571, Int.negSucc 202246139483, Int.ofNat 425884845952, Int.negSucc 455383586848, Int.ofNat 351794423352, Int.negSucc 204088485244,
    Int.ofNat 82637426647, Int.negSucc 16614395244, Int.negSucc 1073109395, Int.negSucc 5954102796, Int.ofNat 16102237965, Int.negSucc 18458614160, Int.ofNat 12168182183, Int.negSucc 1731591454,
    Int.negSucc 7396697716, Int.ofNat 11449521083, Int.negSucc 9529797196, Int.ofNat 3612563858, Int.ofNat 2644240201, Int.negSucc 5953770682, Int.ofNat 5200697561, Int.negSucc 1799111540,
    Int.negSucc 1582317443, Int.ofNat 2940186413, Int.negSucc 2064040903, Int.ofNat 221540763, Int.ofNat 1081075368, Int.negSucc 1186550057, Int.ofNat 467871197, Int.ofNat 272448115,
    Int.negSucc 515733749, Int.ofNat 292936578, Int.ofNat 37864665, Int.negSucc 188803640, Int.ofNat 132956270, Int.negSucc 4923007, Int.negSucc 64432592, Int.ofNat 44497453,
    Int.negSucc 7132043, Int.negSucc 8702678, Int.ofNat 21546747, Int.negSucc 13481222, Int.negSucc 10373369, Int.ofNat 13368142, Int.ofNat 1645305, Int.negSucc 8721426,
    Int.ofNat 663680, Int.ofNat 6332211, Int.ofNat 601975, Int.negSucc 2911966, Int.negSucc 832902, Int.negSucc 96365, Int.negSucc 67170, Int.ofNat 505164,
    Int.ofNat 51668, Int.negSucc 190662, Int.ofNat 97964, Int.ofNat 9041, Int.negSucc 40490, Int.ofNat 24148, Int.negSucc 6236, Int.negSucc 59,
    Int.ofNat 803, Int.negSucc 1091, Int.ofNat 1508, Int.negSucc 1503, Int.ofNat 1097, Int.negSucc 623, Int.ofNat 288, Int.negSucc 111
],
  [
    Int.ofNat 77294322934, Int.negSucc 181905880245, Int.ofNat 239570394127, Int.negSucc 267787000257, Int.ofNat 204108225757, Int.negSucc 19637311936, Int.negSucc 260032401078, Int.ofNat 560818612649,
    Int.negSucc 790988566648, Int.ofNat 881542342625, Int.negSucc 815411228438, Int.ofNat 631077231601, Int.negSucc 400495318110, Int.ofNat 194999015779, Int.negSucc 57690065967, Int.negSucc 5457782279,
    Int.ofNat 15754453417, Int.negSucc 3144988958, Int.negSucc 9477704288, Int.ofNat 12392970247, Int.negSucc 6571964308, Int.negSucc 2400520611, Int.ofNat 9258433918, Int.negSucc 11253000982,
    Int.ofNat 8328115444, Int.negSucc 2456831984, Int.negSucc 3349003208, Int.ofNat 6413659990, Int.negSucc 5679125639, Int.ofNat 2227918442, Int.ofNat 1508848548, Int.negSucc 3372754447,
    Int.ofNat 2753346255, Int.negSucc 713397025, Int.negSucc 1076782869, Int.ofNat 1577065185, Int.negSucc 892683437, Int.negSucc 106182746, Int.ofNat 641909485, Int.negSucc 532154874,
    Int.ofNat 101747530, Int.ofNat 208936167, Int.negSucc 231199073, Int.ofNat 84331322, Int.ofNat 56029936, Int.negSucc 86574545, Int.ofNat 32181764, Int.ofNat 10546702,
    Int.negSucc 20498684, Int.ofNat 21668415, Int.negSucc 812684, Int.negSucc 21548767, Int.ofNat 7081069, Int.ofNat 13866955, Int.negSucc 7949973, Int.negSucc 8204853,
    Int.ofNat 7636647, Int.ofNat 5288134, Int.negSucc 3931169, Int.negSucc 2258977, Int.ofNat 408581, Int.negSucc 126954, Int.ofNat 236062, Int.ofNat 337166,
    Int.negSucc 149454, Int.negSucc 62698, Int.ofNat 89684, Int.negSucc 22771, Int.negSucc 24801, Int.ofNat 24944, Int.negSucc 6667, Int.negSucc 4501,
    Int.ofNat 5361, Int.negSucc 2457, Int.ofNat 309, Int.ofNat 372, Int.negSucc 328, Int.ofNat 157, Int.negSucc 52, Int.ofNat 11
],
  [
    Int.ofNat 343295797519, Int.negSucc 654783688439, Int.ofNat 587480773731, Int.negSucc 547052734594, Int.ofNat 580397526265, Int.negSucc 678309204475, Int.ofNat 773994549434, Int.negSucc 782561022881,
    Int.ofNat 654407250687, Int.negSucc 406975630864, Int.ofNat 115482936237, Int.ofNat 128635248987, Int.negSucc 263709812306, Int.ofNat 281290692927, Int.negSucc 218231727009, Int.ofNat 128404315959,
    Int.negSucc 54339446072, Int.ofNat 13508720296, Int.negSucc 1515282754, Int.ofNat 4209218363, Int.negSucc 8915674791, Int.ofNat 9485754743, Int.negSucc 5629645681, Int.negSucc 41647410,
    Int.ofNat 4651207131, Int.negSucc 6386659342, Int.ofNat 4992155618, Int.negSucc 1641365248, Int.negSucc 1716719395, Int.ofNat 3384098849, Int.negSucc 2854631223, Int.ofNat 936352244,
    Int.ofNat 917836238, Int.negSucc 1639392679, Int.ofNat 1148512974, Int.negSucc 134714578, Int.negSucc 580186768, Int.ofNat 644608798, Int.negSucc 268898738, Int.negSucc 130695564,
    Int.ofNat 269105811, Int.negSucc 158101478, Int.negSucc 7382229, Int.ofNat 93370127, Int.negSucc 74311655, Int.ofNat 5471788, Int.ofNat 30647763, Int.negSucc 24448491,
    Int.ofNat 11781913, Int.ofNat 10675174, Int.negSucc 24503039, Int.negSucc 2337107, Int.ofNat 21156702, Int.negSucc 3158867, Int.negSucc 14758419, Int.ofNat 5582182,
    Int.ofNat 9182538, Int.negSucc 2841347, Int.negSucc 3705628, Int.ofNat 7185, Int.ofNat 159287, Int.ofNat 120023, Int.ofNat 318217, Int.ofNat 36795,
    Int.negSucc 120710, Int.ofNat 10365, Int.ofNat 45863, Int.negSucc 22348, Int.negSucc 9459, Int.ofNat 13655, Int.negSucc 2129, Int.negSucc 5886,
    Int.ofNat 5640, Int.negSucc 1935, Int.negSucc 788, Int.ofNat 1554, Int.negSucc 1221, Int.ofNat 681, Int.negSucc 302, Int.ofNat 112
],
  [
    Int.negSucc 33709624072, Int.ofNat 81056008976, Int.negSucc 110105634646, Int.ofNat 124801349331, Int.negSucc 92622708213, Int.negSucc 3853401046, Int.ofNat 154798541663, Int.negSucc 323503332461,
    Int.ofNat 460245828113, Int.negSucc 523583653035, Int.ofNat 498281917760, Int.negSucc 400630344651, Int.ofNat 268816883632, Int.negSucc 144436755590, Int.ofNat 55516526922, Int.negSucc 9218639519,
    Int.negSucc 4242288079, Int.ofNat 1409096833, Int.ofNat 3985027232, Int.negSucc 5381705789, Int.ofNat 2549644564, Int.ofNat 1804817362, Int.negSucc 4984705969, Int.ofNat 5657212635,
    Int.negSucc 3924494205, Int.ofNat 870361216, Int.ofNat 1985785311, Int.negSucc 3370282595, Int.ofNat 2838159590, Int.negSucc 1001399497, Int.negSucc 888779609, Int.ofNat 1769416581,
    Int.negSucc 1381411821, Int.ofNat 312842612, Int.ofNat 578582795, Int.negSucc 794363367, Int.ofNat 422602504, Int.ofNat 73842013, Int.negSucc 317268270, Int.ofNat 244130400,
    Int.negSucc 29100012, Int.negSucc 106468671, Int.ofNat 101218782, Int.negSucc 26604331, Int.negSucc 38043122, Int.ofNat 42005990, Int.negSucc 5959035, Int.negSucc 12987651,
    Int.ofNat 19072599, Int.negSucc 12376356, Int.negSucc 17913522, Int.ofNat 20835125, Int.ofNat 7660342, Int.negSucc 18772176, Int.ofNat 192235, Int.ofNat 12514945,
    Int.negSucc 722776, Int.negSucc 5029845, Int.negSucc 244862, Int.ofNat 285401, Int.negSucc 386284, Int.ofNat 554749, Int.ofNat 420537, Int.negSucc 419409,
    Int.negSucc 57432, Int.ofNat 234236, Int.negSucc 100138, Int.negSucc 45758, Int.ofNat 70620, Int.negSucc 27216, Int.negSucc 8691, Int.ofNat 16058,
    Int.negSucc 8818, Int.ofNat 1518, Int.ofNat 1485, Int.negSucc 1635, Int.ofNat 967, Int.negSucc 421, Int.ofNat 146, Int.negSucc 41
],
  [
    Int.negSucc 218497084551, Int.ofNat 412701358565, Int.negSucc 360009943179, Int.ofNat 324452852085, Int.negSucc 342582229737, Int.ofNat 412922811471, Int.negSucc 492766397319, Int.ofNat 523096097195,
    Int.negSucc 464600009183, Int.ofNat 321219016733, Int.negSucc 137237360029, Int.negSucc 27992300153, Int.ofNat 130397391493, Int.negSucc 158664792768, Int.ofNat 131735354231, Int.negSucc 82106416892,
    Int.ofNat 37521322175, Int.negSucc 11028203359, Int.ofNat 1750733590, Int.negSucc 1937879893, Int.ofNat 4070418579, Int.negSucc 4333892615, Int.ofNat 2412978654, Int.ofNat 316297643,
    Int.negSucc 2402721367, Int.ofNat 3050790011, Int.negSucc 2253067117, Int.ofNat 628992546, Int.ofNat 911706220, Int.negSucc 1617834523, Int.ofNat 1300554933, Int.negSucc 372907296,
    Int.negSucc 475243647, Int.ofNat 762973866, Int.negSucc 490065240, Int.ofNat 10164702, Int.ofNat 289463768, Int.negSucc 275213551, Int.ofNat 78093711, Int.ofNat 95343839,
    Int.negSucc 123942231, Int.ofNat 47030795, Int.ofNat 32741584, Int.negSucc 58536081, Int.ofNat 25816997, Int.ofNat 16881119, Int.negSucc 26801672, Int.ofNat 16595340,
    Int.ofNat 5218318, Int.negSucc 25709989, Int.ofNat 9993083, Int.ofNat 17439284, Int.negSucc 14305073, Int.negSucc 6877260, Int.ofNat 10871313, Int.ofNat 3212778,
    Int.negSucc 4123768, Int.negSucc 1634438, Int.negSucc 240501, Int.negSucc 378970, Int.ofNat 809966, Int.ofNat 659566, Int.negSucc 616025, Int.negSucc 148155,
    Int.ofNat 372068, Int.negSucc 115074, Int.negSucc 98230, Int.ofNat 98852, Int.negSucc 18737, Int.negSucc 23402, Int.ofNat 19299, Int.negSucc 3806,
    Int.negSucc 3590, Int.ofNat 3339, Int.negSucc 1092, Int.negSucc 255, Int.ofNat 543, Int.negSucc 387, Int.ofNat 193, Int.negSucc 76
],
  [
    Int.ofNat 49950799336, Int.negSucc 100513005894, Int.ofNat 101409598045, Int.negSucc 98841656481, Int.ofNat 85089697504, Int.negSucc 50408635487, Int.negSucc 11020629723, Int.ofNat 94350279426,
    Int.negSucc 182053739239, Int.ofNat 249662859653, Int.negSucc 276940919195, Int.ofNat 257832429451, Int.negSucc 203059979945, Int.ofNat 133985715426, Int.negSucc 71958736509, Int.ofNat 29603521155,
    Int.negSucc 8306392925, Int.ofNat 1695891399, Int.negSucc 1492540961, Int.ofNat 1930289924, Int.negSucc 976572018, Int.negSucc 837235658, Int.ofNat 2267891182, Int.negSucc 2547886605,
    Int.ofNat 1685886996, Int.negSucc 249086752, Int.negSucc 1025777302, Int.ofNat 1562337750, Int.negSucc 1222654691, Int.ofNat 341711839, Int.ofNat 492056351, Int.negSucc 809625942,
    Int.ofNat 558881912, Int.negSucc 51152892, Int.negSucc 309852657, Int.ofNat 328959859, Int.negSucc 116233361, Int.negSucc 97295428, Int.ofNat 151835926, Int.negSucc 60676519,
    Int.negSucc 43643454, Int.ofNat 74590460, Int.negSucc 32734270, Int.negSucc 29254633, Int.ofNat 45624343, Int.negSucc 17957118, Int.negSucc 11839176, Int.ofNat 27378087,
    Int.negSucc 20452431, Int.negSucc 11028515, Int.ofNat 25466720, Int.negSucc 1458352, Int.negSucc 15971923, Int.ofNat 5101326, Int.ofNat 8785568, Int.negSucc 1886885,
    Int.negSucc 3399147, Int.negSucc 1062316, Int.negSucc 652635, Int.ofNat 1227431, Int.ofNat 1226545, Int.negSucc 1034738, Int.negSucc 387421, Int.ofNat 713195,
    Int.negSucc 139390, Int.negSucc 258098, Int.ofNat 193898, Int.ofNat 774, Int.negSucc 76489, Int.ofNat 45362, Int.negSucc 779, Int.negSucc 15367,
    Int.ofNat 11080, Int.negSucc 3273, Int.negSucc 839, Int.ofNat 1615, Int.negSucc 1114, Int.ofNat 542, Int.negSucc 210, Int.ofNat 68
],
  [
    Int.ofNat 126609224391, Int.negSucc 237879191435, Int.ofNat 204092963109, Int.negSucc 180048009094, Int.ofNat 190146214453, Int.negSucc 237301710250, Int.ofNat 299049825144, Int.negSucc 339817984895,
    Int.ofNat 331257188376, Int.negSucc 267788208828, Int.ofNat 168552380046, Int.negSucc 65895310673, Int.negSucc 11362849706, Int.ofNat 50037270635, Int.negSucc 54412343691, Int.ofNat 39340087498,
    Int.negSucc 20374443127, Int.ofNat 7006094259, Int.negSucc 1296946060, Int.ofNat 649501578, Int.negSucc 1532552669, Int.ofNat 1790881956, Int.negSucc 1039398041, Int.negSucc 145488135,
    Int.ofNat 1045616898, Int.negSucc 1294482845, Int.ofNat 908707721, Int.negSucc 189961851, Int.negSucc 444367220, Int.ofNat 694940388, Int.negSucc 495061695, Int.ofNat 67350336,
    Int.ofNat 271172131, Int.negSucc 332410691, Int.ofNat 143205531, Int.ofNat 81646398, Int.negSucc 170815344, Int.ofNat 101917641, Int.ofNat 32423516, Int.negSucc 95505670,
    Int.ofNat 59710384, Int.ofNat 10239787, Int.negSucc 58714555, Int.ofNat 42651315, Int.ofNat 9245139, Int.negSucc 31928735, Int.ofNat 24112838, Int.negSucc 4525276,
    Int.negSucc 26148585, Int.ofNat 24522625, Int.ofNat 15208568, Int.negSucc 21568308, Int.negSucc 5155554, Int.ofNat 13604148, Int.ofNat 3183527, Int.negSucc 5084449,
    Int.negSucc 3363524, Int.negSucc 883123, Int.ofNat 2397055, Int.ofNat 1654861, Int.negSucc 1791229, Int.negSucc 459036, Int.ofNat 1141768, Int.negSucc 267657,
    Int.negSucc 401714, Int.ofNat 314301, Int.ofNat 731, Int.negSucc 121963, Int.ofNat 69630, Int.ofNat 481, Int.negSucc 23042, Int.ofNat 14819,
    Int.negSucc 3345, Int.negSucc 1625, Int.ofNat 1946, Int.negSucc 1008, Int.ofNat 321, Int.negSucc 45, Int.negSucc 17, Int.ofNat 16
]
]

private def st_LHA_ccc3_p6 : List (List Int) := [
  [
    Int.negSucc 70769519165, Int.ofNat 134060248995, Int.negSucc 117070528899, Int.ofNat 102362147218, Int.negSucc 97885778768, Int.ofNat 100343326417, Int.negSucc 96448657714, Int.ofNat 72406335960,
    Int.negSucc 24481992471, Int.negSucc 36838984825, Int.ofNat 92124142511, Int.negSucc 123703960309, Int.ofNat 124742442358, Int.negSucc 101251969720, Int.ofNat 66982872079, Int.negSucc 35474218879,
    Int.ofNat 14276085455, Int.negSucc 3966752625, Int.ofNat 812949591, Int.negSucc 509449524, Int.ofNat 394955125, Int.ofNat 186629875, Int.negSucc 835171788, Int.ofNat 1054212700,
    Int.negSucc 720922562, Int.ofNat 100406701, Int.ofNat 453496614, Int.negSucc 650197480, Int.ofNat 461406840, Int.negSucc 65026825, Int.negSucc 271132229, Int.ofNat 337129611,
    Int.negSucc 168904676, Int.negSucc 73723659, Int.ofNat 193456087, Int.negSucc 121734917, Int.negSucc 21247931, Int.ofNat 119372886, Int.negSucc 93688112, Int.negSucc 13731878,
    Int.ofNat 76003506, Int.negSucc 69848503, Int.ofNat 9326201, Int.ofNat 56331052, Int.negSucc 49007687, Int.ofNat 4316837, Int.ofNat 21112964, Int.negSucc 36173139,
    Int.ofNat 13611207, Int.ofNat 32391593, Int.negSucc 22951979, Int.negSucc 18308177, Int.ofNat 18020604, Int.ofNat 9918751, Int.negSucc 7067354, Int.negSucc 6190258,
    Int.negSucc 1166236, Int.ofNat 3780393, Int.ofNat 2307547, Int.negSucc 2763431, Int.negSucc 669811, Int.ofNat 1758707, Int.negSucc 369160, Int.negSucc 662313,
    Int.ofNat 462141, Int.ofNat 53461, Int.negSucc 207265, Int.ofNat 87780, Int.ofNat 25860, Int.negSucc 44380, Int.ofNat 17864, Int.ofNat 2748,
    Int.negSucc 7081, Int.ofNat 3962, Int.negSucc 822, Int.negSucc 452, Int.ofNat 558, Int.negSucc 337, Int.ofNat 150, Int.negSucc 54
],
  [
    Int.negSucc 45667998557, Int.ofNat 87211403116, Int.negSucc 78142412465, Int.ofNat 72114685199, Int.negSucc 77113361722, Int.ofNat 96110097263, Int.negSucc 124588240269, Int.ofNat 151972233433,
    Int.negSucc 166472821122, Int.ofNat 160636872702, Int.negSucc 134824463134, Int.ofNat 96621884027, Int.negSucc 57002516016, Int.ofNat 25270987811, Int.negSucc 5802934246, Int.negSucc 2397797964,
    Int.ofNat 3478982966, Int.negSucc 1927369310, Int.ofNat 565077289, Int.negSucc 210200799, Int.ofNat 455088479, Int.negSucc 635899549, Int.ofNat 480494693, Int.negSucc 67280852,
    Int.negSucc 309578375, Int.ofNat 461485850, Int.negSucc 342026242, Int.ofNat 58123057, Int.ofNat 187297552, Int.negSucc 274670685, Int.ofNat 152810665, Int.ofNat 49952863,
    Int.negSucc 179042890, Int.ofNat 161127573, Int.negSucc 10598332, Int.negSucc 114104802, Int.ofNat 131289970, Int.negSucc 48813240, Int.negSucc 67838962, Int.ofNat 95254425,
    Int.negSucc 42311369, Int.negSucc 25596508, Int.ofNat 69741844, Int.negSucc 36418851, Int.negSucc 24896144, Int.ofNat 38141214, Int.negSucc 24488259, Int.negSucc 4954580,
    Int.ofNat 39553804, Int.negSucc 19726953, Int.negSucc 28865455, Int.ofNat 20016771, Int.ofNat 16319160, Int.negSucc 7865983, Int.negSucc 9387760, Int.negSucc 2203040,
    Int.ofNat 5811476, Int.ofNat 3354906, Int.negSucc 4378078, Int.negSucc 910865, Int.ofNat 2791120, Int.negSucc 626862, Int.negSucc 1076237, Int.ofNat 759059,
    Int.ofNat 105204, Int.negSucc 358210, Int.ofNat 142562, Int.ofNat 55788, Int.negSucc 82195, Int.ofNat 30128, Int.ofNat 7793, Int.negSucc 14458,
    Int.ofNat 7628, Int.negSucc 1406, Int.negSucc 973, Int.ofNat 1092, Int.negSucc 630, Int.ofNat 267, Int.negSucc 91, Int.ofNat 26
],
  [
    Int.ofNat 61458830150, Int.negSucc 116451752791, Int.ofNat 101713745535, Int.negSucc 89361597708, Int.ofNat 88181605601, Int.negSucc 98551698415, Int.ofNat 111546789746, Int.negSucc 114515652333,
    Int.ofNat 98994448070, Int.negSucc 65966264122, Int.ofNat 25118302243, Int.ofNat 10722836498, Int.negSucc 32262210729, Int.ofNat 37439721615, Int.negSucc 30708512889, Int.ofNat 19299953891,
    Int.negSucc 9176730863, Int.ofNat 3046886701, Int.negSucc 583787347, Int.ofNat 142914529, Int.negSucc 196596090, Int.ofNat 90311690, Int.ofNat 171929486, Int.negSucc 350743137,
    Int.ofNat 302541634, Int.negSucc 105884937, Int.negSucc 112266024, Int.ofNat 194583184, Int.negSucc 129767054, Int.negSucc 16327184, Int.ofNat 134866587, Int.negSucc 120421686,
    Int.ofNat 17671053, Int.ofNat 106079422, Int.negSucc 141849822, Int.ofNat 57372038, Int.ofNat 51142117, Int.negSucc 120865056, Int.ofNat 87552636, Int.ofNat 14124615,
    Int.negSucc 72743003, Int.ofNat 74466553, Int.negSucc 18212209, Int.negSucc 51773957, Int.ofNat 49481081, Int.negSucc 8759052, Int.negSucc 17747288, Int.ofNat 38200670,
    Int.negSucc 14597891, Int.negSucc 34666273, Int.ofNat 19721497, Int.ofNat 21038307, Int.negSucc 7801617, Int.negSucc 12258708, Int.negSucc 3646513, Int.ofNat 8091776,
    Int.ofNat 4602768, Int.negSucc 6372790, Int.negSucc 1146858, Int.ofNat 4084789, Int.negSucc 989531, Int.negSucc 1588771, Int.ofNat 1144195, Int.ofNat 165550,
    Int.negSucc 546548, Int.ofNat 207445, Int.ofNat 94461, Int.negSucc 125034, Int.ofNat 39964, Int.ofNat 15900, Int.negSucc 21908, Int.ofNat 9596,
    Int.negSucc 554, Int.negSucc 1985, Int.ofNat 1490, Int.negSucc 621, Int.ofNat 152, Int.negSucc 2, Int.negSucc 19, Int.ofNat 11
],
  [
    Int.negSucc 9410846649, Int.ofNat 16383879700, Int.negSucc 10710497860, Int.ofNat 5364969875, Int.negSucc 2758050625, Int.ofNat 2024359134, Int.ofNat 505175479, Int.negSucc 8368115789,
    Int.ofNat 21990594676, Int.negSucc 37713547834, Int.ofNat 49776424445, Int.negSucc 53547572757, Int.ofNat 48092561921, Int.negSucc 36219779053, Int.ofNat 22648805272, Int.negSucc 11391756101,
    Int.ofNat 4300487828, Int.negSucc 1001265398, Int.ofNat 17208687, Int.ofNat 83121322, Int.negSucc 94367781, Int.ofNat 164388866, Int.negSucc 219402087, Int.ofNat 152727236,
    Int.negSucc 28476642, Int.negSucc 77619239, Int.ofNat 94552103, Int.negSucc 23927871, Int.negSucc 46064013, Int.ofNat 75639924, Int.negSucc 12831653, Int.negSucc 76010864,
    Int.ofNat 119195782, Int.negSucc 87141760, Int.negSucc 25229767, Int.ofNat 106803594, Int.negSucc 112116042, Int.ofNat 44140511, Int.ofNat 59171665, Int.negSucc 89404972,
    Int.ofNat 50599515, Int.ofNat 11017350, Int.negSucc 64340075, Int.ofNat 44199672, Int.ofNat 12029962, Int.negSucc 31355518, Int.ofNat 30289580, Int.negSucc 5068087,
    Int.negSucc 34692124, Int.ofNat 19601477, Int.ofNat 21397913, Int.negSucc 7473453, Int.negSucc 12789555, Int.negSucc 5910263, Int.ofNat 9813666, Int.ofNat 6598661,
    Int.negSucc 8700415, Int.negSucc 1657154, Int.ofNat 5814877, Int.negSucc 1420123, Int.negSucc 2331758, Int.ofNat 1674912, Int.ofNat 279810, Int.negSucc 829980,
    Int.ofNat 289758, Int.ofNat 168409, Int.negSucc 193338, Int.ofNat 48156, Int.ofNat 35868, Int.negSucc 36301, Int.ofNat 11685, Int.ofNat 2777,
    Int.negSucc 4916, Int.ofNat 2590, Int.negSucc 604, Int.negSucc 162, Int.ofNat 246, Int.negSucc 149, Int.ofNat 65, Int.negSucc 22
],
  [
    Int.negSucc 24529448740, Int.ofNat 47962226196, Int.negSucc 45415638439, Int.ofNat 43298183066, Int.negSucc 43455900914, Int.ofNat 46605062817, Int.negSucc 51629283414, Int.ofNat 55979378975,
    Int.negSucc 56772993091, Int.ofNat 52274198275, Int.negSucc 42731520180, Int.ofNat 30296935175, Int.negSucc 17960870009, Int.ofNat 8227005359, Int.negSucc 2216928182, Int.negSucc 440860779,
    Int.ofNat 955069796, Int.negSucc 635573954, Int.ofNat 271991181, Int.negSucc 140737571, Int.ofNat 134675772, Int.negSucc 127328874, Int.ofNat 57837231, Int.ofNat 36843613,
    Int.negSucc 87047338, Int.ofNat 91509857, Int.negSucc 46901312, Int.ofNat 19265187, Int.negSucc 15791625, Int.ofNat 35854051, Int.negSucc 55338865, Int.ofNat 22808262,
    Int.ofNat 32166790, Int.negSucc 94782086, Int.ofNat 106477172, Int.negSucc 42484051, Int.negSucc 37841604, Int.ofNat 101569845, Int.negSucc 89958009, Int.ofNat 12338743,
    Int.ofNat 49096047, Int.negSucc 74599691, Int.ofNat 41893606, Int.ofNat 24963807, Int.negSucc 43475637, Int.ofNat 25440581, Int.negSucc 3255794, Int.negSucc 29724479,
    Int.ofNat 22679083, Int.ofNat 17408731, Int.negSucc 7921559, Int.negSucc 9972021, Int.negSucc 8696966, Int.ofNat 10251701, Int.ofNat 9457853, Int.negSucc 11182871,
    Int.negSucc 2490505, Int.ofNat 8013474, Int.negSucc 2005980, Int.negSucc 3295184, Int.ofNat 2438199, Int.ofNat 385157, Int.negSucc 1226690, Int.ofNat 436833,
    Int.ofNat 257073, Int.negSucc 296212, Int.ofNat 69993, Int.ofNat 60628, Int.negSucc 58343, Int.ofNat 17020, Int.ofNat 6337, Int.negSucc 8925,
    Int.ofNat 4375, Int.negSucc 811, Int.negSucc 459, Int.ofNat 521, Int.negSucc 296, Int.ofNat 124, Int.negSucc 42, Int.ofNat 12
],
  [
    Int.ofNat 20499248761, Int.negSucc 39202697166, Int.ofNat 34987590469, Int.negSucc 31067071290, Int.ofNat 29729161875, Int.negSucc 31217257529, Int.ofNat 33437179349, Int.negSucc 33324868572,
    Int.ofNat 28749477800, Int.negSucc 19895439679, Int.ofNat 9076145789, Int.ofNat 525929722, Int.negSucc 6582058639, Int.ofNat 8477500161, Int.negSucc 7272745573, Int.ofNat 4714522875,
    Int.negSucc 2327618556, Int.ofNat 820169425, Int.negSucc 177947111, Int.ofNat 30679849, Int.negSucc 15299180, Int.negSucc 12827703, Int.ofNat 80057371, Int.negSucc 112932815,
    Int.ofNat 110912324, Int.negSucc 73616807, Int.ofNat 35676572, Int.negSucc 19437357, Int.ofNat 1091484, Int.ofNat 10096043, Int.negSucc 46646969, Int.ofNat 78098917,
    Int.negSucc 81334570, Int.ofNat 52033515, Int.ofNat 23524908, Int.negSucc 78830046, Int.ofNat 90340458, Int.negSucc 51446247, Int.negSucc 27707599, Int.ofNat 67330130,
    Int.negSucc 58478408, Int.ofNat 17806388, Int.ofNat 39390188, Int.negSucc 46268950, Int.ofNat 14324203, Int.ofNat 7987936, Int.negSucc 28588296, Int.ofNat 22163039,
    Int.ofNat 12996038, Int.negSucc 11340076, Int.negSucc 3711651, Int.negSucc 10494322, Int.ofNat 8081918, Int.ofNat 13021759, Int.negSucc 12952055, Int.negSucc 4000480,
    Int.ofNat 10460536, Int.negSucc 2511120, Int.negSucc 4508895, Int.ofNat 3377572, Int.ofNat 515250, Int.negSucc 1740329, Int.ofNat 643699, Int.ofNat 363780,
    Int.negSucc 433945, Int.ofNat 104628, Int.ofNat 90009, Int.negSucc 86643, Int.ofNat 24297, Int.ofNat 10419, Int.negSucc 13494, Int.ofNat 6177,
    Int.negSucc 840, Int.negSucc 854, Int.ofNat 784, Int.negSucc 390, Int.ofNat 138, Int.negSucc 35, Int.ofNat 5, Int.ofNat 0
],
  [
    Int.negSucc 4557691279, Int.ofNat 8031039254, Int.negSucc 5513875792, Int.ofNat 3163095212, Int.negSucc 2281167757, Int.ofNat 2841929920, Int.negSucc 3552204847, Int.ofNat 2755414523,
    Int.ofNat 317149175, Int.negSucc 5006424719, Int.ofNat 9578318908, Int.negSucc 12289774378, Int.ofNat 12319956167, Int.negSucc 10072708871, Int.ofNat 6760784775, Int.negSucc 3638036801,
    Int.ofNat 1466444596, Int.negSucc 331605018, Int.negSucc 62945495, Int.ofNat 129734662, Int.negSucc 110398981, Int.ofNat 103690698, Int.negSucc 93872778, Int.ofNat 59056549,
    Int.negSucc 10632550, Int.negSucc 45098911, Int.ofNat 72239780, Int.negSucc 84216766, Int.ofNat 74593513, Int.negSucc 54648293, Int.ofNat 32241870, Int.ofNat 9294061,
    Int.negSucc 46457533, Int.ofNat 80410049, Int.negSucc 83675583, Int.ofNat 40390503, Int.ofNat 17073476, Int.negSucc 73192931, Int.ofNat 83205513, Int.negSucc 37532688,
    Int.negSucc 15903567, Int.ofNat 59027683, Int.negSucc 57023365, Int.ofNat 10218379, Int.ofNat 22348904, Int.negSucc 33257710, Int.ofNat 27598289, Int.ofNat 8162344,
    Int.negSucc 20220695, Int.ofNat 4323811, Int.negSucc 9650052, Int.ofNat 2643306, Int.ofNat 16752226, Int.negSucc 13087632, Int.negSucc 6500533, Int.ofNat 12862185,
    Int.negSucc 2617784, Int.negSucc 6043385, Int.ofNat 4419681, Int.ofNat 751613, Int.negSucc 2409812, Int.ofNat 902906, Int.ofNat 518995, Int.negSucc 627659,
    Int.ofNat 151212, Int.ofNat 135761, Int.negSucc 129303, Int.ofNat 34025, Int.ofNat 18092, Int.negSucc 21099, Int.ofNat 8734, Int.negSucc 409,
    Int.negSucc 1791, Int.ofNat 1301, Int.negSucc 520, Int.ofNat 111, Int.ofNat 12, Int.negSucc 24, Int.ofNat 13, Int.negSucc 5
],
  [
    Int.negSucc 5622785947, Int.ofNat 11437431180, Int.negSucc 11838275765, Int.ofNat 12101795273, Int.negSucc 12008843151, Int.ofNat 11700299489, Int.negSucc 11541809620, Int.ofNat 11819887314,
    Int.negSucc 12406211571, Int.ofNat 12799072602, Int.negSucc 12376662458, Int.ofNat 10845607430, Int.negSucc 8381717115, Int.ofNat 5583742639, Int.negSucc 3087067996, Int.ofNat 1322058700,
    Int.negSucc 340026189, Int.negSucc 48973391, Int.ofNat 125283934, Int.negSucc 98151119, Int.ofNat 55213585, Int.negSucc 24081767, Int.negSucc 18899770, Int.ofNat 56001633,
    Int.negSucc 91045379, Int.ofNat 100777932, Int.negSucc 86164715, Int.ofNat 57157892, Int.negSucc 11492771, Int.negSucc 24122347, Int.ofNat 59748856, Int.negSucc 75743796,
    Int.ofNat 68253032, Int.negSucc 43235475, Int.negSucc 9193182, Int.ofNat 50714146, Int.negSucc 70476465, Int.ofNat 56956433, Int.negSucc 4860244, Int.negSucc 36125948,
    Int.ofNat 53900472, Int.negSucc 39985966, Int.negSucc 5636226, Int.ofNat 31127041, Int.negSucc 30389588, Int.ofNat 18301757, Int.ofNat 12851363, Int.negSucc 24786317,
    Int.ofNat 9898135, Int.negSucc 4861476, Int.negSucc 5233167, Int.ofNat 19305483, Int.negSucc 10825815, Int.negSucc 9818409, Int.ofNat 14621064, Int.negSucc 2033607,
    Int.negSucc 7777188, Int.ofNat 5382603, Int.ofNat 1134949, Int.negSucc 3199476, Int.ofNat 1191532, Int.ofNat 726213, Int.negSucc 879280, Int.ofNat 211227,
    Int.ofNat 200610, Int.negSucc 190542, Int.ofNat 47864, Int.ofNat 30421, Int.negSucc 33385, Int.ofNat 12868, Int.ofNat 479, Int.negSucc 3566,
    Int.ofNat 2303, Int.negSucc 785, Int.ofNat 61, Int.ofNat 111, Int.negSucc 89, Int.ofNat 44, Int.negSucc 16, Int.ofNat 5
]
]

private def st_LHA_ccc3_p7 : List (List Int) := [
  [
    Int.ofNat 6536592670, Int.negSucc 12673887001, Int.ofNat 11722423875, Int.negSucc 10765039521, Int.ofNat 10323062910, Int.negSucc 10514896852, Int.ofNat 10992677989, Int.negSucc 11106454226,
    Int.ofNat 10311092066, Int.negSucc 8451927187, Int.ofNat 5870771512, Int.negSucc 3197205939, Int.ofNat 1046060017, Int.ofNat 253509491, Int.negSucc 732171701, Int.ofNat 662445044,
    Int.negSucc 383467498, Int.ofNat 121766537, Int.ofNat 23763065, Int.negSucc 80322248, Int.ofNat 88316540, Int.negSucc 89546165, Int.ofNat 85073272, Int.negSucc 68094982,
    Int.ofNat 37562382, Int.ofNat 8284359, Int.negSucc 47200199, Int.ofNat 77246498, Int.negSucc 83375980, Int.ofNat 68671969, Int.negSucc 39851287, Int.negSucc 3023651,
    Int.ofNat 39470560, Int.negSucc 67730848, Int.ofNat 71759472, Int.negSucc 44949296, Int.ofNat 3251488, Int.ofNat 44279182, Int.negSucc 66612491, Int.ofNat 50580936,
    Int.negSucc 13667336, Int.negSucc 31372536, Int.ofNat 51275476, Int.negSucc 33925217, Int.ofNat 4825303, Int.ofNat 23175062, Int.negSucc 34478483, Int.ofNat 14135955,
    Int.ofNat 5804867, Int.negSucc 13418567, Int.ofNat 19132667, Int.negSucc 5917066, Int.negSucc 13360996, Int.ofNat 15027591, Int.negSucc 519247, Int.negSucc 9467288,
    Int.ofNat 5979243, Int.ofNat 1713407, Int.negSucc 4008222, Int.ofNat 1440080, Int.ofNat 980045, Int.negSucc 1161582, Int.ofNat 274398, Int.ofNat 279751,
    Int.negSucc 264336, Int.ofNat 64340, Int.ofNat 45988, Int.negSucc 48798, Int.ofNat 17961, Int.ofNat 1724, Int.negSucc 5856, Int.ofNat 3551,
    Int.negSucc 1082, Int.negSucc 23, Int.ofNat 240, Int.negSucc 167, Int.ofNat 77, Int.negSucc 28, Int.ofNat 8, Int.negSucc 2
],
  [
    Int.negSucc 2430322859, Int.ofNat 4576593042, Int.negSucc 3908875469, Int.ofNat 3265431774, Int.negSucc 2981073933, Int.ofNat 3057259214, Int.negSucc 3166007250, Int.ofNat 2868797974,
    Int.negSucc 1941951659, Int.ofNat 520966986, Int.ofNat 952014795, Int.negSucc 2009087535, Int.ofNat 2376249249, Int.negSucc 2107933951, Int.ofNat 1468923450, Int.negSucc 790104748,
    Int.ofNat 281739183, Int.negSucc 9844838, Int.negSucc 82480845, Int.ofNat 83258462, Int.negSucc 54455035, Int.ofNat 27369572, Int.ofNat 4116197, Int.negSucc 32878451,
    Int.ofNat 63238690, Int.negSucc 79571400, Int.ofNat 77881940, Int.negSucc 58562210, Int.ofNat 21709449, Int.ofNat 14095727, Int.negSucc 47997577, Int.ofNat 64238857,
    Int.negSucc 60597282, Int.ofNat 40594375, Int.negSucc 2095830, Int.negSucc 32343563, Int.ofNat 54726092, Int.negSucc 53298531, Int.ofNat 22156634, Int.ofNat 13162790,
    Int.negSucc 40886648, Int.ofNat 44392273, Int.negSucc 17715752, Int.negSucc 10974007, Int.ofNat 29027449, Int.negSucc 29859435, Int.ofNat 6234465, Int.ofNat 14101897,
    Int.negSucc 18645281, Int.ofNat 15368373, Int.ofNat 890136, Int.negSucc 16190556, Int.ofNat 13628821, Int.ofNat 1888667, Int.negSucc 10825145, Int.ofNat 5977734,
    Int.ofNat 2508592, Int.negSucc 4737560, Int.ofNat 1578076, Int.ofNat 1283079, Int.negSucc 1451180, Int.ofNat 326927, Int.ofNat 373896, Int.negSucc 347067,
    Int.ofNat 80933, Int.ofNat 65347, Int.negSucc 66775, Int.ofNat 23291, Int.ofNat 3683, Int.negSucc 8625, Int.ofNat 4836, Int.negSucc 1237,
    Int.negSucc 221, Int.ofNat 404, Int.negSucc 236, Int.ofNat 91, Int.negSucc 25, Int.ofNat 4, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 378163584, Int.ofNat 782404360, Int.negSucc 852691037, Int.ofNat 934139862, Int.negSucc 1025118918, Int.ofNat 1144083426, Int.negSucc 1331382090, Int.ofNat 1581101335,
    Int.negSucc 1837301585, Int.ofNat 1989360491, Int.negSucc 1948252826, Int.ofNat 1684916692, Int.negSucc 1263587336, Int.ofNat 799397839, Int.negSucc 406493305, Int.ofNat 149533493,
    Int.negSucc 26190611, Int.negSucc 625812, Int.negSucc 13662126, Int.ofNat 40112375, Int.negSucc 57371837, Int.ofNat 68345383, Int.negSucc 69249170, Int.ofNat 60997146,
    Int.negSucc 43074271, Int.ofNat 13592799, Int.ofNat 16788021, Int.negSucc 46459485, Int.ofNat 61886695, Int.negSucc 61993788, Int.ofNat 46018433, Int.negSucc 15497475,
    Int.negSucc 15758808, Int.ofNat 43984039, Int.negSucc 55220991, Int.ofNat 45394984, Int.negSucc 20069259, Int.negSucc 15992960, Int.ofNat 41246863, Int.negSucc 45383004,
    Int.ofNat 28468830, Int.ofNat 4492552, Int.negSucc 29658472, Int.ofNat 34231819, Int.negSucc 20856556, Int.negSucc 4942055, Int.ofNat 23071419, Int.negSucc 21104361,
    Int.ofNat 8018115, Int.ofNat 7978089, Int.negSucc 17210089, Int.ofNat 10333575, Int.ofNat 4805731, Int.negSucc 11486111, Int.ofNat 5231776, Int.ofNat 3457755,
    Int.negSucc 5259711, Int.ofNat 1545889, Int.ofNat 1617215, Int.negSucc 1715974, Int.ofNat 359481, Int.ofNat 478105, Int.negSucc 435450, Int.ofNat 98524,
    Int.ofNat 87585, Int.negSucc 88010, Int.ofNat 29953, Int.ofNat 5947, Int.negSucc 12104, Int.ofNat 6534, Int.negSucc 1470, Int.negSucc 477,
    Int.ofNat 631, Int.negSucc 334, Int.ofNat 113, Int.negSucc 21, Int.negSucc 1, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0
],
  [
    Int.ofNat 838283562, Int.negSucc 1672239335, Int.ofNat 1659122864, Int.negSucc 1634149797, Int.ofNat 1596640055, Int.negSucc 1542963288, Int.ofNat 1469358103, Int.negSucc 1363532295,
    Int.ofNat 1216830991, Int.negSucc 1022394969, Int.ofNat 795198641, Int.negSucc 558349436, Int.ofNat 350055231, Int.negSucc 192323023, Int.ofNat 99079550, Int.negSucc 56588416,
    Int.ofNat 48831063, Int.negSucc 52348667, Int.ofNat 55590473, Int.negSucc 52474873, Int.ofNat 41560298, Int.negSucc 26818338, Int.ofNat 6108238, Int.ofNat 13823670,
    Int.negSucc 34189475, Int.ofNat 47147061, Int.negSucc 50857601, Int.ofNat 43685106, Int.negSucc 24341434, Int.ofNat 1348048, Int.ofNat 23618691, Int.negSucc 39758570,
    Int.ofNat 43541717, Int.negSucc 34392069, Int.ofNat 11399669, Int.ofNat 13066978, Int.negSucc 32896152, Int.ofNat 38605509, Int.negSucc 24891348, Int.ofNat 2590227,
    Int.ofNat 20886192, Int.negSucc 31905527, Int.ofNat 22699418, Int.negSucc 4101127, Int.negSucc 15121020, Int.ofNat 24122160, Int.negSucc 14415735, Int.negSucc 1303478,
    Int.ofNat 12692287, Int.negSucc 15701769, Int.ofNat 5565488, Int.ofNat 7607920, Int.negSucc 11153312, Int.ofNat 3734463, Int.ofNat 4445563, Int.negSucc 5454258,
    Int.ofNat 1289857, Int.ofNat 1963504, Int.negSucc 1914859, Int.ofNat 352174, Int.ofNat 588717, Int.negSucc 520244, Int.ofNat 113046, Int.ofNat 112256,
    Int.negSucc 111227, Int.ofNat 37423, Int.ofNat 8504, Int.negSucc 16202, Int.ofNat 8616, Int.negSucc 1789, Int.negSucc 788, Int.ofNat 922,
    Int.negSucc 466, Int.ofNat 143, Int.negSucc 17, Int.negSucc 10, Int.ofNat 9, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0
],
  [
    Int.negSucc 461623264, Int.ofNat 915879483, Int.negSucc 889703596, Int.ofNat 849173384, Int.negSucc 790767636, Int.ofNat 719630483, Int.negSucc 633249724, Int.ofNat 538246517,
    Int.negSucc 435237612, Int.ofNat 334551785, Int.negSucc 241115394, Int.ofNat 165291773, Int.negSucc 109122973, Int.ofNat 73443276, Int.negSucc 52663812, Int.ofNat 39386168,
    Int.negSucc 28915308, Int.ofNat 15372018, Int.negSucc 1479683, Int.negSucc 15324125, Int.ofNat 28866654, Int.negSucc 40821836, Int.ofNat 46252627, Int.negSucc 45278478,
    Int.ofNat 37164326, Int.negSucc 20829139, Int.ofNat 1987519, Int.ofNat 19437997, Int.negSucc 34504447, Int.ofNat 41901883, Int.negSucc 38202539, Int.ofNat 22728669,
    Int.negSucc 2706142, Int.negSucc 19688005, Int.ofNat 33562920, Int.negSucc 35055403, Int.ofNat 24337704, Int.negSucc 2150371, Int.negSucc 18038631, Int.ofNat 29568291,
    Int.negSucc 27036515, Int.ofNat 9474129, Int.ofNat 9597720, Int.negSucc 21673979, Int.ofNat 21368398, Int.negSucc 6677095, Int.negSucc 8431382, Int.ofNat 15467215,
    Int.negSucc 12472339, Int.ofNat 243968, Int.ofNat 9555432, Int.negSucc 9686181, Int.ofNat 1673233, Int.ofNat 5283723, Int.negSucc 5232256, Int.ofNat 801270,
    Int.ofNat 2287032, Int.negSucc 2008810, Int.ofNat 288884, Int.ofNat 700090, Int.negSucc 590752, Int.ofNat 119552, Int.ofNat 138863, Int.negSucc 134635,
    Int.ofNat 44803, Int.ofNat 11412, Int.negSucc 20751, Int.ofNat 10987, Int.negSucc 2176, Int.negSucc 1147, Int.ofNat 1272, Int.negSucc 630,
    Int.ofNat 183, Int.negSucc 11, Int.negSucc 21, Int.ofNat 16, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 161146960, Int.negSucc 318089622, Int.ofNat 304777437, Int.negSucc 284030549, Int.ofNat 255921840, Int.negSucc 223243971, Int.ofNat 186568052, Int.negSucc 149784841,
    Int.ofNat 113462513, Int.negSucc 81953001, Int.ofNat 54528729, Int.negSucc 34352612, Int.ofNat 18128693, Int.negSucc 7218335, Int.negSucc 2774386, Int.ofNat 10527849,
    Int.negSucc 18545468, Int.ofNat 24833674, Int.negSucc 29327030, Int.ofNat 31150455, Int.negSucc 28689456, Int.ofNat 23526383, Int.negSucc 13600477, Int.ofNat 2668880,
    Int.ofNat 10067994, Int.negSucc 20421824, Int.ofNat 26837866, Int.negSucc 27965402, Int.ofNat 21425805, Int.negSucc 10905605, Int.negSucc 3657108, Int.ofNat 16240180,
    Int.negSucc 23591547, Int.ofNat 24009882, Int.negSucc 14821291, Int.ofNat 1714211, Int.ofNat 12236259, Int.negSucc 21030975, Int.ofNat 19063780, Int.negSucc 9963013,
    Int.negSucc 4170572, Int.ofNat 15457116, Int.negSucc 16457629, Int.ofNat 9785941, Int.ofNat 2076814, Int.negSucc 12349901, Int.ofNat 12110032, Int.negSucc 5424344,
    Int.negSucc 3459304, Int.ofNat 10052653, Int.negSucc 7199337, Int.negSucc 591462, Int.ofNat 5755816, Int.negSucc 4565630, Int.ofNat 128799, Int.ofNat 2537957,
    Int.negSucc 1968558, Int.ofNat 163117, Int.ofNat 803611, Int.negSucc 636292, Int.ofNat 113374, Int.ofNat 166634, Int.negSucc 156078, Int.ofNat 50938,
    Int.ofNat 14782, Int.negSucc 25523, Int.ofNat 13486, Int.negSucc 2587, Int.negSucc 1548, Int.ofNat 1673, Int.negSucc 823, Int.ofNat 232,
    Int.negSucc 6, Int.negSucc 35, Int.ofNat 24, Int.negSucc 11, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 32319192, Int.ofNat 62432854, Int.negSucc 58298210, Int.ofNat 50247238, Int.negSucc 41200979, Int.ofNat 29575850, Int.negSucc 18493104, Int.ofNat 6574811,
    Int.ofNat 3298829, Int.negSucc 12525329, Int.ofNat 19007399, Int.negSucc 24142564, Int.ofNat 26880193, Int.negSucc 28036052, Int.ofNat 27475896, Int.negSucc 24786963,
    Int.ofNat 20841034, Int.negSucc 14176981, Int.ofNat 7015284, Int.ofNat 2308099, Int.negSucc 10562692, Int.ofNat 18723305, Int.negSucc 23917246, Int.ofNat 25857899,
    Int.negSucc 23908412, Int.ofNat 16908166, Int.negSucc 7647530, Int.negSucc 4480582, Int.ofNat 14620937, Int.negSucc 21801401, Int.ofNat 23372250, Int.negSucc 17821967,
    Int.ofNat 8226799, Int.ofNat 4926872, Int.negSucc 15400835, Int.ofNat 20249350, Int.negSucc 18126566, Int.ofNat 7753582, Int.ofNat 4252645, Int.negSucc 14248620,
    Int.ofNat 17507207, Int.negSucc 11071995, Int.ofNat 693598, Int.ofNat 9339265, Int.negSucc 13892468, Int.ofNat 8763767, Int.negSucc 220344, Int.negSucc 7153000,
    Int.ofNat 9460580, Int.negSucc 4088302, Int.negSucc 2610390, Int.ofNat 5687666, Int.negSucc 3509312, Int.negSucc 625088, Int.ofNat 2660433, Int.negSucc 1782235,
    Int.negSucc 17918, Int.ofNat 887573, Int.negSucc 647934, Int.ofNat 91419, Int.ofNat 194267, Int.negSucc 173266, Int.ofNat 54599, Int.ofNat 18731,
    Int.negSucc 30237, Int.ofNat 15900, Int.negSucc 2956, Int.negSucc 1986, Int.ofNat 2106, Int.negSucc 1036, Int.ofNat 287, Int.negSucc 0,
    Int.negSucc 51, Int.ofNat 35, Int.negSucc 16, Int.ofNat 5, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2618403, Int.ofNat 5820316, Int.negSucc 6672915, Int.ofNat 8541855, Int.negSucc 10298196, Int.ofNat 12694099, Int.negSucc 14370870, Int.ofNat 16273191,
    Int.negSucc 16872123, Int.ofNat 17438587, Int.negSucc 16349684, Int.ofNat 15175998, Int.negSucc 12290538, Int.ofNat 9357330, Int.negSucc 4970593, Int.ofNat 622473,
    Int.ofNat 4424734, Int.negSucc 9130302, Int.ofNat 13148259, Int.negSucc 16245821, Int.ofNat 17041214, Int.negSucc 16397283, Int.ofNat 12653080, Int.negSucc 7643566,
    Int.ofNat 705538, Int.ofNat 6163086, Int.negSucc 11769787, Int.ofNat 15345630, Int.negSucc 14670676, Int.ofNat 11210341, Int.negSucc 4166337, Int.negSucc 3645089,
    Int.ofNat 10060163, Int.negSucc 13753197, Int.ofNat 11891218, Int.negSucc 6529889, Int.negSucc 1355903, Int.ofNat 8746456, Int.negSucc 11292857, Int.ofNat 9592024,
    Int.negSucc 3112163, Int.negSucc 4697325, Int.ofNat 8692607, Int.negSucc 8562401, Int.ofNat 3566195, Int.ofNat 3647658, Int.negSucc 6712848, Int.ofNat 5946011,
    Int.negSucc 1684627, Int.negSucc 3972742, Int.ofNat 5016986, Int.negSucc 2204357, Int.negSucc 1325278, Int.ofNat 2607997, Int.negSucc 1461034, Int.negSucc 232632,
    Int.ofNat 938494, Int.negSucc 620284, Int.ofNat 53290, Int.ofNat 219747, Int.negSucc 184042, Int.ofNat 54728, Int.ofNat 23308, Int.negSucc 34572,
    Int.ofNat 17986, Int.negSucc 3201, Int.negSucc 2455, Int.ofNat 2552, Int.negSucc 1258, Int.ofNat 346, Int.ofNat 6, Int.negSucc 68,
    Int.ofNat 47, Int.negSucc 21, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_ccc3_p8 : List (List Int) := [
  [
    Int.ofNat 286087, Int.negSucc 169760, Int.ofNat 250432, Int.ofNat 501426, Int.negSucc 836600, Int.ofNat 2049771, Int.negSucc 2928607, Int.ofNat 4655425,
    Int.negSucc 6080066, Int.ofNat 8148691, Int.negSucc 9863720, Int.ofNat 11795302, Int.negSucc 13260975, Int.ofNat 14319023, Int.negSucc 14797417, Int.ofNat 14169308,
    Int.negSucc 12937221, Int.ofNat 10102261, Int.negSucc 6879533, Int.ofNat 2189901, Int.ofNat 2286379, Int.negSucc 7134183, Int.ofNat 10863247, Int.negSucc 13152955,
    Int.ofNat 13621879, Int.negSucc 11263073, Int.ofNat 7403098, Int.negSucc 1318532, Int.negSucc 4531628, Int.ofNat 9629378, Int.negSucc 12372964, Int.ofNat 11365326,
    Int.negSucc 7771533, Int.ofNat 1198483, Int.ofNat 5218591, Int.negSucc 9717259, Int.ofNat 11017772, Int.negSucc 7359777, Int.ofNat 1557716, Int.ofNat 4914900,
    Int.negSucc 9088950, Int.ofNat 8147486, Int.negSucc 3980244, Int.negSucc 2021666, Int.ofNat 6755419, Int.negSucc 6457222, Int.ofNat 3230044, Int.ofNat 1460224,
    Int.negSucc 4859797, Int.ofNat 3831788, Int.negSucc 854595, Int.negSucc 1838173, Int.ofNat 2360460, Int.negSucc 1040568, Int.negSucc 448489, Int.ofNat 943884,
    Int.negSucc 552964, Int.ofNat 1851, Int.ofNat 240400, Int.negSucc 186696, Int.ofNat 50672, Int.ofNat 28417, Int.negSucc 38195, Int.ofNat 19502,
    Int.negSucc 3240, Int.negSucc 2949, Int.ofNat 2986, Int.negSucc 1471, Int.ofNat 402, Int.ofNat 14, Int.negSucc 87, Int.ofNat 59,
    Int.negSucc 27, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4159469, Int.negSucc 8601503, Int.ofNat 8603617, Int.negSucc 9172517, Int.ofNat 9409042, Int.negSucc 10204118, Int.ofNat 10552710, Int.negSucc 11409548,
    Int.ofNat 11640495, Int.negSucc 12254942, Int.ofNat 12028487, Int.negSucc 11976229, Int.ofNat 10915140, Int.negSucc 9767923, Int.ofNat 7629703, Int.negSucc 5190737,
    Int.ofNat 2128068, Int.ofNat 1248701, Int.negSucc 4446229, Int.ofNat 7637049, Int.negSucc 9584002, Int.ofNat 10927380, Int.negSucc 10269092, Int.ofNat 8520493,
    Int.negSucc 5103225, Int.ofNat 807010, Int.ofNat 3415821, Int.negSucc 7366503, Int.ofNat 9075842, Int.negSucc 9166125, Int.ofNat 6546932, Int.negSucc 2280592,
    Int.negSucc 2268065, Int.ofNat 6522344, Int.negSucc 7908223, Int.ofNat 6936232, Int.negSucc 3446634, Int.negSucc 1600419, Int.ofNat 5049283, Int.negSucc 6762353,
    Int.ofNat 5121067, Int.negSucc 891632, Int.negSucc 2742205, Int.ofNat 5200925, Int.negSucc 4604508, Int.ofNat 857862, Int.ofNat 1987597, Int.negSucc 3728416,
    Int.ofNat 3035837, Int.ofNat 320695, Int.negSucc 2068738, Int.ofNat 1935607, Int.negSucc 576302, Int.negSucc 629046, Int.ofNat 895808, Int.negSucc 451380,
    Int.negSucc 56961, Int.ofNat 253236, Int.negSucc 180267, Int.ofNat 42368, Int.ofNat 33776, Int.negSucc 40779, Int.ofNat 20244, Int.negSucc 3008,
    Int.negSucc 3457, Int.ofNat 3378, Int.negSucc 1658, Int.ofNat 449, Int.ofNat 24, Int.negSucc 107, Int.ofNat 73, Int.negSucc 34,
    Int.ofNat 12, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 1535585, Int.ofNat 2884664, Int.negSucc 2867084, Int.ofNat 2477855, Int.negSucc 2239401, Int.ofNat 1638300, Int.negSucc 1153808, Int.ofNat 339022,
    Int.ofNat 401742, Int.negSucc 1390307, Int.ofNat 2339952, Int.negSucc 3373858, Int.ofNat 4374742, Int.negSucc 5200023, Int.ofNat 5952453, Int.negSucc 6205795,
    Int.ofNat 6309238, Int.negSucc 5640596, Int.ofNat 4763271, Int.negSucc 3087325, Int.ofNat 1263041, Int.ofNat 950551, Int.negSucc 3050449, Int.ofNat 4713201,
    Int.negSucc 5862958, Int.ofNat 5762884, Int.negSucc 4917124, Int.ofNat 2777884, Int.negSucc 221960, Int.negSucc 2466779, Int.ofNat 4670043, Int.negSucc 5392093,
    Int.ofNat 4915732, Int.negSucc 2695439, Int.negSucc 220474, Int.ofNat 2944178, Int.negSucc 4820439, Int.ofNat 4509364, Int.negSucc 2699994, Int.negSucc 211896,
    Int.ofNat 3061454, Int.negSucc 4058630, Int.ofNat 3333561, Int.negSucc 1010209, Int.negSucc 1841067, Int.ofNat 3052310, Int.negSucc 2701673, Int.ofNat 920921,
    Int.ofNat 1287281, Int.negSucc 1987881, Int.ofNat 1390082, Int.negSucc 133091, Int.negSucc 742794, Int.ofNat 794057, Int.negSucc 326395, Int.negSucc 115141,
    Int.ofNat 255559, Int.negSucc 164784, Int.ofNat 30419, Int.ofNat 38914, Int.negSucc 42041, Int.ofNat 20076, Int.negSucc 2475, Int.negSucc 3958,
    Int.ofNat 3703, Int.negSucc 1803, Int.ofNat 481, Int.ofNat 37, Int.negSucc 126, Int.ofNat 86, Int.negSucc 40, Int.ofNat 15,
    Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1677306, Int.ofNat 3604968, Int.negSucc 3623432, Int.ofNat 4140942, Int.negSucc 4397938, Int.ofNat 5141772, Int.negSucc 5565516, Int.ofNat 6432919,
    Int.negSucc 6889292, Int.ofNat 7686936, Int.negSucc 7962309, Int.ofNat 8395073, Int.negSucc 8210608, Int.ofNat 7926161, Int.negSucc 7018938, Int.ofNat 5747636,
    Int.negSucc 4037328, Int.ofNat 1827716, Int.ofNat 375718, Int.negSucc 2926563, Int.ofNat 4826191, Int.negSucc 6580766, Int.ofNat 7134114, Int.negSucc 6920131,
    Int.ofNat 5524249, Int.negSucc 3105339, Int.ofNat 395293, Int.ofNat 2766125, Int.negSucc 4851371, Int.ofNat 6168745, Int.negSucc 5751646, Int.ofNat 3798390,
    Int.negSucc 1143910, Int.negSucc 2205141, Int.ofNat 4296749, Int.negSucc 5122622, Int.ofNat 4193808, Int.negSucc 1379997, Int.negSucc 1254840, Int.ofNat 3640835,
    Int.negSucc 4203638, Int.ofNat 2515610, Int.negSucc 351717, Int.negSucc 2148823, Int.ofNat 3316228, Int.negSucc 1979522, Int.ofNat 476384, Int.ofNat 1379868,
    Int.negSucc 2218364, Int.ofNat 807697, Int.ofNat 228887, Int.negSucc 771208, Int.ofNat 647658, Int.negSucc 192766, Int.negSucc 164221, Int.ofNat 245667,
    Int.negSucc 141386, Int.ofNat 16038, Int.ofNat 43234, Int.negSucc 41785, Int.ofNat 18960, Int.negSucc 1652, Int.negSucc 4426, Int.ofNat 3935,
    Int.negSucc 1892, Int.ofNat 493, Int.ofNat 54, Int.negSucc 145, Int.ofNat 98, Int.negSucc 46, Int.ofNat 17, Int.negSucc 5,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1337581, Int.negSucc 2679090, Int.ofNat 2684291, Int.negSucc 2697403, Int.ofNat 2691527, Int.negSucc 2693643, Int.ofNat 2636704, Int.negSucc 2588101,
    Int.ofNat 2423969, Int.negSucc 2270704, Int.ofNat 1939992, Int.negSucc 1630279, Int.ofNat 1099076, Int.negSucc 616018, Int.negSucc 78908, Int.ofNat 672207,
    Int.negSucc 1378276, Int.ofNat 1905494, Int.negSucc 2351867, Int.ofNat 2550117, Int.negSucc 2445322, Int.ofNat 2098357, Int.negSucc 1345981, Int.ofNat 502584,
    Int.ofNat 572841, Int.negSucc 1455373, Int.ofNat 2131456, Int.negSucc 2372192, Int.ofNat 2019992, Int.negSucc 1300751, Int.ofNat 116911, Int.ofNat 979343,
    Int.negSucc 1833334, Int.ofNat 2142570, Int.negSucc 1650233, Int.ofNat 735763, Int.ofNat 523917, Int.negSucc 1520874, Int.ofNat 1799348, Int.negSucc 1451298,
    Int.ofNat 358033, Int.ofNat 801518, Int.negSucc 1427035, Int.ofNat 1440912, Int.negSucc 608303, Int.negSucc 506299, Int.ofNat 1060971, Int.negSucc 1101543,
    Int.ofNat 445968, Int.ofNat 467799, Int.negSucc 713460, Int.ofNat 473934, Int.negSucc 66534, Int.negSucc 197099, Int.ofNat 223446, Int.negSucc 112247,
    Int.ofNat 859, Int.ofNat 46116, Int.negSucc 39940, Int.ofNat 16960, Int.negSucc 599, Int.negSucc 4824, Int.ofNat 4055, Int.negSucc 1914,
    Int.ofNat 481, Int.ofNat 75, Int.negSucc 162, Int.ofNat 109, Int.negSucc 52, Int.ofNat 20, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 393904, Int.negSucc 934479, Int.ofNat 939274, Int.negSucc 1236498, Int.ofNat 1383729, Int.negSucc 1816449, Int.ofNat 2081507, Int.negSucc 2607050,
    Int.ofNat 2936387, Int.negSucc 3465946, Int.ofNat 3762305, Int.negSucc 4148112, Int.ofNat 4267238, Int.negSucc 4314818, Int.ofNat 4092968, Int.negSucc 3622112,
    Int.ofNat 2951066, Int.negSucc 1915132, Int.ofNat 856471, Int.ofNat 517522, Int.negSucc 1640266, Int.ofNat 2801872, Int.negSucc 3449746, Int.ofNat 3716908,
    Int.negSucc 3418847, Int.ofNat 2456993, Int.negSucc 1252523, Int.negSucc 424896, Int.ofNat 1748395, Int.negSucc 2842824, Int.ofNat 3176015, Int.negSucc 2620560,
    Int.ofNat 1579551, Int.ofNat 142466, Int.negSucc 1527615, Int.ofNat 2460780, Int.negSucc 2606814, Int.ofNat 1561307, Int.negSucc 302044, Int.negSucc 1211313,
    Int.ofNat 2104244, Int.negSucc 1797200, Int.ofNat 1019107, Int.ofNat 342468, Int.negSucc 1441041, Int.ofNat 1293543, Int.negSucc 893298, Int.negSucc 68077,
    Int.ofNat 892322, Int.negSucc 586238, Int.ofNat 295127, Int.ofNat 38046, Int.negSucc 209587, Int.ofNat 190632, Int.negSucc 80294, Int.negSucc 13339,
    Int.ofNat 47055, Int.negSucc 36587, Int.ofNat 14247, Int.ofNat 586, Int.negSucc 5114, Int.ofNat 4049, Int.negSucc 1865, Int.ofNat 444,
    Int.ofNat 98, Int.negSucc 177, Int.ofNat 117, Int.negSucc 56, Int.ofNat 22, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 910931, Int.ofNat 1913694, Int.negSucc 1919777, Int.ofNat 2109164, Int.negSucc 2197240, Int.ofNat 2464921, Int.negSucc 2599518, Int.ofNat 2899429,
    Int.negSucc 3019229, Int.ofNat 3269880, Int.negSucc 3285308, Int.ofNat 3370221, Int.negSucc 3176098, Int.ofNat 2967747, Int.negSucc 2482939, Int.ofNat 1902474,
    Int.negSucc 1138099, Int.ofNat 244334, Int.ofNat 626217, Int.negSucc 1565314, Int.ofNat 2200370, Int.negSucc 2743760, Int.ofNat 2769670, Int.negSucc 2526637,
    Int.ofNat 1819855, Int.negSucc 808624, Int.negSucc 252140, Int.ofNat 1393193, Int.negSucc 2028128, Int.ofNat 2359843, Int.negSucc 1997972, Int.ofNat 1146810,
    Int.negSucc 112920, Int.negSucc 1086045, Int.ofNat 1695220, Int.negSucc 1849927, Int.ofNat 1358052, Int.negSucc 259984, Int.negSucc 626441, Int.ofNat 1406473,
    Int.negSucc 1453248, Int.ofNat 740816, Int.ofNat 3854, Int.negSucc 858084, Int.ofNat 1157662, Int.negSucc 558220, Int.ofNat 94285, Int.ofNat 526089,
    Int.negSucc 744126, Int.ofNat 133524, Int.ofNat 111248, Int.negSucc 201261, Int.ofNat 150633, Int.negSucc 48762, Int.negSucc 24964, Int.ofNat 45772,
    Int.negSucc 31968, Int.ofNat 11071, Int.ofNat 1782, Int.negSucc 5262, Int.ofNat 3915, Int.negSucc 1748, Int.ofNat 385, Int.ofNat 123,
    Int.negSucc 188, Int.ofNat 123, Int.negSucc 59, Int.ofNat 23, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 273875, Int.negSucc 528486, Int.ofNat 530926, Int.negSucc 495174, Int.ofNat 476824, Int.negSucc 421820, Int.ofNat 375851, Int.negSucc 297598,
    Int.ofNat 216864, Int.negSucc 113726, Int.negSucc 4210, Int.ofNat 125989, Int.negSucc 271378, Int.ofNat 391418, Int.negSucc 534664, Int.ofNat 615393,
    Int.negSucc 705423, Int.ofNat 699253, Int.negSucc 677343, Int.ofNat 550738, Int.negSucc 386045, Int.ofNat 157374, Int.ofNat 106301, Int.negSucc 339596,
    Int.ofNat 564636, Int.negSucc 653146, Int.ofNat 669430, Int.negSucc 518247, Int.ofNat 271241, Int.ofNat 32192, Int.negSucc 359134, Int.ofNat 548580,
    Int.negSucc 630525, Int.ofNat 497033, Int.negSucc 214722, Int.negSucc 107897, Int.ofNat 429396, Int.negSucc 542345, Int.ofNat 466760, Int.negSucc 218099,
    Int.negSucc 147053, Int.ofNat 384985, Int.negSucc 453467, Int.ofNat 318758, Int.ofNat 1312, Int.negSucc 246805, Int.ofNat 340429, Int.negSucc 268065,
    Int.ofNat 29894, Int.ofNat 149507, Int.negSucc 175373, Int.ofNat 107916, Int.negSucc 20653, Int.negSucc 32880, Int.ofNat 42297, Int.negSucc 26466,
    Int.ofNat 7726, Int.ofNat 2859, Int.negSucc 5241, Int.ofNat 3661, Int.negSucc 1572, Int.ofNat 309, Int.ofNat 148, Int.negSucc 196,
    Int.ofNat 125, Int.negSucc 60, Int.ofNat 23, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_ccc3_p9 : List (List Int) := [
  [
    Int.ofNat 323837, Int.negSucc 710280, Int.ofNat 711193, Int.negSucc 836880, Int.ofNat 895108, Int.negSucc 1075050, Int.ofNat 1175549, Int.negSucc 1387141,
    Int.ofNat 1501140, Int.negSucc 1701205, Int.ofNat 1781940, Int.negSucc 1903709, Int.ofNat 1888776, Int.negSucc 1851086, Int.ofNat 1679108, Int.negSucc 1416686,
    Int.ofNat 1062681, Int.negSucc 578081, Int.ofNat 98779, Int.ofNat 485101, Int.negSucc 927139, Int.ofNat 1363628, Int.negSucc 1544204, Int.ofNat 1565004,
    Int.negSucc 1334866, Int.ofNat 856002, Int.negSucc 308873, Int.negSucc 392958, Int.ofNat 884377, Int.negSucc 1259931, Int.ofNat 1285030, Int.negSucc 966542,
    Int.ofNat 487239, Int.ofNat 227605, Int.negSucc 727205, Int.ofNat 1027647, Int.negSucc 995136, Int.ofNat 504947, Int.negSucc 9588, Int.negSucc 564991,
    Int.ofNat 839822, Int.negSucc 639228, Int.ofNat 323691, Int.ofNat 204564, Int.negSucc 578334, Int.ofNat 435490, Int.negSucc 293762, Int.negSucc 63952,
    Int.ofNat 337136, Int.negSucc 137883, Int.ofNat 67135, Int.ofNat 1749, Int.negSucc 36591, Int.ofNat 36970, Int.negSucc 20551, Int.ofNat 4513,
    Int.ofNat 3709, Int.negSucc 5044, Int.ofNat 3304, Int.negSucc 1352, Int.ofNat 221, Int.ofNat 171, Int.negSucc 198, Int.ofNat 125,
    Int.negSucc 59, Int.ofNat 23, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 371175, Int.ofNat 781665, Int.negSucc 783539, Int.ofNat 863888, Int.negSucc 900354, Int.ofNat 1013738, Int.negSucc 1070119, Int.ofNat 1197411,
    Int.negSucc 1248378, Int.ofNat 1355764, Int.negSucc 1364376, Int.ofNat 1403555, Int.negSucc 1326500, Int.ofNat 1244565, Int.negSucc 1048391, Int.ofNat 812322,
    Int.negSucc 501136, Int.ofNat 134135, Int.ofNat 222258, Int.negSucc 611675, Int.ofNat 875687, Int.negSucc 1108091, Int.ofNat 1129117, Int.negSucc 1043741,
    Int.ofNat 770134, Int.negSucc 368657, Int.negSucc 53143, Int.ofNat 520271, Int.negSucc 784905, Int.ofNat 940495, Int.negSucc 818944, Int.ofNat 498911,
    Int.negSucc 103365, Int.negSucc 380309, Int.ofNat 636118, Int.negSucc 729257, Int.ofNat 570965, Int.negSucc 154944, Int.negSucc 182505, Int.ofNat 514232,
    Int.negSucc 569040, Int.ofNat 320591, Int.negSucc 60763, Int.negSucc 282258, Int.ofNat 430571, Int.negSucc 219797, Int.ofNat 85396, Int.ofNat 153838,
    Int.negSucc 260273, Int.ofNat 32231, Int.ofNat 17211, Int.negSucc 36276, Int.ofNat 30384, Int.negSucc 14718, Int.ofNat 1689, Int.ofNat 4255,
    Int.negSucc 4678, Int.ofNat 2871, Int.negSucc 1106, Int.ofNat 131, Int.ofNat 190, Int.negSucc 196, Int.ofNat 121, Int.negSucc 57,
    Int.ofNat 23, Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 122475, Int.negSucc 247967, Int.ofNat 249168, Int.negSucc 256496, Int.ofNat 259845, Int.negSucc 269511, Int.ofNat 270867, Int.negSucc 278610,
    Int.ofNat 271806, Int.negSucc 271139, Int.ofNat 248839, Int.negSucc 232197, Int.ofNat 188407, Int.negSucc 150199, Int.ofNat 84840, Int.negSucc 26516,
    Int.negSucc 49159, Int.ofNat 113971, Int.negSucc 175108, Int.ofNat 220207, Int.negSucc 235346, Int.ofNat 232150, Int.negSucc 182858, Int.ofNat 121869,
    Int.negSucc 26905, Int.negSucc 62132, Int.ofNat 141694, Int.negSucc 195667, Int.ofNat 193898, Int.negSucc 163002, Int.ofNat 75962, Int.ofNat 17386,
    Int.negSucc 104416, Int.ofNat 165087, Int.negSucc 154854, Int.ofNat 110162, Int.negSucc 18846, Int.negSucc 77347, Int.ofNat 121924, Int.negSucc 135154,
    Int.ofNat 73340, Int.ofNat 16816, Int.negSucc 75076, Int.ofNat 112661, Int.negSucc 76739, Int.negSucc 9726, Int.ofNat 47795, Int.negSucc 79213,
    Int.ofNat 52157, Int.ofNat 25645, Int.negSucc 32685, Int.ofNat 23266, Int.negSucc 9413, Int.negSucc 559, Int.ofNat 4467, Int.negSucc 4171,
    Int.ofNat 2394, Int.negSucc 854, Int.ofNat 44, Int.ofNat 202, Int.negSucc 189, Int.ofNat 114, Int.negSucc 54, Int.ofNat 21,
    Int.negSucc 7, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 74208, Int.negSucc 162900, Int.ofNat 162614, Int.negSucc 191143, Int.ofNat 203695, Int.negSucc 244211, Int.ofNat 266257, Int.negSucc 313604,
    Int.ofNat 338746, Int.negSucc 383190, Int.ofNat 401056, Int.negSucc 427661, Int.ofNat 424441, Int.negSucc 415178, Int.ofNat 377301, Int.negSucc 317811,
    Int.ofNat 239701, Int.negSucc 130788, Int.ofNat 24776, Int.ofNat 106068, Int.negSucc 204450, Int.ofNat 302409, Int.negSucc 343958, Int.ofNat 349491,
    Int.negSucc 300908, Int.ofNat 195118, Int.negSucc 75624, Int.negSucc 80821, Int.ofNat 190888, Int.negSucc 276659, Int.ofNat 286736, Int.negSucc 219117,
    Int.ofNat 117039, Int.ofNat 40985, Int.negSucc 153414, Int.ofNat 223852, Int.negSucc 223805, Int.ofNat 119720, Int.negSucc 13371, Int.negSucc 115084,
    Int.ofNat 182402, Int.negSucc 144360, Int.ofNat 81160, Int.ofNat 33586, Int.negSucc 121033, Int.ofNat 95324, Int.negSucc 71286, Int.negSucc 3681,
    Int.ofNat 66811, Int.negSucc 26926, Int.ofNat 16344, Int.negSucc 4970, Int.negSucc 2142, Int.ofNat 4361, Int.negSucc 3567, Int.ofNat 1907,
    Int.negSucc 611, Int.negSucc 30, Int.ofNat 207, Int.negSucc 178, Int.ofNat 105, Int.negSucc 49, Int.ofNat 20, Int.negSucc 6,
    Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 116414, Int.ofNat 246564, Int.negSucc 246764, Int.ofNat 274342, Int.negSucc 286423, Int.ofNat 325224, Int.negSucc 344543, Int.ofNat 388315,
    Int.negSucc 406756, Int.ofNat 444392, Int.negSucc 449966, Int.ofNat 465479, Int.negSucc 443874, Int.ofNat 419519, Int.negSucc 359190, Int.ofNat 283397,
    Int.negSucc 184463, Int.ofNat 63784, Int.ofNat 52633, Int.negSucc 183602, Int.ofNat 273946, Int.negSucc 356409, Int.ofNat 371145, Int.negSucc 350408,
    Int.ofNat 269262, Int.negSucc 141706, Int.ofNat 6668, Int.ofNat 149703, Int.negSucc 242957, Int.ofNat 304012, Int.negSucc 277018, Int.ofNat 181191,
    Int.negSucc 58703, Int.negSucc 101562, Int.ofNat 193475, Int.negSucc 236325, Int.ofNat 199961, Int.negSucc 72103, Int.negSucc 36086, Int.ofNat 152167,
    Int.negSucc 185365, Int.ofNat 117028, Int.negSucc 41011, Int.negSucc 72569, Int.ofNat 133309, Int.negSucc 76444, Int.ofNat 43238, Int.ofNat 33268,
    Int.negSucc 76381, Int.ofNat 10222, Int.negSucc 1577, Int.negSucc 3061, Int.ofNat 3991, Int.negSucc 2916, Int.ofNat 1442, Int.negSucc 395,
    Int.negSucc 90, Int.ofNat 204, Int.negSucc 163, Int.ofNat 94, Int.negSucc 44, Int.ofNat 17, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 71630, Int.negSucc 149933, Int.ofNat 150210, Int.negSucc 163807, Int.ofNat 169777, Int.negSucc 188810, Int.ofNat 197724, Int.negSucc 218707,
    Int.ofNat 225939, Int.negSucc 242855, Int.ofNat 241858, Int.negSucc 246329, Int.ofNat 229738, Int.negSucc 212912, Int.ofNat 175548, Int.negSucc 132451,
    Int.ofNat 76153, Int.negSucc 11836, Int.negSucc 50029, Int.ofNat 115993, Int.negSucc 159025, Int.ofNat 195856, Int.negSucc 195055, Int.ofNat 176727,
    Int.negSucc 125944, Int.ofNat 55258, Int.ofNat 17378, Int.negSucc 96014, Int.ofNat 137754, Int.negSucc 161133, Int.ofNat 136326, Int.negSucc 79807,
    Int.ofNat 12160, Int.ofNat 69105, Int.negSucc 109016, Int.ofNat 122477, Int.negSucc 93368, Int.ofNat 22038, Int.ofNat 32607, Int.negSucc 87450,
    Int.ofNat 93844, Int.negSucc 50512, Int.ofNat 8880, Int.ofNat 47945, Int.negSucc 70335, Int.ofNat 32207, Int.negSucc 13569, Int.negSucc 25376,
    Int.ofNat 40833, Int.ofNat 733, Int.negSucc 3394, Int.ofNat 3436, Int.negSucc 2268, Int.ofNat 1023, Int.negSucc 214, Int.negSucc 132,
    Int.ofNat 194, Int.negSucc 145, Int.ofNat 82, Int.negSucc 38, Int.ofNat 15, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 20163, Int.ofNat 41518, Int.negSucc 41704, Int.ofNat 44285, Int.negSucc 45488, Int.ofNat 49090, Int.negSucc 50563, Int.ofNat 54336,
    Int.negSucc 54893, Int.ofNat 57437, Int.negSucc 55514, Int.ofNat 54988, Int.negSucc 49015, Int.ofNat 43662, Int.negSucc 32879, Int.ofNat 22062,
    Int.negSucc 7666, Int.negSucc 6817, Int.ofNat 20845, Int.negSucc 34084, Int.ofNat 41635, Int.negSucc 46890, Int.ofNat 42866, Int.negSucc 35582,
    Int.ofNat 20653, Int.negSucc 3512, Int.negSucc 13312, Int.ofNat 29009, Int.negSucc 34880, Int.ofNat 36104, Int.negSucc 25682, Int.ofNat 10460,
    Int.ofNat 6016, Int.negSucc 22552, Int.ofNat 27400, Int.negSucc 26186, Int.ofNat 15004, Int.ofNat 2674, Int.negSucc 13661, Int.ofNat 22898,
    Int.negSucc 18958, Int.ofNat 5831, Int.ofNat 4148, Int.negSucc 15378, Int.ofNat 15645, Int.negSucc 3125, Int.negSucc 1478, Int.ofNat 9562,
    Int.negSucc 9395, Int.negSucc 3276, Int.ofNat 2787, Int.negSucc 1669, Int.ofNat 670, Int.negSucc 74, Int.negSucc 156, Int.ofNat 179,
    Int.negSucc 126, Int.ofNat 69, Int.negSucc 32, Int.ofNat 13, Int.negSucc 4, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 6609, Int.ofNat 14269, Int.negSucc 14182, Int.ofNat 16177, Int.negSucc 16950, Int.ofNat 19718, Int.negSucc 21094, Int.ofNat 24236,
    Int.negSucc 25739, Int.ofNat 28536, Int.negSucc 29426, Int.ofNat 30821, Int.negSucc 30149, Int.ofNat 28922, Int.negSucc 25814, Int.ofNat 21078,
    Int.negSucc 15276, Int.ofNat 7270, Int.ofNat 216, Int.negSucc 9386, Int.ofNat 15996, Int.negSucc 22437, Int.ofNat 24816, Int.negSucc 24532,
    Int.ofNat 20619, Int.negSucc 12667, Int.ofNat 4112, Int.ofNat 6903, Int.negSucc 14375, Int.ofNat 19938, Int.negSucc 20223, Int.ofNat 14958,
    Int.negSucc 7582, Int.negSucc 3603, Int.ofNat 11369, Int.negSucc 15979, Int.ofNat 15738, Int.negSucc 8162, Int.ofNat 590, Int.ofNat 8335,
    Int.negSucc 13026, Int.ofNat 10196, Int.negSucc 5632, Int.negSucc 2419, Int.ofNat 8663, Int.negSucc 6940, Int.ofNat 5089, Int.ofNat 108,
    Int.negSucc 4693, Int.ofNat 2124, Int.negSucc 1149, Int.ofNat 390, Int.ofNat 24, Int.negSucc 164, Int.ofNat 158, Int.negSucc 106,
    Int.ofNat 57, Int.negSucc 26, Int.ofNat 10, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_LHA_ccc3_M : List (List Int) := st_LHA_ccc3_p0 ++ st_LHA_ccc3_p1 ++ st_LHA_ccc3_p2 ++ st_LHA_ccc3_p3 ++ st_LHA_ccc3_p4 ++ st_LHA_ccc3_p5 ++ st_LHA_ccc3_p6 ++ st_LHA_ccc3_p7 ++ st_LHA_ccc3_p8 ++ st_LHA_ccc3_p9
def st_LHA_ccc3 : List (List Int) × Nat := (st_LHA_ccc3_M, 150888185598779)
private def c2_LHA_3_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 633552311860578107, Int.negSucc 1151991989461278656, Int.ofNat 847668418514188685, Int.negSucc 458346437585471604, Int.ofNat 105025531067131004, Int.ofNat 124282699578578943, Int.negSucc 203490324973528748, Int.ofNat 165591826918209076,
    Int.negSucc 74771830233147562, Int.negSucc 8334437790206064, Int.ofNat 50280926030255516, Int.negSucc 49154268327863644, Int.ofNat 23268230436835162, Int.ofNat 5307154422580186, Int.negSucc 22590012665627519, Int.ofNat 25826917625628429,
    Int.negSucc 19833972171149416, Int.ofNat 11245203817431654, Int.negSucc 4526753481751242, Int.ofNat 994083078136302, Int.ofNat 115152337639482, Int.negSucc 113699189723182, Int.negSucc 76891920168905, Int.ofNat 118006248735448,
    Int.negSucc 33655718016736, Int.negSucc 55783594682172, Int.ofNat 78604607934768, Int.negSucc 39050729388189, Int.negSucc 16669371012450, Int.ofNat 44606848621492, Int.negSucc 32756347246675, Int.ofNat 790830657024,
    Int.ofNat 21725417134171, Int.negSucc 20473543414220, Int.ofNat 3776332552847, Int.ofNat 10237422749091, Int.negSucc 10906353160138, Int.ofNat 2227596317485, Int.ofNat 5280407853491, Int.negSucc 5438895812801,
    Int.ofNat 590581011233, Int.ofNat 3052429635461, Int.negSucc 2650544294569, Int.negSucc 236474423006, Int.ofNat 1924435453124, Int.negSucc 1198857272562, Int.negSucc 475672423641, Int.ofNat 1276312665616,
    Int.negSucc 481999444949, Int.negSucc 611588537242, Int.ofNat 755094623395, Int.negSucc 116647667666, Int.negSucc 654444713056, Int.ofNat 435703809541, Int.ofNat 327233747774, Int.negSucc 481779000074,
    Int.negSucc 5618146467, Int.ofNat 448619713106, Int.negSucc 197084836058, Int.negSucc 495565041437, Int.ofNat 150977799994, Int.ofNat 497231916524, Int.negSucc 9272624299, Int.negSucc 497452282880,
    Int.negSucc 254830198701, Int.ofNat 317927448091, Int.ofNat 417296778294, Int.negSucc 43380835444, Int.negSucc 463059396059, Int.negSucc 460852403346, Int.negSucc 167440847980, Int.ofNat 141728001788,
    Int.ofNat 290304482458, Int.ofNat 278450555392, Int.ofNat 196738092165, Int.ofNat 111753522923, Int.ofNat 53718845054, Int.ofNat 22390660944, Int.ofNat 8158652634, Int.ofNat 2659829735
],
  [
    Int.negSucc 921185652333366744, Int.ofNat 1653160367979521076, Int.negSucc 1156266891841613890, Int.ofNat 530562754305015627, Int.ofNat 18830755478973487, Int.negSucc 347475780206503957, Int.ofNat 420512791927260155, Int.negSucc 304736670966126877,
    Int.ofNat 116981797096565243, Int.ofNat 37839770530272388, Int.negSucc 106999558507215349, Int.ofNat 94789586423066946, Int.negSucc 39757214311371749, Int.negSucc 15946129839927067, Int.ofNat 47429411055095604, Int.negSucc 51410227238887052,
    Int.ofNat 38310934666010849, Int.negSucc 21136098649500717, Int.ofNat 8191511717785151, Int.negSucc 1614976691578878, Int.negSucc 317513123588924, Int.ofNat 215929570359999, Int.ofNat 168441346538933, Int.negSucc 232757337938146,
    Int.ofNat 56562009118840, Int.ofNat 117397325657239, Int.negSucc 154956473272347, Int.ofNat 71101543342098, Int.ofNat 39062265522402, Int.negSucc 90763843151447, Int.ofNat 62903715585090, Int.ofNat 2249352272444,
    Int.negSucc 46075489172651, Int.ofNat 41524170841172, Int.negSucc 6547133854945, Int.negSucc 21728670037495, Int.ofNat 23091779758072, Int.negSucc 5236881258907, Int.negSucc 10267788122141, Int.ofNat 11361451633710,
    Int.negSucc 2545205457544, Int.negSucc 5030191685768, Int.ofNat 4955320733449, Int.negSucc 719224513295, Int.negSucc 2320636712923, Int.ofNat 1887269852077, Int.ofNat 89339495145, Int.negSucc 812483688016,
    Int.ofNat 489338210902, Int.negSucc 61461920, Int.negSucc 145028854880, Int.negSucc 1609922454, Int.negSucc 391372755754, Int.ofNat 163848432550, Int.ofNat 466415058152, Int.negSucc 375923053703,
    Int.negSucc 209856893286, Int.ofNat 607745305937, Int.negSucc 117182964413, Int.negSucc 945071738800, Int.ofNat 108104234093, Int.ofNat 1069089554610, Int.ofNat 55830839045, Int.negSucc 1086604334056,
    Int.negSucc 499399764638, Int.ofNat 689695091757, Int.ofNat 797469984492, Int.negSucc 95162416342, Int.negSucc 909905424797, Int.negSucc 934278078261, Int.negSucc 326963813215, Int.ofNat 289789477036,
    Int.ofNat 577373929641, Int.ofNat 558895851310, Int.ofNat 391318027113, Int.ofNat 222723979324, Int.ofNat 106952583310, Int.ofNat 44372713895, Int.ofNat 16257498904, Int.ofNat 5243763619
],
  [
    Int.ofNat 88950576420005083, Int.negSucc 92902742858383056, Int.negSucc 120906328521935128, Int.ofNat 361800814674153496, Int.negSucc 520282773703523057, Int.ofNat 532644556152736456, Int.negSucc 406503989313475180, Int.ofNat 207683799673253554,
    Int.negSucc 20417983915091521, Int.negSucc 94232011550897388, Int.ofNat 120115781346601460, Int.negSucc 81171256694042932, Int.ofNat 19003604371430685, Int.ofNat 31082750148072686, Int.negSucc 53177719702970499, Int.ofNat 50070566333448479,
    Int.negSucc 34060964042600944, Int.ofNat 17146096853966381, Int.negSucc 5745479997145018, Int.ofNat 603857665665785, Int.ofNat 524173528258800, Int.negSucc 162827072023864, Int.negSucc 215637690042972, Int.ofNat 222524189682004,
    Int.negSucc 23649393782388, Int.negSucc 137469494031760, Int.ofNat 152360858361144, Int.negSucc 56672368573270, Int.negSucc 50876096632275, Int.ofNat 91967381815185, Int.negSucc 56390746934126, Int.negSucc 8964207662633,
    Int.ofNat 47234533808341, Int.negSucc 37463605622440, Int.ofNat 2025382338519, Int.ofNat 23007508316811, Int.negSucc 20451505475266, Int.ofNat 1777012694763, Int.ofNat 11837911760819, Int.negSucc 10241257804737,
    Int.negSucc 62986415918, Int.ofNat 6628842270767, Int.negSucc 4939189959092, Int.negSucc 1024155227132, Int.ofNat 4011092597837, Int.negSucc 2183933030242, Int.negSucc 1176341520250, Int.ofNat 2569915788128,
    Int.negSucc 851485413692, Int.negSucc 1299563243223, Int.ofNat 1490329673586, Int.negSucc 187679828055, Int.negSucc 1323769930812, Int.ofNat 866732500330, Int.ofNat 668456803821, Int.negSucc 976046002228,
    Int.negSucc 9333805560, Int.ofNat 907209272475, Int.negSucc 415156992467, Int.negSucc 995291962114, Int.ofNat 336001077837, Int.ofNat 998004063517, Int.negSucc 55997174059, Int.negSucc 1004735455578,
    Int.negSucc 479631656939, Int.ofNat 655077750711, Int.ofNat 821758731602, Int.negSucc 111448812231, Int.negSucc 938520089000, Int.negSucc 913376601954, Int.negSucc 317124920243, Int.ofNat 296036071532,
    Int.ofNat 584286293267, Int.ofNat 554367151545, Int.ofNat 388895783262, Int.ofNat 219737813935, Int.ofNat 105095890019, Int.ofNat 43608987032, Int.ofNat 15819917599, Int.ofNat 5133912289
],
  [
    Int.ofNat 745172193290432775, Int.negSucc 1454343312170489069, Int.ofNat 1342031610007503441, Int.negSucc 1147307380721669005, Int.ofNat 877297397425695773, Int.negSucc 563287666568053800, Int.ofNat 257555753053936388, Int.negSucc 15771385917940710,
    Int.negSucc 125362308663694961, Int.ofNat 162247494921321976, Int.negSucc 122635261336249439, Int.ofNat 50076258195426925, Int.ofNat 15839143901396796, Int.negSucc 53071799775393499, Int.ofNat 59495923180820163, Int.negSucc 46003607189004759,
    Int.ofNat 26530616338910068, Int.negSucc 10794937742935098, Int.ofNat 2126444886710919, Int.ofNat 759277092512756, Int.negSucc 726384687222208, Int.ofNat 45670946037246, Int.ofNat 282843095567622, Int.negSucc 194227078463090,
    Int.negSucc 32099243596463, Int.ofNat 164420860581878, Int.negSucc 140785370518742, Int.ofNat 27090569250832, Int.ofNat 72525307671396, Int.negSucc 94088008789356, Int.ofNat 43688609078083, Int.ofNat 22823474224204,
    Int.negSucc 52531007271381, Int.ofNat 33930766774277, Int.ofNat 4315835436281, Int.negSucc 26187923240163, Int.ofNat 19961370944557, Int.ofNat 59359538280, Int.negSucc 12493695004886, Int.ofNat 9809464106943,
    Int.negSucc 35799513494, Int.negSucc 5910970066819, Int.ofNat 4046779424983, Int.ofNat 456420185749, Int.negSucc 2561934163813, Int.ofNat 1327659395990, Int.ofNat 624369786703, Int.negSucc 809038648749,
    Int.ofNat 134982295237, Int.ofNat 219701140734, Int.negSucc 58456276766, Int.negSucc 212760700578, Int.negSucc 315660770570, Int.ofNat 281291102320, Int.ofNat 350049166404, Int.negSucc 400405448498,
    Int.negSucc 110870705229, Int.ofNat 576416344575, Int.negSucc 194600880333, Int.negSucc 902715381410, Int.ofNat 173723557526, Int.ofNat 1046270721591, Int.negSucc 3623986418, Int.negSucc 1096946514850,
    Int.negSucc 451624761056, Int.ofNat 730536409009, Int.ofNat 775462692981, Int.negSucc 149293729655, Int.negSucc 932883295107, Int.negSucc 915589101750, Int.negSucc 292888617213, Int.ofNat 315297206835,
    Int.ofNat 584460396289, Int.ofNat 553400063564, Int.ofNat 382332373954, Int.ofNat 215141215507, Int.ofNat 102341929708, Int.ofNat 42066764112, Int.ofNat 15275076005, Int.ofNat 4884693992
],
  [
    Int.negSucc 1123277512754432000, Int.ofNat 2122542349636233350, Int.negSucc 1777781188707144055, Int.ofNat 1286899851197898598, Int.negSucc 752018766126984399, Int.ofNat 275418883894888366, Int.ofNat 67303777246676829, Int.negSucc 244936662728095719,
    Int.ofNat 273196085861781158, Int.negSucc 201812852100671968, Int.ofNat 92189064970962976, Int.ofNat 4704384622271104, Int.negSucc 61620939261435034, Int.ofNat 76088865702253910, Int.negSucc 61868475647914290, Int.ofNat 37147648169748132,
    Int.negSucc 15536257696450377, Int.ofNat 2728394667204253, Int.ofNat 1968176842456481, Int.negSucc 2041010053706307, Int.ofNat 751989625712500, Int.ofNat 164436310054010, Int.negSucc 356141295266910, Int.ofNat 137568666711480,
    Int.ofNat 109786778619004, Int.negSucc 194842399178222, Int.ofNat 120169600228090, Int.ofNat 11412892842705, Int.negSucc 96341801701708, Int.ofNat 91123911429816, Int.negSucc 24951829007906, Int.negSucc 38611012990375,
    Int.ofNat 54187857289586, Int.negSucc 24349649453701, Int.negSucc 14131811838546, Int.ofNat 28612625925744, Int.negSucc 14994467898091, Int.negSucc 6155196928416, Int.ofNat 14773875163963, Int.negSucc 7716688642359,
    Int.negSucc 3722683275458, Int.ofNat 7788989242325, Int.negSucc 3606444757474, Int.negSucc 2606417874973, Int.ofNat 4305235026861, Int.negSucc 1456371870066, Int.negSucc 1793827102255, Int.ofNat 2531732581642,
    Int.negSucc 492015328723, Int.negSucc 1487324605077, Int.ofNat 1391397816469, Int.negSucc 51880375021, Int.negSucc 1341200770997, Int.ofNat 837121273628, Int.ofNat 700201126943, Int.negSucc 997408518268,
    Int.negSucc 4917449921, Int.ofNat 925542727043, Int.negSucc 472549906522, Int.negSucc 999945678457, Int.ofNat 433535761698, Int.ofNat 1002767348541, Int.negSucc 167116678673, Int.negSucc 1029562125282,
    Int.negSucc 387254396430, Int.ofNat 709770898147, Int.ofNat 778828945573, Int.negSucc 185581122395, Int.negSucc 972411472778, Int.negSucc 885958710634, Int.negSucc 263586431847, Int.ofNat 332652387755,
    Int.ofNat 594015694771, Int.ofNat 546110848890, Int.ofNat 375075156288, Int.ofNat 208603755483, Int.ofNat 98279877405, Int.ofNat 40232555162, Int.ofNat 14402297482, Int.ofNat 4609343043
],
  [
    Int.ofNat 886322689526995055, Int.negSucc 1622544773803229967, Int.ofNat 1216836155545695550, Int.negSucc 672625187999686458, Int.ofNat 136692037797201928, Int.ofNat 265363891314751764, Int.negSucc 467376208808664662, Int.ofNat 474509850717731270,
    Int.negSucc 347519276588612126, Int.ofNat 169874889937852126, Int.negSucc 13884173944318428, Int.negSucc 80535856819677800, Int.ofNat 109015878322451946, Int.negSucc 91456694050616996, Int.ofNat 55288843233638855, Int.negSucc 22031990620404454,
    Int.ofNat 1650976953973247, Int.ofNat 5900048549129147, Int.negSucc 5628244949204862, Int.ofNat 2783797694432945, Int.negSucc 474199808383378, Int.negSucc 449316199817646, Int.ofNat 395431506895499, Int.negSucc 35369134140332,
    Int.negSucc 204900393137797, Int.ofNat 215175439896376, Int.negSucc 79493501714821, Int.negSucc 65288605249169, Int.ofNat 123569510485657, Int.negSucc 82924660256317, Int.negSucc 1578697383930, Int.ofNat 59027027899963,
    Int.negSucc 56561786915642, Int.ofNat 13910608780529, Int.ofNat 24725205991828, Int.negSucc 31022246828559, Int.ofNat 11133651458663, Int.ofNat 10259990334740, Int.negSucc 15121954445724, Int.ofNat 5552407733941,
    Int.ofNat 4776085372941, Int.negSucc 6857791417233, Int.ofNat 1779694816666, Int.ofNat 2651263571825, Int.negSucc 2685787764541, Int.ofNat 64038174824, Int.ofNat 1582445068036, Int.negSucc 653189827694,
    Int.negSucc 600275422120, Int.ofNat 591752065485, Int.ofNat 166721529702, Int.negSucc 626548426651, Int.negSucc 193747010212, Int.ofNat 528608543430, Int.ofNat 123192953262, Int.negSucc 459905343869,
    Int.ofNat 91291507215, Int.ofNat 514124598197, Int.negSucc 354202888339, Int.negSucc 808789169866, Int.ofNat 308047829349, Int.ofNat 986458956406, Int.negSucc 125538059900, Int.negSucc 1103813339401,
    Int.negSucc 351007787739, Int.ofNat 803298517237, Int.ofNat 723901261131, Int.negSucc 256846405579, Int.negSucc 973028362584, Int.negSucc 873092289295, Int.negSucc 224215275479, Int.ofNat 363789463289,
    Int.ofNat 596168467274, Int.ofNat 541122684888, Int.ofNat 364206336560, Int.ofNat 200355843519, Int.ofNat 93526298843, Int.ofNat 37735123164, Int.ofNat 13455770471, Int.ofNat 4229357772
],
  [
    Int.negSucc 239658052037318097, Int.ofNat 362209980624366719, Int.negSucc 56290724492207766, Int.negSucc 322308154440911536, Int.ofNat 636959486995909106, Int.negSucc 786521043890760370, Int.ofNat 741203925200765344, Int.negSucc 544243825197249383,
    Int.ofNat 283048262187072873, Int.negSucc 47352518984612381, Int.negSucc 104853299458603068, Int.ofNat 160404708810414758, Int.negSucc 142411972027964080, Int.ofNat 89619543078068459, Int.negSucc 36252497987607415, Int.ofNat 987328679574366,
    Int.ofNat 13364286345334566, Int.negSucc 13446710907351057, Int.ofNat 7889215606655103, Int.negSucc 2629967013800339, Int.negSucc 139312466837458, Int.ofNat 749585128705809, Int.negSucc 359498821865866, Int.negSucc 117124372330496,
    Int.ofNat 303672688433301, Int.negSucc 214253385958116, Int.ofNat 17953947008380, Int.ofNat 124860358728390, Int.negSucc 142624692883168, Int.ofNat 61452999823118, Int.ofNat 35732322643345, Int.negSucc 77797775643481,
    Int.ofNat 51096311180516, Int.ofNat 4239082784302, Int.negSucc 37797367909274, Int.ofNat 31043026789066, Int.negSucc 2183694122828, Int.negSucc 18199844109745, Int.ofNat 16535556427258, Int.negSucc 1821207561825,
    Int.negSucc 9233172193218, Int.ofNat 8305819671185, Int.negSucc 723452801956, Int.negSucc 4872374194404, Int.ofNat 4154697391968, Int.negSucc 30257079830, Int.negSucc 2585360093588, Int.ofNat 2180332960155,
    Int.ofNat 147669051112, Int.negSucc 1650146526837, Int.ofNat 1106150604747, Int.ofNat 158758194150, Int.negSucc 1278538632000, Int.ofNat 741234879209, Int.ofNat 715304141946, Int.negSucc 979849793930,
    Int.ofNat 295933854, Int.ofNat 916328091962, Int.negSucc 549395274807, Int.negSucc 980452206767, Int.ofNat 578871953853, Int.ofNat 990391037388, Int.negSucc 345825543842, Int.negSucc 1054651356609,
    Int.negSucc 227548397715, Int.ofNat 790050394832, Int.ofNat 693315747143, Int.negSucc 308406043447, Int.negSucc 1017540053346, Int.negSucc 832522861561, Int.negSucc 174015147715, Int.ofNat 389725044489,
    Int.ofNat 605979494800, Int.ofNat 530325290582, Int.ofNat 351888729784, Int.ofNat 190662913297, Int.ofNat 87610798755, Int.ofNat 35056976501, Int.ofNat 12274112905, Int.ofNat 3836295807
],
  [
    Int.negSucc 411403429811357786, Int.ofNat 875728358252457416, Int.negSucc 1000628609790627614, Int.ofNat 1113974487446738218, Int.negSucc 1126669692548488814, Int.ofNat 989991435302505960, Int.negSucc 719188962018337355, Int.ofNat 384151025727508199,
    Int.negSucc 74909040367786034, Int.negSucc 138004389949602661, Int.ofNat 228423951238754643, Int.negSucc 215446226364043781, Int.ofNat 144875285334799254, Int.negSucc 64355973124335831, Int.ofNat 5192387925574231, Int.ofNat 22979397217231407,
    Int.negSucc 26581449614708168, Int.ofNat 18107955136421593, Int.negSucc 8035272389177361, Int.ofNat 1499938025518452, Int.ofNat 953322755193614, Int.negSucc 942216410092462, Int.ofNat 198280931469688, Int.ofNat 316753164552121,
    Int.negSucc 385358169587365, Int.ofNat 174650281704967, Int.ofNat 70873691205786, Int.negSucc 190284161151111, Int.ofNat 151481125511205, Int.negSucc 27463877021784, Int.negSucc 75827804889884, Int.ofNat 94588486089629,
    Int.negSucc 41164230415423, Int.negSucc 23681389578645, Int.ofNat 48623002815410, Int.negSucc 27883233452666, Int.negSucc 6665209751002, Int.ofNat 23007673468314, Int.negSucc 14362053460803, Int.negSucc 2927405168866,
    Int.ofNat 10817784141362, Int.negSucc 6214073711613, Int.negSucc 2394038498444, Int.ofNat 5295943636201, Int.negSucc 2000115624785, Int.negSucc 2031131528045, Int.ofNat 2648004543495, Int.negSucc 80506758285,
    Int.negSucc 1694826236044, Int.ofNat 954111919546, Int.ofNat 607751362992, Int.negSucc 1192769325566, Int.negSucc 89140597752, Int.ofNat 911752659954, Int.negSucc 188236881392, Int.negSucc 570785218040,
    Int.ofNat 392673926466, Int.ofNat 424570530771, Int.negSucc 597514712525, Int.negSucc 649522074244, Int.ofNat 512326557430, Int.ofNat 864290578365, Int.negSucc 312577355074, Int.negSucc 1079897741224,
    Int.negSucc 189755041350, Int.ofNat 888337254544, Int.ofNat 628660296542, Int.negSucc 414076844204, Int.negSucc 1018102741747, Int.negSucc 797543693617, Int.negSucc 120882811715, Int.ofNat 429836489212,
    Int.ofNat 607725981260, Int.ofNat 519833121579, Int.ofNat 336842708924, Int.ofNat 179194476797, Int.ofNat 81304266453, Int.ofNat 31902404235, Int.ofNat 11063854709, Int.ofNat 3388400362
]
]

private def c2_LHA_3_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 725611991762091372, Int.negSucc 1443510254862474857, Int.ofNat 1402863219958042968, Int.negSucc 1289600364761437957, Int.ofNat 1072089001240824291, Int.negSucc 754934980825415994, Int.ofNat 387127147888366843, Int.negSucc 44819134759033711,
    Int.negSucc 201160323327965951, Int.ofNat 314655219194391930, Int.negSucc 305236279875715466, Int.ofNat 217480288347649086, Int.negSucc 107038362602317046, Int.ofNat 17390682992401381, Int.ofNat 32095520944747739, Int.negSucc 44431177735231448,
    Int.ofNat 34650354502696881, Int.negSucc 18537319605770024, Int.ofNat 5919553189990294, Int.ofNat 325793749193363, Int.negSucc 1698808769032280, Int.ofNat 902425035888556, Int.ofNat 98479439558816, Int.negSucc 528083856108194,
    Int.ofNat 416527626094730, Int.negSucc 84877780597882, Int.negSucc 179486585120539, Int.ofNat 244002813703874, Int.negSucc 135338969390564, Int.negSucc 25962485672662, Int.ofNat 119320264401243, Int.negSucc 101935732591807,
    Int.ofNat 18949544892570, Int.ofNat 50128943882802, Int.negSucc 58742077408395, Int.ofNat 20354375367486, Int.ofNat 20084969888887, Int.negSucc 30082081214346, Int.ofNat 12470722643446, Int.ofNat 8520017077262,
    Int.negSucc 14666326266061, Int.ofNat 6121956010390, Int.ofNat 4073832166835, Int.negSucc 6876539515549, Int.ofNat 2687070349005, Int.ofNat 2142349821227, Int.negSucc 3071398952569, Int.ofNat 1159192433027,
    Int.ofNat 1015648031446, Int.negSucc 1538771104154, Int.ofNat 502510244338, Int.ofNat 381869644640, Int.negSucc 1003365057740, Int.ofNat 531231207981, Int.ofNat 647739043459, Int.negSucc 849474548443,
    Int.ofNat 10408789959, Int.ofNat 818689788243, Int.negSucc 617749697755, Int.negSucc 893616483694, Int.ofNat 740671849798, Int.ofNat 928580418896, Int.negSucc 574572031356, Int.negSucc 1053583395414,
    Int.ofNat 1345554699, Int.ofNat 876575402561, Int.ofNat 547471939286, Int.negSucc 475479833311, Int.negSucc 1056117422505, Int.negSucc 742920964943, Int.negSucc 49772168722, Int.ofNat 460703984149,
    Int.ofNat 614185512612, Int.ofNat 504525538771, Int.ofNat 319476397358, Int.ofNat 166948317421, Int.ofNat 74091169770, Int.ofNat 28699997726, Int.ofNat 9740189764, Int.ofNat 2941542386
],
  [
    Int.negSucc 610215500209936457, Int.ofNat 1179271220636568740, Int.negSucc 1052449661203369894, Int.ofNat 836861876099886208, Int.negSucc 544776671153702970, Int.ofNat 214450912838919930, Int.ofNat 94221174818636809, Int.negSucc 319403337716948507,
    Int.ofNat 422091631587023491, Int.negSucc 401866090271996035, Int.ofNat 294884392045133810, Int.negSucc 155931873170655068, Int.ofNat 34979598512570415, Int.ofNat 39727315228118395, Int.negSucc 65468811328158926, Int.ofNat 57221268750693747,
    Int.negSucc 35129013354552113, Int.ofNat 14533849219477358, Int.negSucc 2170058998665239, Int.negSucc 2226016777737214, Int.ofNat 2039656805717998, Int.negSucc 540516177514432, Int.negSucc 501550174505142, Int.ofNat 699912608002903,
    Int.negSucc 367536549644216, Int.negSucc 59794793102406, Int.ofNat 297941865318527, Int.negSucc 276797981037621, Int.ofNat 92310902389571, Int.ofNat 91954350602261, Int.negSucc 157797248101243, Int.ofNat 96295635659527,
    Int.ofNat 11575124443205, Int.negSucc 74434923444529, Int.ofNat 60944707023884, Int.negSucc 6402749166027, Int.negSucc 33061170088012, Int.ofNat 31789659560272, Int.negSucc 5249629866428, Int.negSucc 15657204540584,
    Int.ofNat 15218374192747, Int.negSucc 1849954195763, Int.negSucc 8332427173106, Int.ofNat 7064822466218, Int.ofNat 313137623758, Int.negSucc 4735682933648, Int.ofNat 3196115839971, Int.ofNat 1168855857754,
    Int.negSucc 2939346044870, Int.ofNat 1030434976665, Int.ofNat 1299481308771, Int.negSucc 1763610765922, Int.negSucc 95633672335, Int.ofNat 1390914052106, Int.negSucc 515515839865, Int.negSucc 742078780515,
    Int.ofNat 757304168987, Int.ofNat 318795532326, Int.negSucc 905976015052, Int.negSucc 416275737186, Int.ofNat 775237462134, Int.ofNat 650910731194, Int.negSucc 559711581210, Int.negSucc 986994398342,
    Int.ofNat 37301618053, Int.ofNat 952975777409, Int.ofNat 471731654167, Int.negSucc 609881897412, Int.negSucc 1048757303193, Int.negSucc 677864041477, Int.ofNat 14830004132, Int.ofNat 504593773353,
    Int.ofNat 612497377140, Int.ofNat 487034494332, Int.ofNat 300579002690, Int.ofNat 153019769966, Int.ofNat 66824062378, Int.ofNat 25264561055, Int.ofNat 8432263475, Int.ofNat 2494050343
],
  [
    Int.ofNat 224419107993487874, Int.negSucc 405765070044534424, Int.ofNat 281322164041001736, Int.negSucc 92050963589206448, Int.negSucc 130167006418338815, Int.ofNat 339654638889409168, Int.negSucc 487571586130942051, Int.ofNat 538834124281071174,
    Int.negSucc 486699376267337452, Int.ofNat 356227576044213813, Int.negSucc 193784955173473657, Int.ofNat 47814797480456282, Int.ofNat 49187711428328517, Int.negSucc 89042367942963607, Int.ofNat 84341470922218305, Int.negSucc 57254261625912979,
    Int.ofNat 27846843967169955, Int.negSucc 7405923431771517, Int.negSucc 1921041672044163, Int.ofNat 3460623517221365, Int.negSucc 1740571569101955, Int.negSucc 110277689170127, Int.ofNat 906979891497105, Int.negSucc 756179231978077,
    Int.ofNat 211429694381543, Int.ofNat 248874681054313, Int.negSucc 401472748434812, Int.ofNat 265802695842987, Int.negSucc 11962809813106, Int.negSucc 170155432895519, Int.ofNat 185009711683889, Int.negSucc 71670988971906,
    Int.negSucc 53878961707254, Int.ofNat 99362916224445, Int.negSucc 57184376817522, Int.negSucc 12219521491667, Int.ofNat 47282843870069, Int.negSucc 32787968076634, Int.negSucc 2016804976384, Int.ofNat 21627270249626,
    Int.negSucc 16034764417944, Int.negSucc 786722154928, Int.ofNat 9968370792407, Int.negSucc 6860573805012, Int.negSucc 873292641383, Int.ofNat 4591801161299, Int.negSucc 2485525766509, Int.negSucc 786878480041,
    Int.ofNat 1837877140873, Int.negSucc 823332752565, Int.negSucc 479139145125, Int.ofNat 472470360965, Int.negSucc 370126230778, Int.ofNat 190917118339, Int.ofNat 401038953392, Int.negSucc 527873925713,
    Int.ofNat 43740931103, Int.ofNat 555518975208, Int.negSucc 642682474516, Int.negSucc 680742725757, Int.ofNat 868214995127, Int.ofNat 772186534894, Int.negSucc 815408740632, Int.negSucc 987731895518,
    Int.ofNat 288520353784, Int.ofNat 937585880515, Int.ofNat 324204166521, Int.negSucc 674152617508, Int.negSucc 1062990939912, Int.negSucc 606364532304, Int.ofNat 103800055313, Int.ofNat 535585819718,
    Int.ofNat 611235756901, Int.ofNat 466335843398, Int.ofNat 278669998279, Int.ofNat 139053077635, Int.ofNat 59028080070, Int.ofNat 21904401307, Int.ofNat 7140828505, Int.ofNat 2058626347
],
  [
    Int.ofNat 166270220833212531, Int.negSucc 357299821855061671, Int.ofNat 424881602071245074, Int.negSucc 515686509957482196, Int.ofNat 599847816799720525, Int.negSucc 644032228687888703, Int.ofNat 622276631314834800, Int.negSucc 526976887807518529,
    Int.ofNat 374083928145668593, Int.negSucc 198505034266552997, Int.ofNat 40926384603831490, Int.ofNat 67684616274657441, Int.negSucc 116259418223694405, Int.ofNat 114091448910172072, Int.negSucc 82741847186475226, Int.ofNat 44796185126930122,
    Int.negSucc 15398480076161126, Int.negSucc 349023847712931, Int.ofNat 4862374111213946, Int.negSucc 3483851936953101, Int.ofNat 791624182361465, Int.ofNat 890920367773038, Int.negSucc 1181936384932011, Int.ofNat 641966976508274,
    Int.ofNat 44975291840379, Int.negSucc 450271236805720, Int.ofNat 460319669371019, Int.negSucc 200836321643137, Int.negSucc 96976713009475, Int.ofNat 241865661016167, Int.negSucc 186218056596627, Int.ofNat 24972942783270,
    Int.ofNat 100513896178261, Int.negSucc 112802317167006, Int.ofNat 39294376413918, Int.ofNat 37516645140792, Int.negSucc 58056645253201, Int.ofNat 25852200056660, Int.ofNat 15000863773982, Int.negSucc 28519676209967,
    Int.ofNat 13184414502341, Int.ofNat 7439896564361, Int.negSucc 14119683771418, Int.ofNat 5883885141802, Int.ofNat 4591047919385, Int.negSucc 7066706243645, Int.ofNat 2350912964269, Int.ofNat 3082453087897,
    Int.negSucc 3792999405266, Int.ofNat 486903557385, Int.ofNat 2119160064398, Int.negSucc 2049540458542, Int.negSucc 303120328617, Int.ofNat 1827902852797, Int.negSucc 731235085825, Int.negSucc 950001551871,
    Int.ofNat 1088334820930, Int.ofNat 216055837745, Int.negSucc 1216895804959, Int.negSucc 119495597096, Int.ofNat 1056356210376, Int.ofNat 328625050603, Int.negSucc 842461061786, Int.negSucc 784285173910,
    Int.ofNat 323537083693, Int.ofNat 951472410670, Int.ofNat 236939050010, Int.negSucc 820508483807, Int.negSucc 1038915965422, Int.negSucc 505095845043, Int.ofNat 175845157108, Int.ofNat 575671539213,
    Int.ofNat 602916244355, Int.ofNat 440928705590, Int.ofNat 256625560980, Int.ofNat 123767001447, Int.ofNat 51483505882, Int.ofNat 18581012559, Int.ofNat 5897424603, Int.ofNat 1669387513
],
  [
    Int.negSucc 364283041411391567, Int.ofNat 731255429791170003, Int.negSucc 734615748799160491, Int.ofNat 725894770004042103, Int.negSucc 688491044986096697, Int.ofNat 608638691769806238, Int.negSucc 482747132778906682, Int.ofNat 322055881620562182,
    Int.negSucc 151416259280998787, Int.ofNat 1570883076851767, Int.ofNat 102029132209899411, Int.negSucc 148481295102500879, Int.ofNat 144190686732543050, Int.negSucc 108129987171814342, Int.ofNat 62653777598716909, Int.negSucc 24851260486927084,
    Int.ofNat 2297094192001250, Int.ofNat 6019260193981938, Int.negSucc 5610086700253688, Int.ofNat 2232944559608309, Int.ofNat 525418894214089, Int.negSucc 1534798218368560, Int.ofNat 1187340893721760, Int.negSucc 330277585386551,
    Int.negSucc 370306036372903, Int.ofNat 618071546558447, Int.negSucc 442867048062340, Int.ofNat 71990401597740, Int.ofNat 226924828202553, Int.negSucc 295864792605041, Int.ofNat 156218766063199, Int.ofNat 41289941735911,
    Int.negSucc 146380170087192, Int.ofNat 114567189547996, Int.negSucc 12016822435538, Int.negSucc 62653409336118, Int.ofNat 63248059027638, Int.negSucc 15147987797128, Int.negSucc 26549545202667, Int.ofNat 30695920733529,
    Int.negSucc 8256081186264, Int.negSucc 12360011022174, Int.ofNat 14009513059256, Int.negSucc 2727222308840, Int.negSucc 6340651162660, Int.ofNat 6003008524907, Int.negSucc 45066473276, Int.negSucc 3441248524396,
    Int.ofNat 2035807942541, Int.ofNat 742500035326, Int.negSucc 1674319904140, Int.ofNat 207689298935, Int.ofNat 683424666896, Int.negSucc 212050747048, Int.negSucc 120352397915, Int.ofNat 18578967104,
    Int.ofNat 136696436011, Int.ofNat 64564316083, Int.negSucc 593020831623, Int.negSucc 284690638544, Int.ofNat 894659765524, Int.ofNat 472530889454, Int.negSucc 1003533269215, Int.negSucc 810642078751,
    Int.ofNat 598487247508, Int.ofNat 928042753569, Int.ofNat 17035903768, Int.negSucc 878377018324, Int.negSucc 1008199271331, Int.negSucc 415679795008, Int.ofNat 274881499185, Int.ofNat 601011918100,
    Int.ofNat 589703503708, Int.ofNat 414515878332, Int.ofNat 231387151589, Int.ofNat 109126087153, Int.ofNat 43887452965, Int.ofNat 15418881758, Int.ofNat 4783981797, Int.ofNat 1297619190
],
  [
    Int.ofNat 330423450975919820, Int.negSucc 649554375335471623, Int.ofNat 614041785782973327, Int.negSucc 550537811265869471, Int.ofNat 456225304280195576, Int.negSucc 333224480799363185, Int.ofNat 191614990773387602, Int.negSucc 49430884606846598,
    Int.negSucc 71397494547992583, Int.ofNat 152064398030065221, Int.negSucc 183765883871489580, Int.ofNat 170911816177533545, Int.negSucc 128876116073402998, Int.ofNat 77424905956903726, Int.negSucc 33220524643608482, Int.ofNat 4979636442333390,
    Int.ofNat 7017812143094250, Int.negSucc 7902725692617179, Int.ofNat 4075286687242422, Int.negSucc 200695429889715, Int.negSucc 1736012934276474, Int.ofNat 1785411388431706, Int.negSucc 863695827333099, Int.negSucc 130903945018326,
    Int.ofNat 685300880184202, Int.negSucc 691062077376105, Int.ofNat 324609902349956, Int.ofNat 109062289922060, Int.negSucc 348546411669531, Int.ofNat 305106322667651, Int.negSucc 83624298839157, Int.negSucc 122390137673133,
    Int.ofNat 179729217747397, Int.negSucc 93626944374556, Int.negSucc 29422535686169, Int.ofNat 88091482766675, Int.negSucc 60107248489505, Int.negSucc 3593017107228, Int.ofNat 40908657901114, Int.negSucc 31956261578567,
    Int.ofNat 402446643639, Int.ofNat 19413471832928, Int.negSucc 15549727489511, Int.negSucc 50508632901, Int.ofNat 9694476599395, Int.negSucc 7156996909235, Int.negSucc 552236509952, Int.ofNat 5005168743109,
    Int.negSucc 3398571124200, Int.negSucc 856685706225, Int.ofNat 2668001228765, Int.negSucc 1658722622134, Int.negSucc 715944062531, Int.ofNat 1952941483946, Int.negSucc 668748507901, Int.negSucc 1104866555441,
    Int.ofNat 1214279020180, Int.ofNat 136157326025, Int.negSucc 1402692426449, Int.ofNat 197543297322, Int.ofNat 1268662878997, Int.negSucc 87533765813, Int.negSucc 1102890578878, Int.negSucc 445720257784,
    Int.ofNat 637952669125, Int.ofNat 831402494457, Int.negSucc 80184596015, Int.negSucc 1005636432702, Int.negSucc 958866600316, Int.negSucc 277988390426, Int.ofNat 347973229137, Int.ofNat 628039763807,
    Int.ofNat 572061319031, Int.ofNat 381501829406, Int.ofNat 207399160011, Int.ofNat 93841770154, Int.ofNat 36755007209, Int.ofNat 12544377069, Int.ofNat 3732570492, Int.ofNat 1001776288
],
  [
    Int.negSucc 157868992225173532, Int.ofNat 301692031167300642, Int.negSucc 260143612852877132, Int.ofNat 193393071614033788, Int.negSucc 106726090977948376, Int.ofNat 9558672918036425, Int.ofNat 84697746938131783, Int.negSucc 160852291011871998,
    Int.ofNat 206015035029656252, Int.negSucc 214027231900775093, Int.ofNat 188050390094388224, Int.negSucc 139687236012441331, Int.ofNat 84728021594646180, Int.negSucc 37442499638158638, Int.ofNat 6120470793691246, Int.ofNat 8259501367000716,
    Int.negSucc 10167781927210921, Int.ofNat 6033294615549132, Int.negSucc 1146390848500242, Int.negSucc 1780087377040289, Int.ofNat 2371072255789746, Int.negSucc 1501023453703817, Int.ofNat 251887258600195, Int.ofNat 640499321974873,
    Int.negSucc 902730516450640, Int.ofNat 624948594398301, Int.negSucc 107355413825641, Int.negSucc 314074052832605, Int.ofNat 432002002655740, Int.negSucc 258031561287823, Int.negSucc 22249937261622, Int.ofNat 200213052339329,
    Int.negSucc 187822540652794, Int.ofNat 51448552394887, Int.ofNat 74189248260195, Int.negSucc 101847455052052, Int.ofNat 44159124449893, Int.ofNat 25822879175823, Int.negSucc 49636350612998, Int.ofNat 24751509860483,
    Int.ofNat 10664912133642, Int.negSucc 23806974123995, Int.ofNat 11474436523183, Int.ofNat 6220358693855, Int.negSucc 11522677494884, Int.ofNat 4444353591660, Int.ofNat 4301202383348, Int.negSucc 5724795371638,
    Int.ofNat 890447825356, Int.ofNat 2986509842366, Int.negSucc 2565389766968, Int.negSucc 603521553094, Int.ofNat 1979828342719, Int.negSucc 491444282878, Int.negSucc 928623896132, Int.ofNat 704169835518,
    Int.ofNat 330041043535, Int.negSucc 639124719509, Int.negSucc 458644915353, Int.ofNat 309515566101, Int.ofNat 754659062305, Int.ofNat 2101643702, Int.negSucc 1051644293057, Int.negSucc 482635071766,
    Int.ofNat 862278719685, Int.ofNat 795037492966, Int.negSucc 356585336130, Int.negSucc 1045176457284, Int.negSucc 863590665137, Int.negSucc 173082233856, Int.ofNat 443724898635, Int.ofNat 641605317567,
    Int.ofNat 544128046823, Int.ofNat 350014670959, Int.ofNat 180795599416, Int.ofNat 79697787459, Int.ofNat 30077231078, Int.ofNat 9865227678, Int.ofNat 2885626945, Int.ofNat 723041304
],
  [
    Int.negSucc 21516676404785516, Int.ofNat 52263203224050957, Int.negSucc 78573162395198531, Int.ofNat 117785570487671620, Int.negSucc 162978653438423996, Int.ofNat 205062299384307969, Int.negSucc 234270106383388749, Int.ofNat 242564359099345412,
    Int.negSucc 226288879069973197, Int.ofNat 187896919017582706, Int.negSucc 135660246146515760, Int.ofNat 81103364913011116, Int.negSucc 35094440688282581, Int.ofNat 4333867280418036, Int.ofNat 10183266511599056, Int.negSucc 12228708703134392,
    Int.ofNat 7733847831607636, Int.negSucc 2033785954746829, Int.negSucc 1764873983183897, Int.ofNat 2918986564975887, Int.negSucc 2180704262356925, Int.ofNat 736399972599212, Int.ofNat 486624063869372, Int.negSucc 1046520249577789,
    Int.ofNat 927927089347692, Int.negSucc 393845733001399, Int.negSucc 183357397305420, Int.ofNat 495589169500067, Int.negSucc 439581951618474, Int.ofNat 141938134633332, Int.ofNat 152968127162926, Int.negSucc 259485727367808,
    Int.ofNat 162224426451009, Int.ofNat 12532777399524, Int.negSucc 119123282441000, Int.ofNat 103895002459907, Int.negSucc 18383841274780, Int.negSucc 49827161087097, Int.ofNat 54615740327598, Int.negSucc 15282506959112,
    Int.negSucc 21317058146997, Int.ofNat 26487673379756, Int.negSucc 7851740794444, Int.negSucc 9975444547321, Int.ofNat 12332913480508, Int.negSucc 3056172179070, Int.negSucc 5041793336606, Int.ofNat 5473453170334,
    Int.negSucc 996391739972, Int.negSucc 2672913791822, Int.ofNat 2289572813137, Int.negSucc 306905335794, Int.negSucc 1146556809004, Int.ofNat 1419873945679, Int.negSucc 207874874438, Int.negSucc 1036342797818,
    Int.ofNat 927057060018, Int.ofNat 81356067883, Int.negSucc 1279029792033, Int.ofNat 455130708442, Int.ofNat 1274794688989, Int.negSucc 527812582763, Int.negSucc 1241380984643, Int.ofNat 13557880740,
    Int.ofNat 913076220353, Int.ofNat 550552247077, Int.negSucc 458800877021, Int.negSucc 1109721530858, Int.negSucc 782693002705, Int.negSucc 9110423895, Int.ofNat 509024845718, Int.ofNat 646532340418,
    Int.ofNat 515799068806, Int.ofNat 311401220074, Int.ofNat 156549172137, Int.ofNat 65823331734, Int.ofNat 23946056548, Int.ofNat 7654611635, Int.ofNat 2097027844, Int.ofNat 528439313
]
]

private def c2_LHA_3_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 121719923547957023, Int.negSucc 246035669995152796, Int.ofNat 252707036338025475, Int.negSucc 260283667578685181, Int.ofNat 264122986565225165, Int.negSucc 259158778107713519, Int.ofNat 241364581486873061, Int.negSucc 209301194403140161,
    Int.ofNat 165162260443643924, Int.negSucc 114691114819755398, Int.ofNat 65717060456933752, Int.negSucc 25709503217456693, Int.negSucc 647852895125427, Int.ofNat 12767397098764903, Int.negSucc 13774406266499668, Int.ofNat 8738647562362437,
    Int.negSucc 2497687852891155, Int.negSucc 1876907770169788, Int.ofNat 3453236178142799, Int.negSucc 2843256956695289, Int.ofNat 1251085860137564, Int.ofNat 268361688612323, Int.negSucc 1129656608557234, Int.ofNat 1210498988794869,
    Int.negSucc 718663692000513, Int.ofNat 30105231930602, Int.ofNat 478445117599799, Int.negSucc 592747097401387, Int.ofNat 346970965183769, Int.ofNat 28430628180175, Int.negSucc 274362423759215, Int.ofNat 272652414438006,
    Int.negSucc 94744075075170, Int.negSucc 87905414421717, Int.ofNat 148270803960788, Int.negSucc 82752704770266, Int.negSucc 19782068092323, Int.ofNat 70669242880569, Int.negSucc 49164836593473, Int.negSucc 2973741166336,
    Int.ofNat 33310981764871, Int.negSucc 25369739214606, Int.negSucc 820087319531, Int.ofNat 16703247774887, Int.negSucc 12169744113191, Int.negSucc 1262801597544, Int.ofNat 8883695494080, Int.negSucc 5759322005411,
    Int.negSucc 1867875384130, Int.ofNat 4958851073872, Int.negSucc 2363246808230, Int.negSucc 1874755281165, Int.ofNat 2969777108739, Int.negSucc 388395011630, Int.negSucc 1829432425091, Int.ofNat 1263310717295,
    Int.ofNat 624769300766, Int.negSucc 1383451656075, Int.negSucc 266571033184, Int.ofNat 1011828890675, Int.ofNat 419802691471, Int.negSucc 602549939311, Int.negSucc 875083724147, Int.ofNat 187019003,
    Int.ofNat 980930999752, Int.ofNat 494422105214, Int.negSucc 742926052097, Int.negSucc 1116812900741, Int.negSucc 614073047808, Int.ofNat 103874406914, Int.ofNat 583833602018, Int.ofNat 643023001461,
    Int.ofNat 473268403556, Int.ofNat 276672538331, Int.ofNat 131059564332, Int.ofNat 53303044041, Int.ofNat 18695092283, Int.ofNat 5624144892, Int.ofNat 1535692925, Int.ofNat 346759204
],
  [
    Int.negSucc 130923052660825520, Int.ofNat 259975787303613689, Int.negSucc 253875220200781772, Int.ofNat 242260402766136657, Int.negSucc 223578399591740752, Int.ofNat 196785104897759456, Int.negSucc 162168981100751481, Int.ofNat 121912937441031061,
    Int.negSucc 80057705512352984, Int.ofNat 41697742064822032, Int.negSucc 11569152531553715, Int.negSucc 7445481570131844, Int.ofNat 15225962011444362, Int.negSucc 14280914573045441, Int.ofNat 8623514579748833, Int.negSucc 2213698131065126,
    Int.negSucc 2294716378688501, Int.ofNat 4004863673354196, Int.negSucc 3425007726205577, Int.ofNat 1705409864919762, Int.ofNat 56347367143057, Int.negSucc 1182033998318995, Int.ofNat 1461597521600677, Int.negSucc 1044123310390797,
    Int.ofNat 288474821788270, Int.ofNat 392712307468769, Int.negSucc 697481042716372, Int.ofNat 558625015866801, Int.negSucc 154232812476778, Int.negSucc 222695313768842, Int.ofNat 356141823606091, Int.negSucc 229244440509650,
    Int.negSucc 3392289872635, Int.ofNat 157716593280467, Int.negSucc 153008743585122, Int.ofNat 43470347933099, Int.ofNat 58225762945385, Int.negSucc 80552252415796, Int.ofNat 33925658650031, Int.ofNat 21135814156103,
    Int.negSucc 38861863830137, Int.ofNat 18496445019170, Int.ofNat 9317952758801, Int.negSucc 18373659340979, Int.ofNat 8240138594817, Int.ofNat 5199040296446, Int.negSucc 8690071056949, Int.ofNat 2824126983326,
    Int.ofNat 3181927404465, Int.negSucc 3878271563453, Int.ofNat 426486061374, Int.ofNat 1798751762443, Int.negSucc 1185677988047, Int.ofNat 25409297239, Int.ofNat 576118154201, Int.negSucc 548020471922,
    Int.ofNat 108272084438, Int.ofNat 17998765749, Int.negSucc 678817221399, Int.ofNat 556578333928, Int.ofNat 922890290044, Int.negSucc 861513925920, Int.negSucc 1130430024838, Int.ofNat 510333427688,
    Int.ofNat 1043172652696, Int.ofNat 104831492602, Int.negSucc 839654524573, Int.negSucc 1073069993171, Int.negSucc 500442388745, Int.ofNat 271157035694, Int.ofNat 630980782445, Int.ofNat 619977061446,
    Int.ofNat 434994912655, Int.ofNat 236153642837, Int.ofNat 108509912090, Int.ofNat 41996213243, Int.ofNat 13947887883, Int.ofNat 4134704929, Int.ofNat 1017705848, Int.ofNat 238323599
],
  [
    Int.ofNat 87225131599731390, Int.negSucc 171264483267397308, Int.ofNat 161710651429822543, Int.negSucc 145897825066905647, Int.ofNat 124302227826988248, Int.negSucc 98082892288659941, Int.ofNat 69290913095484001, Int.negSucc 40797180610149252,
    Int.ofNat 15840796508399827, Int.ofNat 2743168116753525, Int.negSucc 13359418297497212, Int.ofNat 16188285219602421, Int.negSucc 13125279703945768, Int.ofNat 7094305541371987, Int.negSucc 1016179126820254, Int.negSucc 3101521746223119,
    Int.ofNat 4574675263127757, Int.negSucc 3861521150611874, Int.ofNat 2008625123958795, Int.negSucc 70094103470907, Int.negSucc 1250951262296590, Int.ofNat 1690765457140778, Int.negSucc 1349427707859186, Int.ofNat 558044882291681,
    Int.ofNat 260669190913417, Int.negSucc 748075745222721, Int.ofNat 748093524979395, Int.negSucc 366658652728410, Int.negSucc 107881747162146, Int.ofNat 388468994352933, Int.negSucc 359354703117947, Int.ofNat 120561488471576,
    Int.ofNat 119526740477418, Int.negSucc 204236896402217, Int.ofNat 123946213002532, Int.ofNat 14284179378040, Int.negSucc 94477160965754, Int.ofNat 77660728673224, Int.negSucc 9376322347731, Int.negSucc 41264834826883,
    Int.ofNat 41269572068290, Int.negSucc 8713372748291, Int.negSucc 18765187388022, Int.ofNat 20691101943972, Int.negSucc 4558381661883, Int.negSucc 9272284731343, Int.ofNat 10136402654549, Int.negSucc 1994625411332,
    Int.negSucc 5210164896335, Int.ofNat 5000361589642, Int.negSucc 506513565656, Int.negSucc 2980875009503, Int.ofNat 2823806742962, Int.ofNat 246148647244, Int.negSucc 2345761563194, Int.ofNat 1291202875620,
    Int.ofNat 916534824159, Int.negSucc 1803212117351, Int.negSucc 80169113672, Int.ofNat 1573539588509, Int.negSucc 57315295036, Int.negSucc 1193161086354, Int.negSucc 441932962345, Int.ofNat 566349076089,
    Int.ofNat 852623496496, Int.ofNat 20931398632, Int.negSucc 1049508038382, Int.negSucc 1033485132319, Int.negSucc 271229600966, Int.ofNat 379175307162, Int.ofNat 667106085031, Int.ofNat 596532877150,
    Int.ofNat 381793691902, Int.ofNat 201100079973, Int.ofNat 86593741310, Int.ofNat 31962382313, Int.ofNat 10315752567, Int.ofNat 2778671507, Int.ofNat 700968135, Int.ofNat 137558250
],
  [
    Int.negSucc 36554786937220542, Int.ofNat 70686138886601931, Int.negSucc 63618658687724307, Int.ofNat 52537587351292035, Int.negSucc 38537901630345538, Int.ofNat 23176362270155409, Int.negSucc 8349672278687630, Int.negSucc 3987048600563184,
    Int.ofNat 12241695896867156, Int.negSucc 15624011273826387, Int.ofNat 14423890902363948, Int.negSucc 9964136737604897, Int.ofNat 4190676992515055, Int.ofNat 964004065751807, Int.negSucc 4180802230832151, Int.ofNat 5062107049121422,
    Int.negSucc 4051016982999739, Int.ofNat 2057735041767841, Int.negSucc 22293729758937, Int.negSucc 1395661927529576, Int.ofNat 1921245981567306, Int.negSucc 1622868718960184, Int.ofNat 803408624753462, Int.ofNat 122325486533301,
    Int.negSucc 766979812668185, Int.ofNat 910324025229265, Int.negSucc 586301446566720, Int.ofNat 52108479088053, Int.ofNat 366559186311108, Int.negSucc 465905817384163, Int.ofNat 267966481644867, Int.ofNat 30788472961694,
    Int.negSucc 217031629548982, Int.ofNat 204051309157250, Int.negSucc 60332372795483, Int.negSucc 75574879098331, Int.ofNat 111248434458431, Int.negSucc 54351460775565, Int.negSucc 22509609315490, Int.ofNat 54239001001822,
    Int.negSucc 32414257300998, Int.negSucc 7179027892191, Int.ofNat 26519323050879, Int.negSucc 16485134854880, Int.negSucc 3738068234494, Int.ofNat 13393357820999, Int.negSucc 7762845302847, Int.negSucc 3102969782756,
    Int.ofNat 7058933088962, Int.negSucc 2995653226297, Int.negSucc 2646469624588, Int.ofNat 3639802100054, Int.negSucc 406246660060, Int.negSucc 1930512843541, Int.ofNat 1290246441055, Int.ofNat 414961810542,
    Int.negSucc 1071664457948, Int.negSucc 115412767925, Int.ofNat 389531816023, Int.ofNat 436588699436, Int.ofNat 145728460218, Int.negSucc 929277544730, Int.negSucc 670350935927, Int.ofNat 886619236612,
    Int.ofNat 908183799186, Int.negSucc 441150631570, Int.negSucc 1122168566478, Int.negSucc 854686052874, Int.negSucc 132283176586, Int.ofNat 516597422012, Int.ofNat 686435645744, Int.ofNat 545950152150,
    Int.ofNat 336825209808, Int.ofNat 163334881055, Int.ofNat 67568503637, Int.ofNat 23839885992, Int.ofNat 7060456042, Int.ofNat 1920907966, Int.ofNat 409824828, Int.ofNat 88208355
],
  [
    Int.ofNat 4920309881813067, Int.negSucc 8729931199934050, Int.ofNat 5585169267845236, Int.negSucc 951029685596900, Int.negSucc 4330931232545847, Int.ofNat 9240297658461299, Int.negSucc 12763582206528210, Int.ofNat 14127859935825673,
    Int.negSucc 13027770539309917, Int.ofNat 9758282389811520, Int.negSucc 5176013584128774, Int.ofNat 462947468293354, Int.ofNat 3240435443084933, Int.negSucc 5194834224795291, Int.ofNat 5261923096494691, Int.negSucc 3867978287358705,
    Int.ofNat 1768011491083967, Int.ofNat 259231757382932, Int.negSucc 1650404404962950, Int.ofNat 2160345881619659, Int.negSucc 1846326041631515, Int.ofNat 987274143932394, Int.ofNat 20017295235077, Int.negSucc 783887456775838,
    Int.ofNat 1047620496460472, Int.negSucc 789696222937181, Int.ofNat 226136223044323, Int.ofNat 306733181500351, Int.negSucc 540213600559373, Int.ofNat 416269348155376, Int.negSucc 91864087592254, Int.negSucc 189761027669308,
    Int.ofNat 268906210811784, Int.negSucc 153325667794245, Int.negSucc 23955612988497, Int.ofNat 125284228912827, Int.negSucc 105781229576761, Int.ofNat 18258677060776, Int.ofNat 51008278671630, Int.negSucc 57370912817160,
    Int.ofNat 17947322475545, Int.ofNat 20817726901612, Int.negSucc 28496226001178, Int.ofNat 10346016333150, Int.ofNat 9424195168275, Int.negSucc 13704029100068, Int.ofNat 4726430299687, Int.ofNat 4688724960518,
    Int.negSucc 6565064119462, Int.ofNat 1788233422905, Int.ofNat 2507003807137, Int.negSucc 2833299767957, Int.ofNat 956935093682, Int.ofNat 1184093444962, Int.negSucc 1862196980343, Int.ofNat 477690058698,
    Int.ofNat 967675894227, Int.negSucc 1454362714617, Int.ofNat 31564751437, Int.ofNat 1617469016233, Int.negSucc 519340737810, Int.negSucc 1500153012908, Int.ofNat 166207438879, Int.ofNat 1040510164032,
    Int.ofNat 427807695625, Int.negSucc 555290837290, Int.negSucc 1163899897270, Int.negSucc 758907263155, Int.ofNat 117094965828, Int.ofNat 602228878940, Int.ofNat 672824554483, Int.ofNat 503763738532,
    Int.ofNat 280315297890, Int.ofNat 131404687187, Int.ofNat 50977842175, Int.ofNat 16693552756, Int.ofNat 4907096984, Int.ofNat 1142287176, Int.ofNat 263298930, Int.ofNat 42349442
],
  [
    Int.ofNat 5093631134691206, Int.negSucc 10376400231358200, Int.ofNat 10848325557003995, Int.negSucc 11337369188481690, Int.ofNat 11474213120379293, Int.negSucc 10886336101723286, Int.ofNat 9321058381944108, Int.negSucc 6755421693456635,
    Int.ofNat 3456955871447540, Int.ofNat 46030692865202, Int.negSucc 3091942980993955, Int.ofNat 5083708213177602, Int.negSucc 5683944912385718, Int.ofNat 4927344962792564, Int.negSucc 3199630997945572, Int.ofNat 1092829640080886,
    Int.ofNat 792691464494670, Int.negSucc 2020059940265250, Int.ofNat 2401305308141572, Int.negSucc 2001398731892114, Int.ofNat 1080409324043056, Int.negSucc 11180374725646, Int.negSucc 828804465431262, Int.ofNat 1173504580041850,
    Int.negSucc 968014884584443, Int.ofNat 391986136867213, Int.ofNat 227084227008596, Int.negSucc 582092796025030, Int.ofNat 548033974110321, Int.negSucc 230234754348084, Int.negSucc 125728822750589, Int.ofNat 303891965392758,
    Int.negSucc 245040049605338, Int.ofNat 52245787269190, Int.ofNat 111614642673429, Int.negSucc 147428740569777, Int.ofNat 70732640317125, Int.ofNat 28967749898656, Int.negSucc 73251922846528, Int.ofNat 47971649662435,
    Int.ofNat 4318915141795, Int.negSucc 34625007339104, Int.ofNat 27026174824365, Int.negSucc 286658513319, Int.negSucc 16976056108556, Int.ofNat 14022901090376, Int.negSucc 411265591360, Int.negSucc 9155030191832,
    Int.ofNat 7185110973056, Int.ofNat 539254075433, Int.negSucc 5212267020057, Int.ofNat 3644630199271, Int.ofNat 1154847844729, Int.negSucc 3409304768324, Int.ofNat 1313794314908, Int.ofNat 1535982521717,
    Int.negSucc 2017802861089, Int.negSucc 347714820959, Int.ofNat 1561323688162, Int.ofNat 122193582243, Int.negSucc 893173680456, Int.negSucc 627087543096, Int.ofNat 109251707685, Int.ofNat 950668158568,
    Int.ofNat 435942121071, Int.negSucc 941423811535, Int.negSucc 1185346139812, Int.negSucc 461818710947, Int.ofNat 262729926204, Int.ofNat 676257765651, Int.ofNat 658725479062, Int.ofNat 433991371961,
    Int.ofNat 234045062737, Int.ofNat 100664420675, Int.ofNat 36700027987, Int.ofNat 11686975473, Int.ofNat 2980714498, Int.ofNat 736108907, Int.ofNat 128426272, Int.ofNat 25103180
],
  [
    Int.negSucc 3085958803594676, Int.ofNat 6022440825863807, Int.negSucc 5552909119038542, Int.ofNat 4711799149785473, Int.negSucc 3453559121823002, Int.ofNat 1785041480092201, Int.ofNat 189653841471620, Int.negSucc 2250886050391862,
    Int.ofNat 4083216876711141, Int.negSucc 5344247644132425, Int.ofNat 5761574493031895, Int.negSucc 5231398480085360, Int.ofNat 3870237041556114, Int.negSucc 1999469619338460, Int.ofNat 55817985867985, Int.ofNat 1531084033073934,
    Int.negSucc 2454858201255687, Int.ofNat 2598179829730165, Int.negSucc 2044463723713082, Int.ofNat 1040702541410087, Int.ofNat 69332657972949, Int.negSucc 935946579729274, Int.ofNat 1307275775939280, Int.negSucc 1119334741505581,
    Int.ofNat 527665055588916, Int.ofNat 156000835830471, Int.negSucc 610233213581618, Int.ofNat 663165856160387, Int.negSucc 370900385382218, Int.negSucc 36785879865695, Int.ofNat 309704906590853, Int.negSucc 326419724007716,
    Int.ofNat 145541378334006, Int.ofNat 67632235243133, Int.negSucc 169410027722789, Int.ofNat 127021211326680, Int.negSucc 13953288071105, Int.negSucc 70159445312930, Int.ofNat 74938055021677, Int.negSucc 23452272554247,
    Int.negSucc 27074407451678, Int.ofNat 38925469567033, Int.negSucc 15753526027843, Int.negSucc 11609694387589, Int.ofNat 19431715952567, Int.negSucc 8218731061108, Int.negSucc 6113239869568, Int.ofNat 9731889421793,
    Int.negSucc 3396139614697, Int.negSucc 3795102965419, Int.ofNat 4682984084568, Int.negSucc 669005877572, Int.negSucc 2120622838832, Int.ofNat 1718230896865, Int.negSucc 119547520086, Int.negSucc 998377075296,
    Int.ofNat 518272436083, Int.negSucc 152680444558, Int.ofNat 44303702688, Int.ofNat 839217584183, Int.negSucc 742421985653, Int.negSucc 1227281147391, Int.ofNat 725043921050, Int.ofNat 1169438924180,
    Int.negSucc 224110663251, Int.negSucc 1069029749701, Int.negSucc 999470806944, Int.negSucc 313019741630, Int.ofNat 470600527521, Int.ofNat 721854975117, Int.ofNat 597667602179, Int.ofNat 379093715419,
    Int.ofNat 182984126852, Int.ofNat 74910730812, Int.ofNat 25940705007, Int.ofNat 7284209204, Int.ofNat 1929034443, Int.ofNat 366274495, Int.ofNat 76223859, Int.ofNat 8998780
],
  [
    Int.negSucc 1102111931729474, Int.ofNat 2329688722744202, Int.negSucc 2695664902247976, Int.ofNat 3267402377290397, Int.negSucc 3976850157287840, Int.ofNat 4715080754060339, Int.negSucc 5333518505355799, Int.ofNat 5661881378557701,
    Int.negSucc 5543815160773037, Int.ofNat 4884588296425530, Int.negSucc 3694622940221576, Int.ofNat 2110708705940115, Int.negSucc 379821611733738, Int.negSucc 1194585795896884, Int.ofNat 2328790366341956, Int.negSucc 2832839550687728,
    Int.ofNat 2658399389094985, Int.negSucc 1911281550470250, Int.ofNat 825989434452867, Int.ofNat 286633929202109, Int.negSucc 1118177507705206, Int.ofNat 1449583964352176, Int.negSucc 1230800610931151, Int.ofNat 608288606027160,
    Int.ofNat 122871781921965, Int.negSucc 644498040262901, Int.ofNat 762808156316969, Int.negSucc 496908804365781, Int.ofNat 55087576966702, Int.ofNat 297946879816520, Int.negSucc 393265950948686, Int.ofNat 241776929892378,
    Int.ofNat 4270767256759, Int.negSucc 172069342850945, Int.ofNat 179788348382493, Int.negSucc 70369581130412, Int.negSucc 49073781559152, Int.ofNat 94813159511847, Int.negSucc 58909515809066, Int.negSucc 6328269501008,
    Int.ofNat 43909518287986, Int.negSucc 35305299604535, Int.ofNat 2961051173873, Int.ofNat 20022911437443, Int.negSucc 18706682606872, Int.ofNat 2843421416632, Int.ofNat 9326353392299, Int.negSucc 9636049181822,
    Int.ofNat 1573787727445, Int.ofNat 4854677917244, Int.negSucc 4708092187543, Int.ofNat 908950780603, Int.ofNat 2575247055324, Int.negSucc 3015071244101, Int.ofNat 245658973930, Int.ofNat 2067284482476,
    Int.negSucc 1893808766277, Int.negSucc 584813755634, Int.ofNat 2103960990791, Int.negSucc 238277667135, Int.negSucc 1712010654829, Int.negSucc 17988529646, Int.ofNat 948474510667, Int.ofNat 578933887765,
    Int.negSucc 307867940385, Int.negSucc 1200901030242, Int.negSucc 940982318057, Int.ofNat 29206633394, Int.ofNat 593983894176, Int.ofNat 713768680695, Int.ofNat 552041904981, Int.ofNat 304699025228,
    Int.ofNat 141615849447, Int.ofNat 53611809962, Int.ofNat 16670152979, Int.ofNat 4740923121, Int.ofNat 983384544, Int.ofNat 217830577, Int.ofNat 27841650, Int.ofNat 4877236
]
]

private def c2_LHA_3_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 2736983013014036, Int.negSucc 5479054808008270, Int.ofNat 5481907595945241, Int.negSucc 5447004475796745, Int.ofNat 5318096650574109, Int.negSucc 5026889000580207, Int.ofNat 4505686870066755, Int.negSucc 3708517120975313,
    Int.ofNat 2632034478966229, Int.negSucc 1335458221473760, Int.negSucc 56073320406644, Int.ofNat 1363159700126373, Int.negSucc 2388599756462789, Int.ofNat 2961221701225294, Int.negSucc 2985207908013826, Int.ofNat 2469180998274252,
    Int.negSucc 1537665892418482, Int.ofNat 409427623287158, Int.ofNat 644349286498678, Int.negSucc 1366818677388721, Int.ofNat 1587977954704961, Int.negSucc 1287479918813275, Int.ofNat 616442830661767, Int.ofNat 146590462992465,
    Int.negSucc 700089627038507, Int.ofNat 850989386276539, Int.negSucc 600087639487717, Int.ofNat 135044660344879, Int.ofNat 278387081898096, Int.negSucc 443166601565983, Int.ofNat 329562383950221, Int.negSucc 67741877425501,
    Int.negSucc 155557544827213, Int.ofNat 219172893236751, Int.negSucc 129114239930462, Int.negSucc 13697936281659, Int.ofNat 100952911193572, Int.negSucc 91932947278811, Int.ofNat 22528709342737, Int.ofNat 39191110875576,
    Int.negSucc 51302914046313, Int.ofNat 21434427665679, Int.ofNat 14660136240754, Int.negSucc 26829392923219, Int.ofNat 13410125845352, Int.ofNat 5990721761862, Int.negSucc 14167038510228, Int.ofNat 7468174994673,
    Int.ofNat 3542488011040, Int.negSucc 7724884363866, Int.ofNat 3597821003361, Int.ofNat 2692642098691, Int.negSucc 4388032748075, Int.ofNat 1061968462081, Int.ofNat 2150953932417, Int.negSucc 2219733703062,
    Int.negSucc 425198952819, Int.ofNat 1593069907105, Int.ofNat 4196136740, Int.negSucc 632591826609, Int.negSucc 558743912336, Int.negSucc 284438718010, Int.ofNat 928680142598, Int.ofNat 746181685529,
    Int.negSucc 882236229664, Int.negSucc 1293818809174, Int.negSucc 555974112081, Int.ofNat 206562184435, Int.ofNat 700550356417, Int.ofNat 708428130032, Int.ofNat 461270345048, Int.ofNat 246997635184,
    Int.ofNat 102997564543, Int.ofNat 35708429553, Int.ofNat 10929252475, Int.ofNat 2487227898, Int.ofNat 586484793, Int.ofNat 81409297, Int.ofNat 15094759, Int.ofNat 990121
],
  [
    Int.negSucc 1642319525316579, Int.ofNat 3218020751186846, Int.negSucc 3015002264579562, Int.ofNat 2665756254487512, Int.negSucc 2160553137346912, Int.ofNat 1495621600696960, Int.negSucc 684733079106874, Int.negSucc 233035578957761,
    Int.ofNat 1185620322050754, Int.negSucc 2070919585365320, Int.ofNat 2767034578149384, Int.negSucc 3155443262878090, Int.ofNat 3148604435206753, Int.negSucc 2718795598853765, Int.ofNat 1916773390282725, Int.negSucc 874939923191364,
    Int.negSucc 210015317860522, Int.ofNat 1114962448372901, Int.negSucc 1643491184875842, Int.ofNat 1684631146826153, Int.negSucc 1258404317552838, Int.ofNat 526541761909956, Int.ofNat 248362409891505, Int.negSucc 793833068024725,
    Int.ofNat 935987583871077, Int.negSucc 676340593690576, Int.ofNat 189137391509420, Int.ofNat 267953698447485, Int.negSucc 485930479447931, Int.ofNat 408313978660414, Int.negSucc 141460788135356, Int.negSucc 126003833429065,
    Int.ofNat 245002542486829, Int.negSucc 186565473354110, Int.ofNat 34069737645798, Int.ofNat 90827049888918, Int.negSucc 117364841401582, Int.ofNat 57749061483972, Int.ofNat 21210093437684, Int.negSucc 58299135869065,
    Int.ofNat 41102731319495, Int.ofNat 434766215506, Int.negSucc 27199631851841, Int.ofNat 23430042460017, Int.negSucc 2627045075357, Int.negSucc 12981638448732, Int.ofNat 12214673286313, Int.negSucc 1581234363107,
    Int.negSucc 6636308393792, Int.ofNat 5992254554023, Int.negSucc 150285815179, Int.negSucc 3225498772971, Int.ofNat 2398516090360, Int.negSucc 241379956078, Int.negSucc 1473559666422, Int.ofNat 1261875429959,
    Int.negSucc 290088644949, Int.negSucc 599234074059, Int.ofNat 1316176325775, Int.negSucc 427906856861, Int.negSucc 1669852249151, Int.ofNat 608288303501, Int.ofNat 1372222212854, Int.negSucc 155149242308,
    Int.negSucc 1058435820282, Int.negSucc 1064911407218, Int.negSucc 406116991097, Int.ofNat 482495877202, Int.ofNat 770019560582, Int.ofNat 627127061338, Int.ofNat 395077807950, Int.ofNat 183468447233,
    Int.ofNat 71517010692, Int.ofNat 23628999933, Int.ofNat 5929043999, Int.ofNat 1488863125, Int.ofNat 225230234, Int.ofNat 44167275, Int.ofNat 3131611, Int.ofNat 484326
],
  [
    Int.negSucc 381725408619130, Int.ofNat 825825709037436, Int.negSucc 1009614678381967, Int.ofNat 1303983501843756, Int.negSucc 1688411636510319, Int.ofNat 2129749465297543, Int.negSucc 2580187462867203, Int.ofNat 2977140327223899,
    Int.negSucc 3247979688615165, Int.ofNat 3318970912871345, Int.negSucc 3130671180630498, Int.ofNat 2654103328417328, Int.negSucc 1908003695910976, Int.ofNat 966231915436131, Int.ofNat 42759882284580, Int.negSucc 955587966090880,
    Int.ofNat 1603444691785007, Int.negSucc 1857053047750321, Int.ofNat 1667036641618462, Int.negSucc 1095567583478942, Int.ofNat 313928136523301, Int.ofNat 437020715084156, Int.negSucc 923907771832237, Int.ofNat 1009495093407939,
    Int.negSucc 710872946978386, Int.ofNat 198109568194817, Int.ofNat 284541698364501, Int.negSucc 531552881469032, Int.ofNat 474780433369384, Int.negSucc 204111496226228, Int.negSucc 97492594166287, Int.ofNat 264241732163548,
    Int.negSucc 239275661082888, Int.ofNat 85909723338658, Int.ofNat 71197798023741, Int.negSucc 136201840997534, Int.ofNat 95370833495361, Int.negSucc 6242047541429, Int.negSucc 57627736578437, Int.ofNat 60882009217451,
    Int.negSucc 20529183568540, Int.negSucc 20615669516611, Int.ofNat 32625802809626, Int.negSucc 16047290990109, Int.negSucc 7029535910494, Int.ofNat 16296001565563, Int.negSucc 9872925130744, Int.negSucc 2348478413266,
    Int.ofNat 8574883019758, Int.negSucc 5394925370700, Int.negSucc 961154926262, Int.ofNat 4525017402482, Int.negSucc 3440501867780, Int.negSucc 773558222641, Int.ofNat 3196200169783, Int.negSucc 1932165919675,
    Int.negSucc 1327032718266, Int.ofNat 2513437178141, Int.negSucc 13807340110, Int.negSucc 1978290841575, Int.negSucc 18425723560, Int.ofNat 946738371393, Int.ofNat 567108135416, Int.negSucc 183992095881,
    Int.negSucc 1234384407047, Int.negSucc 1053434305072, Int.ofNat 41605291988, Int.ofNat 641028360317, Int.ofNat 749563624367, Int.ofNat 574027346056, Int.ofNat 301834079963, Int.ofNat 133680964161,
    Int.ofNat 47881439975, Int.ofNat 13323317506, Int.ofNat 3565885845, Int.ofNat 590183699, Int.ofNat 122324366, Int.ofNat 9403314, Int.ofNat 1530470, Int.ofNat 0
],
  [
    Int.ofNat 1622917464799296, Int.negSucc 3262001151452654, Int.ofNat 3304476252240969, Int.negSucc 3358811328446957, Int.ofNat 3399067480307264, Int.negSucc 3392670047955780, Int.ofNat 3299771413876794, Int.negSucc 3081822808215814,
    Int.ofNat 2705660696969603, Int.negSucc 2156318512826746, Int.ofNat 1443633134316745, Int.negSucc 612777922368688, Int.negSucc 256406976504100, Int.ofNat 1053630458712581, Int.negSucc 1656665870396517, Int.ofNat 1956199765245340,
    Int.negSucc 1887494670017923, Int.ofNat 1458711462771298, Int.negSucc 764392078984220, Int.negSucc 23032832442427, Int.ofNat 694932441789571, Int.negSucc 1067443065651062, Int.ofNat 1050886298581410, Int.negSucc 689131418154821,
    Int.ofNat 151454662280342, Int.ofNat 334610856694274, Int.negSucc 581562066712432, Int.ofNat 524729645526411, Int.negSucc 246267969252576, Int.negSucc 78468683643524, Int.ofNat 279657845860368, Int.negSucc 282278503399269,
    Int.ofNat 132831796352717, Int.ofNat 47315759565021, Int.negSucc 146818526168539, Int.ofNat 128137870621839, Int.negSucc 36364910881255, Int.negSucc 49702999222332, Int.ofNat 75766349780355, Int.negSucc 42064797276821,
    Int.negSucc 9441591053026, Int.ofNat 37507495497759, Int.negSucc 29088325799670, Int.ofNat 1463008833706, Int.ofNat 17798720253062, Int.negSucc 17077368658358, Int.ofNat 2925097703059, Int.ofNat 9207062869109,
    Int.negSucc 9595585357501, Int.ofNat 1584571425023, Int.ofNat 5340937615005, Int.negSucc 5171033325546, Int.ofNat 77087320202, Int.ofNat 3221715348482, Int.negSucc 2429996247401, Int.negSucc 729764780008,
    Int.ofNat 1957542540936, Int.negSucc 221225125663, Int.negSucc 685903013227, Int.negSucc 298977030901, Int.negSucc 479429227945, Int.ofNat 833163694107, Int.ofNat 945855127844, Int.negSucc 923008658386,
    Int.negSucc 1414244386743, Int.negSucc 534413237868, Int.ofNat 252186435008, Int.ofNat 754628988105, Int.ofNat 745449249018, Int.ofNat 455914805283, Int.ofNat 232554658040, Int.ofNat 90838915244,
    Int.ofNat 28219201997, Int.ofNat 8060260445, Int.ofNat 1465952572, Int.ofNat 321004786, Int.ofNat 26841044, Int.ofNat 4591412, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1410745369931200, Int.ofNat 2793708117070801, Int.negSucc 2707463263043745, Int.ofNat 2554761228994052, Int.negSucc 2324006019140090, Int.ofNat 2003104010155232, Int.negSucc 1583276245704547, Int.ofNat 1064512454039035,
    Int.negSucc 460534449524008, Int.negSucc 196081165740934, Int.ofNat 852474955349661, Int.negSucc 1437147101637132, Int.ofNat 1868895161278681, Int.negSucc 2070667955522426, Int.ofNat 1989516539016820, Int.negSucc 1616466731320162,
    Int.ofNat 1001780324519956, Int.negSucc 257468456573424, Int.negSucc 459379334228706, Int.ofNat 982273972331067, Int.negSucc 1185847576107321, Int.ofNat 1031996508420557, Int.negSucc 594405042886264, Int.ofNat 41392782882225,
    Int.ofNat 422832706505957, Int.negSucc 638405973319052, Int.ofNat 558385958344185, Int.negSucc 264469454325809, Int.negSucc 75722026314832, Int.ofNat 297122791414630, Int.negSucc 318539369609227, Int.ofNat 173558142161842,
    Int.ofNat 21968183250530, Int.negSucc 150043405123790, Int.ofNat 155328120696493, Int.negSucc 67883315592329, Int.negSucc 33699917003692, Int.ofNat 82688690102177, Int.negSucc 62395280461994, Int.ofNat 7253862469122,
    Int.ofNat 34779694537397, Int.negSucc 38694104005007, Int.ofNat 13204111913861, Int.ofNat 13395412903026, Int.negSucc 20876852509050, Int.ofNat 9557372621714, Int.ofNat 5283000089430, Int.negSucc 10783242069592,
    Int.ofNat 5501015517419, Int.ofNat 2682588259925, Int.negSucc 5275545630175, Int.ofNat 2365228782656, Int.ofNat 852707137853, Int.negSucc 2430630677273, Int.ofNat 1567328676250, Int.ofNat 237115451605,
    Int.negSucc 1335749836882, Int.ofNat 1412869614609, Int.ofNat 14646932694, Int.negSucc 2011190050558, Int.ofNat 538245765641, Int.ofNat 1616064758436, Int.negSucc 255574578794, Int.negSucc 1179943790438,
    Int.negSucc 1048191207075, Int.negSucc 375320082346, Int.ofNat 572010183489, Int.ofNat 839198489738, Int.ofNat 626501252468, Int.ofNat 374887614321, Int.ofNat 161060308894, Int.ofNat 56307555744,
    Int.ofNat 17196700048, Int.ofNat 3453977034, Int.ofNat 798875872, Int.ofNat 72919907, Int.ofNat 13094029, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 219100161013525, Int.negSucc 398412343043191, Int.ofNat 279062658863932, Int.negSucc 83045054620702, Int.negSucc 184934650451758, Int.ofNat 513868547674237, Int.negSucc 886660952307624, Int.ofNat 1275466986347426,
    Int.negSucc 1643547453809477, Int.ofNat 1943684244936882, Int.negSucc 2125398680571435, Int.ofNat 2139849152285734, Int.negSucc 1953763071573801, Int.ofNat 1559090999917537, Int.negSucc 986376993434658, Int.ofNat 307351929770251,
    Int.ofNat 368935578705272, Int.negSucc 915753289395891, Int.ofNat 1219089383678136, Int.negSucc 1212723939534608, Int.ofNat 909072528578729, Int.negSucc 404960109463725, Int.negSucc 137316666987714, Int.ofNat 544826204916399,
    Int.negSucc 694620357194026, Int.ofNat 566030772188002, Int.negSucc 248204497444437, Int.negSucc 100556930548487, Int.ofNat 325770867862154, Int.negSucc 351000618270620, Int.ofNat 204623616570633, Int.ofNat 3799981626116,
    Int.negSucc 153880611549820, Int.ofNat 180133427432931, Int.negSucc 99065981668066, Int.negSucc 14752628950109, Int.ofNat 85559327095360, Int.negSucc 82329757489962, Int.ofNat 28191347590878, Int.ofNat 27016370325723,
    Int.negSucc 46340754549231, Int.ofNat 27866247071635, Int.ofNat 3986682645322, Int.negSucc 22614224615089, Int.ofNat 18160741784533, Int.negSucc 2073816624380, Int.negSucc 10197840698283, Int.ofNat 10850011373033,
    Int.negSucc 2514961563292, Int.negSucc 4945404981012, Int.ofNat 5958345351806, Int.negSucc 2210083478114, Int.negSucc 2694361277992, Int.ofNat 4039917083413, Int.negSucc 1271010783558, Int.negSucc 2355651031000,
    Int.ofNat 2811240047769, Int.ofNat 360604225752, Int.negSucc 2461241420965, Int.ofNat 82272764060, Int.ofNat 1207666754704, Int.ofNat 393945557260, Int.negSucc 275731981851, Int.negSucc 1265921560645,
    Int.negSucc 1077975579400, Int.ofNat 176903950050, Int.ofNat 763238156625, Int.ofNat 771459965619, Int.ofNat 556282442381, Int.ofNat 266169801814, Int.ofNat 105745645682, Int.ofNat 34624062906,
    Int.ofNat 7723402933, Int.ofNat 1886842204, Int.ofNat 188755738, Int.ofNat 35540936, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 872576848456831, Int.negSucc 1765268712128495, Int.ofNat 1822676667634507, Int.negSucc 1909862942856219, Int.ofNat 2013161901668948, Int.negSucc 2113851620058049, Int.ofNat 2187486311322935, Int.negSucc 2206001133121494,
    Int.ofNat 2139984954208128, Int.negSucc 1963226464756746, Int.ofNat 1659123465364665, Int.negSucc 1226827464472230, Int.ofNat 688933954185978, Int.negSucc 93177762642458, Int.negSucc 487110841584858, Int.ofNat 965081062340435,
    Int.negSucc 1254662621504636, Int.ofNat 1296602375768589, Int.negSucc 1078198237098853, Int.ofNat 650115175017732, Int.negSucc 121216494069344, Int.negSucc 364902041577483, Int.ofNat 673220142767807, Int.negSucc 725334034649836,
    Int.ofNat 530639834343391, Int.negSucc 187729345127989, Int.negSucc 155792575126776, Int.ofNat 364459542986286, Int.negSucc 374558006167853, Int.ofNat 218258663707440, Int.ofNat 87275249734, Int.negSucc 162888824037741,
    Int.ofNat 200954391074704, Int.negSucc 123916915188864, Int.ofNat 862068133026, Int.ofNat 87435819550983, Int.negSucc 99009424492638, Int.ofNat 47861010572277, Int.ofNat 17907181947958, Int.negSucc 51884708703159,
    Int.ofNat 41301388222999, Int.negSucc 6436212042270, Int.negSucc 22442258295056, Int.ofNat 25961849485723, Int.negSucc 9589211492205, Int.negSucc 8655989508386, Int.ofNat 14895465518102, Int.negSucc 7396982262762,
    Int.negSucc 3877213937714, Int.ofNat 8462198471428, Int.negSucc 4423134582963, Int.negSucc 2441179381583, Int.ofNat 4739767494274, Int.negSucc 2079109839190, Int.negSucc 1810877120050, Int.ofNat 2664536340509,
    Int.negSucc 167429127578, Int.negSucc 1304288355814, Int.ofNat 52061981632, Int.negSucc 287280290273, Int.ofNat 639250843639, Int.ofNat 974379429769, Int.negSucc 1054765603885, Int.negSucc 1558744489609,
    Int.negSucc 368684929428, Int.ofNat 436160416288, Int.ofNat 828059702983, Int.ofNat 751659862002, Int.ofNat 408387198069, Int.ofNat 186617989131, Int.ofNat 65754553410, Int.ofNat 16395862711,
    Int.ofNat 4231898469, Int.ofNat 466016254, Int.ofNat 91916214, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1058685639366711, Int.ofNat 2107922009934967, Int.negSucc 2077145810179185, Int.ofNat 2019284981972351, Int.negSucc 1924619603510404, Int.ofNat 1781968227349387, Int.negSucc 1579403279688017, Int.ofNat 1308071414563544,
    Int.negSucc 964554612565121, Int.ofNat 555436154676896, Int.negSucc 99948549127656, Int.negSucc 367750284388761, Int.ofNat 799690843053355, Int.negSucc 1139212922270118, Int.ofNat 1330059645048854, Int.negSucc 1330552741063349,
    Int.ofNat 1127266935956164, Int.negSucc 747782800807350, Int.ofNat 262559318372692, Int.ofNat 223959178364589, Int.negSucc 597965877082597, Int.ofNat 769492643681518, Int.negSucc 704004351850850, Int.ofNat 440922896929609,
    Int.negSucc 83282765915537, Int.negSucc 235836280826529, Int.ofNat 406489415061939, Int.negSucc 385427340219427, Int.ofNat 212297900791463, Int.ofNat 11376636601489, Int.negSucc 176708205721396, Int.ofNat 217303793090260,
    Int.negSucc 140821017595681, Int.ofNat 12550804937310, Int.ofNat 87609635548640, Int.negSucc 110829124836843, Int.ofNat 64230537988312, Int.ofNat 7041472675965, Int.negSucc 52911791626951, Int.ofNat 51240109051933,
    Int.negSucc 17044949600505, Int.negSucc 18218103442618, Int.ofNat 29892260000418, Int.negSucc 16684891272524, Int.negSucc 4445571620436, Int.ofNat 15361427234625, Int.negSucc 11095166810826, Int.negSucc 341194122105,
    Int.ofNat 7891662576145, Int.negSucc 6228503894147, Int.negSucc 122379922651, Int.ofNat 3415426230438, Int.negSucc 3000187566394, Int.ofNat 608845883068, Int.ofNat 1514178797317, Int.negSucc 1778528082745,
    Int.ofNat 804019009947, Int.ofNat 607143656895, Int.negSucc 2089450106033, Int.ofNat 408062726503, Int.ofNat 1903966502220, Int.negSucc 506167056642, Int.negSucc 1492720324536, Int.negSucc 906078318985,
    Int.negSucc 159963632323, Int.ofNat 729316808545, Int.ofNat 907613656116, Int.ofNat 578332807517, Int.ofNat 308743222581, Int.ofNat 117676495236, Int.ofNat 33049021045, Int.ofNat 9017092556,
    Int.ofNat 1098379236, Int.ofNat 226726664, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r0_e0_p4 : List (List Int) := [
  [
    Int.ofNat 379995020988879, Int.negSucc 736221920466613, Int.ofNat 664076343723780, Int.negSucc 543889512649338, Int.ofNat 375394908030616, Int.negSucc 161485251276796, Int.negSucc 92610342627814, Int.ofNat 375339866034279,
    Int.negSucc 669490753760607, Int.ofNat 949733942563071, Int.negSucc 1184966170264127, Int.ofNat 1340132401803213, Int.negSucc 1382100215369510, Int.ofNat 1287164820045331, Int.negSucc 1048788071274048, Int.ofNat 686427845931391,
    Int.negSucc 246571717654999, Int.negSucc 198025560755444, Int.ofNat 564310412191435, Int.negSucc 775217190603229, Int.ofNat 786900492036003, Int.negSucc 603858067308762, Int.ofNat 286873296032793, Int.ofNat 62406743146604,
    Int.negSucc 333437660771050, Int.ofNat 444784504552319, Int.negSucc 378695570143105, Int.ofNat 184206769070320, Int.ofNat 40982880873652, Int.negSucc 198721427278511, Int.ofNat 232632159642778, Int.negSucc 151439849084240,
    Int.ofNat 18460101361910, Int.ofNat 89335511407047, Int.negSucc 121664385710658, Int.ofNat 79386475207009, Int.negSucc 4786478162608, Int.negSucc 51185164483139, Int.ofNat 60108492351138, Int.negSucc 29283551869818,
    Int.negSucc 10610826642222, Int.ofNat 31195088672129, Int.negSucc 24809583894085, Int.ofNat 3147114873745, Int.ofNat 13507212399118, Int.negSucc 15040820318359, Int.ofNat 5662950906899, Int.ofNat 5138283576301,
    Int.negSucc 8627122898272, Int.ofNat 4188541085098, Int.ofNat 1505746816482, Int.negSucc 4662094665821, Int.ofNat 3520390813706, Int.ofNat 493301546502, Int.negSucc 3463293139718, Int.ofNat 2540774821087,
    Int.ofNat 1147748686585, Int.negSucc 3063560585979, Int.ofNat 78936944772, Int.ofNat 1841468873765, Int.ofNat 65164076464, Int.negSucc 712728537219, Int.negSucc 1229031358892, Int.negSucc 925817037458,
    Int.ofNat 434941972746, Int.ofNat 943256289640, Int.ofNat 749108383685, Int.ofNat 477110057184, Int.ofNat 198173236896, Int.ofNat 63248090720, Int.ofNat 18257713019, Int.ofNat 2473572058,
    Int.ofNat 533904725, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 432033715169871, Int.negSucc 879512767481166, Int.ofNat 925383823277337, Int.negSucc 996922174171528, Int.ofNat 1088106886779174, Int.negSucc 1187934852843183, Int.ofNat 1283747455544437, Int.negSucc 1357782949405845,
    Int.ofNat 1391914436509949, Int.negSucc 1365580568364273, Int.ofNat 1262896684796628, Int.negSucc 1072550307304870, Int.ofNat 796407568071280, Int.negSucc 449527442264427, Int.ofNat 65700109769690, Int.ofNat 307391035122220,
    Int.negSucc 612315481205073, Int.ofNat 794955827330109, Int.negSucc 818564020351967, Int.ofNat 677171374049342, Int.negSucc 405040111776682, Int.ofNat 71208111738817, Int.ofNat 233690055905519, Int.negSucc 427192402452373,
    Int.ofNat 460615178936588, Int.negSucc 340363953704977, Int.ofNat 126054061897772, Int.ofNat 91997413527601, Int.negSucc 229404099638755, Int.ofNat 244020279449350, Int.negSucc 151316197611969, Int.ofNat 12594744604592,
    Int.ofNat 98016936230363, Int.negSucc 133161878599971, Int.ofNat 91615027985682, Int.negSucc 12619836999272, Int.negSucc 51457580130347, Int.ofNat 68986678501538, Int.negSucc 41199620253325, Int.negSucc 3610593063140,
    Int.ofNat 32668484340910, Int.negSucc 32933372481012, Int.ofNat 11317043450784, Int.ofNat 11579130061547, Int.negSucc 19333184287328, Int.ofNat 11560736156711, Int.ofNat 2372821448677, Int.negSucc 10790663236946,
    Int.ofNat 8309054966477, Int.negSucc 37225576735, Int.negSucc 6106322842953, Int.ofNat 5247106663619, Int.negSucc 128298105335, Int.negSucc 3756595305485, Int.ofNat 3091509614890, Int.ofNat 724498648438,
    Int.negSucc 2535675165716, Int.ofNat 224751659706, Int.ofNat 571494659442, Int.ofNat 302160911506, Int.ofNat 616129801780, Int.negSucc 1189699321941, Int.negSucc 1625378091756, Int.negSucc 32754648748,
    Int.ofNat 766741865817, Int.ofNat 874448784643, Int.ofNat 684862767810, Int.ofNat 313375554870, Int.ofNat 114881679905, Int.ofNat 35132794604, Int.ofNat 5326701489, Int.ofNat 1201285632,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 682664513256895, Int.ofNat 1362645570954355, Int.negSucc 1353260882301133, Int.ofNat 1333470861019322, Int.negSucc 1297306325330833, Int.ofNat 1237141142437295, Int.negSucc 1144637185608129, Int.ofNat 1011820602533783,
    Int.negSucc 833322636859929, Int.ofNat 607823835619572, Int.negSucc 341273292942003, Int.ofNat 47497391362166, Int.ofNat 249581591019293, Int.negSucc 518780438059952, Int.ofNat 723598752120393, Int.negSucc 830437472317608,
    Int.ofNat 815457407492256, Int.negSucc 674593853937311, Int.ofNat 428899754425687, Int.negSucc 125265945933176, Int.negSucc 170556178091381, Int.ofNat 390425637257527, Int.negSucc 482248764377399, Int.ofNat 429905282621507,
    Int.negSucc 260424028081985, Int.ofNat 38189250636630, Int.ofNat 156446578635129, Int.negSucc 258978929518281, Int.ofNat 243327858251215, Int.negSucc 134947266307283, Int.negSucc 6184490489960, Int.ofNat 112559287915377,
    Int.negSucc 141993134143046, Int.ofNat 96820195563456, Int.negSucc 14198916611744, Int.negSucc 54287199543574, Int.ofNat 75537770418078, Int.negSucc 49332675126417, Int.ofNat 1307972498931, Int.ofNat 33752192999351,
    Int.negSucc 38377676668820, Int.ofNat 17468639050229, Int.ofNat 9097487386433, Int.negSucc 21728233390711, Int.ofNat 15566384526927, Int.negSucc 243860601213, Int.negSucc 10726675584123, Int.ofNat 10456681449543,
    Int.negSucc 2040872304856, Int.negSucc 5594653239724, Int.ofNat 5595641494654, Int.negSucc 1283837746199, Int.negSucc 2165125269805, Int.ofNat 2839483488480, Int.negSucc 1043793106447, Int.negSucc 841924381463,
    Int.ofNat 1081625090177, Int.negSucc 1409052622839, Int.ofNat 85023693318, Int.ofNat 1965856043370, Int.negSucc 812055351057, Int.negSucc 1936267204320, Int.negSucc 568464311331, Int.ofNat 310625194499,
    Int.ofNat 895520691407, Int.ofNat 905128458263, Int.ofNat 463874074743, Int.ofNat 197912883872, Int.ofNat 64241032374, Int.ofNat 10976566624, Int.ofNat 2584584239, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 303607731173519, Int.negSucc 593870637456147, Int.ofNat 553613118393391, Int.negSucc 485766705833758, Int.ofNat 389821653174638, Int.negSucc 265777628400667, Int.ofNat 115547967420068, Int.ofNat 56786685106558,
    Int.negSucc 242930011474112, Int.ofNat 431124981057130, Int.negSucc 604241912036331, Int.ofNat 743018267084744, Int.negSucc 825523600690854, Int.ofNat 833953352216828, Int.negSucc 755729922385124, Int.ofNat 592159955159405,
    Int.negSucc 358307106729650, Int.ofNat 87437584627826, Int.ofNat 175589652700457, Int.negSucc 380579479235883, Int.ofNat 485335609237593, Int.negSucc 469260123978908, Int.ofNat 340674440571222, Int.negSucc 141409650304072,
    Int.negSucc 67879735400562, Int.ofNat 221611919804987, Int.negSucc 276985108187359, Int.ofNat 226523246093765, Int.negSucc 102969079806286, Int.negSucc 34723513973051, Int.ofNat 129404195279463, Int.negSucc 147360593843520,
    Int.ofNat 95498916270843, Int.negSucc 11315152157415, Int.negSucc 57950838099223, Int.ofNat 79981283075047, Int.negSucc 54425805082522, Int.ofNat 5788561817641, Int.ofNat 32991891554993, Int.negSucc 41651937261945,
    Int.ofNat 22729001127728, Int.ofNat 4656116981127, Int.negSucc 21339800545710, Int.ofNat 18910387914322, Int.negSucc 4315891808826, Int.negSucc 8250999567870, Int.ofNat 11355365139254, Int.negSucc 5599218826275,
    Int.negSucc 2812335397722, Int.ofNat 5786497178315, Int.negSucc 3796674041830, Int.ofNat 293750819441, Int.ofNat 2791790674378, Int.negSucc 3418240025486, Int.ofNat 941374971944, Int.ofNat 2185738285580,
    Int.negSucc 3109576428015, Int.negSucc 297328487381, Int.ofNat 2644699279430, Int.negSucc 330182902138, Int.negSucc 1578548123022, Int.negSucc 1002268297508, Int.negSucc 420405405433, Int.ofNat 759173178630,
    Int.ofNat 1084883836222, Int.ofNat 639841804951, Int.ofNat 323023009230, Int.ofNat 111579425258, Int.ofNat 21658892777, Int.ofNat 5321202845, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 222542247565314, Int.negSucc 454432182384328, Int.ofNat 482997877857770, Int.negSucc 527682063270168, Int.ofNat 586160426869800, Int.negSucc 652170297268286, Int.ofNat 719685214090280, Int.negSucc 778724336478611,
    Int.ofNat 819557479380584, Int.negSucc 829948388351643, Int.ofNat 799603867540921, Int.negSucc 719701148558363, Int.ofNat 587053984266855, Int.negSucc 405712099053317, Int.ofNat 188654182520215, Int.ofNat 40697407036443,
    Int.negSucc 252748837769852, Int.ofNat 413152670428918, Int.negSucc 494186881679910, Int.ofNat 478211679050658, Int.negSucc 369665947378441, Int.ofNat 193100662526303, Int.ofNat 6468912288962, Int.negSucc 177083297232690,
    Int.ofNat 273993697439548, Int.negSucc 274629158819732, Int.ofNat 189111048769643, Int.negSucc 55295160267795, Int.negSucc 72815678597054, Int.ofNat 148332057964367, Int.negSucc 149812169581030, Int.ofNat 88570262335678,
    Int.negSucc 2654931274576, Int.negSucc 64632045387870, Int.ofNat 85370703291888, Int.negSucc 58653695029741, Int.ofNat 8854921495239, Int.ofNat 32715542844470, Int.negSucc 45674521380828, Int.ofNat 28739935200277,
    Int.negSucc 194876644897, Int.negSucc 20603690568505, Int.ofNat 23174735264926, Int.negSucc 9842414030366, Int.negSucc 5560581753972, Int.ofNat 12823303267062, Int.negSucc 9957436788343, Int.ofNat 511924036417,
    Int.ofNat 6584512463914, Int.negSucc 6998605296898, Int.ofNat 2176353540869, Int.ofNat 3298526461828, Int.negSucc 5038330773999, Int.ofNat 1942430021750, Int.ofNat 2592577823354, Int.negSucc 3679444926059,
    Int.negSucc 274931429523, Int.ofNat 2170327162349, Int.negSucc 88366667123, Int.negSucc 480452938793, Int.negSucc 1166796449706, Int.negSucc 1308425406717, Int.ofNat 445262071733, Int.ofNat 1145711935216,
    Int.ofNat 816795568685, Int.ofNat 498638082238, Int.ofNat 183962929931, Int.ofNat 40947840491, Int.ofNat 10490371325, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 402346667517211, Int.ofNat 803522582362746, Int.negSucc 800001600572953, Int.ofNat 791421050458241, Int.negSucc 775254105327297, Int.ofNat 746556173605392, Int.negSucc 701326564201067, Int.ofNat 634049128881681,
    Int.negSucc 541783609837472, Int.ofNat 421909620896905, Int.negSucc 276767112790233, Int.ofNat 111314707423977, Int.ofNat 62786316576381, Int.negSucc 230484802346024, Int.ofNat 371798663312821, Int.negSucc 466943992091075,
    Int.ofNat 498666897747953, Int.negSucc 457998222329489, Int.ofNat 348376463674848, Int.negSucc 187286730987245, Int.ofNat 6232901891453, Int.ofNat 156565330420760, Int.negSucc 263947345465064, Int.ofNat 291995236834080,
    Int.negSucc 238400106547619, Int.ofNat 124420702239845, Int.ofNat 8902077071975, Int.negSucc 116965854549731, Int.ofNat 165025072481922, Int.negSucc 143802107675446, Int.ofNat 71670302575285, Int.ofNat 15081281124749,
    Int.negSucc 76431173111491, Int.ofNat 90732750320485, Int.negSucc 59718170910075, Int.ofNat 6883984163839, Int.ofNat 36093412690150, Int.negSucc 50459323740787, Int.ofNat 33656636709986, Int.negSucc 2439459444860,
    Int.negSucc 21734806625705, Int.ofNat 27273236447829, Int.negSucc 14397704528019, Int.negSucc 4240404298237, Int.ofNat 14882537326852, Int.negSucc 13092850103633, Int.ofNat 2643507075656, Int.ofNat 7118949311879,
    Int.negSucc 9162204357672, Int.ofNat 3178828948706, Int.ofNat 3507423889377, Int.negSucc 5130486316018, Int.ofNat 2273010466833, Int.ofNat 1618992388778, Int.negSucc 3018590596611, Int.ofNat 589982649172,
    Int.ofNat 604431823657, Int.negSucc 323229846920, Int.ofNat 1107815263251, Int.negSucc 993913134194, Int.negSucc 2115238436969, Int.negSucc 6781936237, Int.ofNat 996385821829, Int.ofNat 954666971303,
    Int.ofNat 726124595424, Int.ofNat 287592554028, Int.ofNat 74215065342, Int.ofNat 19815145836, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 176960306714567, Int.negSucc 346571097217468, Int.ofNat 324810575136321, Int.negSucc 287838474643508, Int.ofNat 235747807786146, Int.negSucc 167981276171633, Int.ofNat 85783233734351, Int.ofNat 9464869885875,
    Int.negSucc 113356812128262, Int.ofNat 220628135520457, Int.negSucc 322266263625820, Int.ofNat 408710083951406, Int.negSucc 467819652882336, Int.ofNat 489378064344331, Int.negSucc 464668438689893, Int.ofNat 391260500845765,
    Int.negSucc 273730750392651, Int.ofNat 125566828466822, Int.ofNat 31031972499374, Int.negSucc 169987524314693, Int.ofNat 263811397725289, Int.negSucc 294730949549009, Int.ofNat 256086055240765, Int.negSucc 161176768756345,
    Int.ofNat 36933340664629, Int.ofNat 79625669709326, Int.negSucc 154314567593005, Int.ofNat 168387953995832, Int.negSucc 122696437337101, Int.ofNat 42156912325681, Int.ofNat 39451920703258, Int.negSucc 89270087967162,
    Int.ofNat 91546253705063, Int.negSucc 54074151093645, Int.negSucc 421106586024, Int.ofNat 41951827136492, Int.negSucc 53362140021276, Int.ofNat 34878888189152, Int.negSucc 1981146122703, Int.negSucc 23628626744980,
    Int.ofNat 29320319658905, Int.negSucc 16470900363110, Int.negSucc 3311971931708, Int.ofNat 15794729224603, Int.negSucc 14374757144085, Int.ofNat 3910196563970, Int.ofNat 6083771377796, Int.negSucc 9432814540832,
    Int.ofNat 4338691830810, Int.ofNat 2285803975187, Int.negSucc 4234831760420, Int.ofNat 2851750634991, Int.negSucc 499996424538, Int.negSucc 1849501251071, Int.ofNat 2184617590459, Int.negSucc 1405288778388,
    Int.negSucc 952512034004, Int.ofNat 2646374791863, Int.negSucc 590504520882, Int.negSucc 2532334282988, Int.negSucc 487906983342, Int.ofNat 559428725204, Int.ofNat 1003146093733, Int.ofNat 993610932859,
    Int.ofNat 425610860880, Int.ofNat 129014956245, Int.ofNat 35881480297, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 132860376425068, Int.negSucc 270727555611013, Int.ofNat 285644268059625, Int.negSucc 309268570772810, Int.ofNat 339982307181501, Int.negSucc 375078228986405, Int.ofNat 410933097186408, Int.negSucc 443127996276021,
    Int.ofNat 465923815708460, Int.negSucc 473875204608991, Int.ofNat 460480928754671, Int.negSucc 421883681795427, Int.ofNat 354432360692571, Int.negSucc 260394824511588, Int.ofNat 143755869718223, Int.negSucc 16585333683248,
    Int.negSucc 107851534089351, Int.ofNat 210487064700677, Int.negSucc 275787172179902, Int.ofNat 290450859725921, Int.negSucc 251560411884782, Int.ofNat 166883739556499, Int.negSucc 55196775608076, Int.negSucc 55531085878842,
    Int.ofNat 138602410842663, Int.negSucc 172065718758907, Int.ofNat 151243579694201, Int.negSucc 86814342341569, Int.ofNat 4580269162625, Int.ofNat 64545943029967, Int.negSucc 97788821529465, Int.ofNat 86470852793602,
    Int.negSucc 42629407181331, Int.negSucc 10281476461661, Int.ofNat 47440038065959, Int.negSucc 54163917841442, Int.ofNat 33304815775756, Int.negSucc 835241335241, Int.negSucc 24591421910712, Int.ofNat 30100005202907,
    Int.negSucc 17529793403765, Int.negSucc 1457692697010, Int.ofNat 15038252360579, Int.negSucc 15397545611516, Int.ofNat 5919784926989, Int.ofNat 3759757117464, Int.negSucc 8892324006327, Int.ofNat 6572970571420,
    Int.negSucc 350096452682, Int.negSucc 3621106918566, Int.ofNat 4377340594713, Int.negSucc 2699010589420, Int.negSucc 1118546770776, Int.ofNat 3792099289919, Int.negSucc 2975816737626, Int.negSucc 1537250738942,
    Int.ofNat 3516641524218, Int.negSucc 233661742449, Int.negSucc 2288568473698, Int.negSucc 840822116167, Int.negSucc 192203229234, Int.ofNat 915028576475, Int.ofNat 1269877070314, Int.ofNat 594811176329,
    Int.ofNat 215216770264, Int.ofNat 62320465780, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 224376768228273, Int.ofNat 447548232301674, Int.negSucc 445102079113949, Int.ofNat 438917537560416, Int.negSucc 428906100993748, Int.ofNat 411521598476130, Int.negSucc 385890308895923, Int.ofNat 348277287038638,
    Int.negSucc 298170175779108, Int.ofNat 233372385075107, Int.negSucc 155645004721960, Int.ofNat 66688643627622, Int.ofNat 27556766825791, Int.negSucc 119978429940378, Int.ofNat 200662196596606, Int.negSucc 259071603249061,
    Int.ofNat 286052060028166, Int.negSucc 274754033658469, Int.ofNat 225364538803771, Int.negSucc 143414107387667, Int.ofNat 43695134479197, Int.ofNat 55365297464816, Int.negSucc 132441256801907, Int.ofNat 170841598248427,
    Int.negSucc 163056472224518, Int.ofNat 113291056649239, Int.negSucc 39184548088528, Int.negSucc 35713987908424, Int.ofNat 87172040020263, Int.negSucc 100510944593190, Int.ofNat 76050957465014, Int.negSucc 27309114636269,
    Int.negSucc 22500621784173, Int.ofNat 53000241722482, Int.negSucc 54706858523122, Int.ofNat 30878954035703, Int.ofNat 1411132426353, Int.negSucc 25954727546434, Int.ofNat 31862486418074, Int.negSucc 19229133079993,
    Int.ofNat 178505440277, Int.ofNat 14585078579804, Int.negSucc 17599496006850, Int.ofNat 8950434486684, Int.ofNat 2009913453864, Int.negSucc 9287272924307, Int.ofNat 9333453052836, Int.negSucc 2990640930003,
    Int.negSucc 3935378876404, Int.ofNat 6470986965324, Int.negSucc 3948270874185, Int.negSucc 1180638565958, Int.ofNat 4539600724403, Int.negSucc 3550156833704, Int.negSucc 1501455151214, Int.ofNat 3333299780064,
    Int.negSucc 256594735297, Int.negSucc 1282037557012, Int.negSucc 916511313558, Int.negSucc 1199819899871, Int.ofNat 666212125737, Int.ofNat 1500768635995, Int.ofNat 782171711013, Int.ofNat 344653781523,
    Int.ofNat 103867442967, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 81044226055383, Int.negSucc 158043556123178, Int.ofNat 146348392039958, Int.negSucc 126397719790216, Int.ofNat 98636087318324, Int.negSucc 62625604394714, Int.ofNat 19455318826244, Int.ofNat 30369981089420,
    Int.negSucc 84199682785394, Int.ofNat 139680802402922, Int.negSucc 191975883392336, Int.ofNat 236631126446357, Int.negSucc 267341845640733, Int.ofNat 279085974663751, Int.negSucc 267150440866784, Int.ofNat 229740307478652,
    Int.negSucc 168523626272449, Int.ofNat 89058361082372, Int.negSucc 2144116925291, Int.negSucc 79692488048104, Int.ofNat 141276102986999, Int.negSucc 171773167648301, Int.ofNat 164365307597555, Int.negSucc 121934441892263,
    Int.ofNat 55763546439761, Int.ofNat 16633426538540, Int.negSucc 74257767618175, Int.ofNat 102747388905671, Int.negSucc 94751936050347, Int.ofNat 57352081636266, Int.negSucc 6573804982825, Int.negSucc 38217765827215,
    Int.ofNat 59420440151930, Int.negSucc 53653347668694, Int.ofNat 26005038015127, Int.ofNat 7300360456510, Int.negSucc 29904324383875, Int.ofNat 34280765794258, Int.negSucc 20243245462707, Int.negSucc 727727867866,
    Int.ofNat 16291774761233, Int.negSucc 20106655061562, Int.ofNat 11213042660265, Int.ofNat 2085912508097, Int.negSucc 10914169765264, Int.ofNat 11121781807780, Int.negSucc 4205831267959, Int.negSucc 4537659678988,
    Int.ofNat 7935470068884, Int.negSucc 4150901421110, Int.negSucc 1482760017021, Int.ofNat 4061986761597, Int.negSucc 3282914565154, Int.negSucc 512142290478, Int.ofNat 2186300820117, Int.negSucc 862154006437,
    Int.ofNat 326216208484, Int.negSucc 650066229178, Int.negSucc 2302237030306, Int.ofNat 276723505811, Int.ofNat 1611118599869, Int.ofNat 962432835834, Int.ofNat 530061610472, Int.ofNat 166187908748,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 90663160211090, Int.negSucc 183811453798863, Int.ofNat 190457812443382, Int.negSucc 201377863962452, Int.ofNat 214936924450420, Int.negSucc 230526303085985, Int.ofNat 245468543509476, Int.negSucc 258424244060099,
    Int.ofNat 265673737538421, Int.negSucc 265530150188232, Int.ofNat 253936576762285, Int.negSucc 230053557711463, Int.ofNat 191254952823969, Int.negSucc 139524555148976, Int.ofNat 76057665694986, Int.negSucc 7228518624769,
    Int.negSucc 60791881201900, Int.ofNat 118505614949788, Int.negSucc 157460657501882, Int.ofNat 170863054473612, Int.negSucc 154890968090655, Int.ofNat 113090172940104, Int.negSucc 52148693993247, Int.negSucc 12984061829853,
    Int.ofNat 68756531833609, Int.negSucc 100603694613397, Int.ofNat 101916402365026, Int.negSucc 74640465004124, Int.ofNat 28158380375346, Int.ofNat 19433236979173, Int.negSucc 53799466586503, Int.ofNat 62806817047172,
    Int.negSucc 46932642222147, Int.ofNat 15781503154826, Int.ofNat 16649480394597, Int.negSucc 35145083511637, Int.ofNat 34527590432707, Int.negSucc 18006731422795, Int.negSucc 4276704493562, Int.ofNat 19260025407996,
    Int.negSucc 21022079909799, Int.ofNat 11120655464390, Int.ofNat 3186111748084, Int.negSucc 12360371374891, Int.ofNat 11303775454255, Int.negSucc 4041114031364, Int.negSucc 4312341743499, Int.ofNat 7959355509918,
    Int.negSucc 4194959257374, Int.negSucc 1082248155021, Int.ofNat 2842387896625, Int.negSucc 2933390792988, Int.ofNat 1232340968218, Int.ofNat 642874690699, Int.negSucc 1964418711426, Int.ofNat 2120494002690,
    Int.negSucc 121356374941, Int.negSucc 3253909957676, Int.negSucc 176434869050, Int.ofNat 1514620081537, Int.ofNat 1098269375962, Int.ofNat 783168151571, Int.ofNat 255361908565, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 118783470872078, Int.ofNat 236367884056698, Int.negSucc 233972591375304, Int.ofNat 228600890878390, Int.negSucc 220831504748806, Int.ofNat 208548073138660, Int.negSucc 191868207332738, Int.ofNat 168874837728020,
    Int.negSucc 139683734974128, Int.ofNat 103500455704977, Int.negSucc 61206821052737, Int.ofNat 14287116941497, Int.ofNat 34871721601314, Int.negSucc 81816142865212, Int.ofNat 122804295973188, Int.negSucc 151399972665156,
    Int.ofNat 164525932948545, Int.negSucc 157235229114881, Int.ofNat 130755297952878, Int.negSucc 86216731952837, Int.ofNat 31489151059417, Int.ofNat 24858431667398, Int.negSucc 71729212705046, Int.ofNat 99058794892239,
    Int.negSucc 102088185637543, Int.ofNat 79529052622515, Int.negSucc 39936511614651, Int.negSucc 6154344474299, Int.ofNat 43881612684055, Int.negSucc 62490795682947, Int.ofNat 58018953881514, Int.negSucc 33654882895898,
    Int.ofNat 1367717745216, Int.ofNat 25911305657990, Int.negSucc 38048209774645, Int.ofNat 31392519023239, Int.negSucc 12571744797725, Int.negSucc 8319703977567, Int.ofNat 21215176955220, Int.negSucc 20207920559460,
    Int.ofNat 9363610228236, Int.ofNat 3791986523370, Int.negSucc 12476885363781, Int.ofNat 10930928656748, Int.negSucc 3863421816586, Int.negSucc 3083477076523, Int.ofNat 7040888111079, Int.negSucc 5047241217268,
    Int.ofNat 417579048245, Int.ofNat 1889613784657, Int.negSucc 3295090910317, Int.ofNat 3045362521043, Int.negSucc 536919160593, Int.negSucc 3171061566086, Int.ofNat 3566619228056, Int.ofNat 438802607364,
    Int.negSucc 3784305351968, Int.negSucc 564272860064, Int.ofNat 1132141371493, Int.ofNat 1144427723430, Int.ofNat 1111993686516, Int.ofNat 376962817405, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24046922045354, Int.negSucc 45680304880030, Int.ofNat 39793537582285, Int.negSucc 29092673346240, Int.ofNat 15052020364309, Int.ofNat 3536312926304, Int.negSucc 24780919999349, Int.ofNat 49432290582097,
    Int.negSucc 74819080306259, Int.ofNat 100845821034110, Int.negSucc 123917146981874, Int.ofNat 142973115003158, Int.negSucc 154029808287514, Int.ofNat 155680985462615, Int.negSucc 145150714981064, Int.ofNat 122239801795259,
    Int.negSucc 87694678374830, Int.ofNat 44250512905361, Int.ofNat 2499310709208, Int.negSucc 46947080434917, Int.ofNat 80826936657755, Int.negSucc 99216415310962, Int.ofNat 97390024324111, Int.negSucc 76528626880823,
    Int.ofNat 41120197077865, Int.ofNat 269813254439, Int.negSucc 36465509726175, Int.ofNat 58850844952375, Int.negSucc 61253099497102, Int.ofNat 44854434548469, Int.negSucc 16822327270240, Int.negSucc 13082343015063,
    Int.ofNat 32772406021596, Int.negSucc 37341749674505, Int.ofNat 26384590971015, Int.negSucc 6266757205595, Int.negSucc 11823471831025, Int.ofNat 21773426596396, Int.negSucc 19291561109933, Int.ofNat 7765107123872,
    Int.ofNat 3963128222114, Int.negSucc 12008375097996, Int.ofNat 11432976759227, Int.negSucc 4651512918202, Int.negSucc 2009342975770, Int.ofNat 6598118890926, Int.negSucc 6741373535586, Int.ofNat 2370789881526,
    Int.ofNat 1958679051228, Int.negSucc 4568196929417, Int.ofNat 4153840714808, Int.negSucc 831518848057, Int.negSucc 3953957801776, Int.ofNat 4235540046216, Int.ofNat 718529832921, Int.negSucc 3687283078843,
    Int.negSucc 733797009880, Int.ofNat 415830665732, Int.ofNat 1056299785727, Int.ofNat 1517701896233, Int.ofNat 534761206087, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 61682695366956, Int.negSucc 124314342249553, Int.ofNat 126806536251571, Int.negSucc 130831845236487, Int.ofNat 135574908636275, Int.negSucc 140719307851589, Int.ofNat 144888440720049, Int.negSucc 147548750449789,
    Int.ofNat 146794686042150, Int.negSucc 142140250595620, Int.ofNat 131523702745523, Int.negSucc 115082370980720, Int.ofNat 91449587612281, Int.negSucc 62196504829963, Int.ofNat 27771668318616, Int.ofNat 8320400264515,
    Int.negSucc 43233693061887, Int.ofNat 72335334045060, Int.negSucc 91488826897473, Int.ofNat 97675771279864, Int.negSucc 88576913557597, Int.ofNat 66220623103156, Int.negSucc 33205852167880, Int.negSucc 2927904806613,
    Int.ofNat 35368175399800, Int.negSucc 56583915134139, Int.ofNat 61424006181967, Int.negSucc 50574555139909, Int.ofNat 26294184737255, Int.ofNat 1507078489207, Int.negSucc 25493073878180, Int.ofNat 37473344276278,
    Int.negSucc 34271498636387, Int.ofNat 20158175665795, Int.ofNat 116256779566, Int.negSucc 16038701484551, Int.ofNat 22498620384223, Int.negSucc 18829951292088, Int.ofNat 6501626395194, Int.ofNat 5356105863351,
    Int.negSucc 12666862966307, Int.ofNat 12746440727349, Int.negSucc 5702455906054, Int.negSucc 2432323267212, Int.ofNat 7577614581925, Int.negSucc 8277384626141, Int.ofNat 3541487308942, Int.ofNat 2952460278519,
    Int.negSucc 6171611268932, Int.ofNat 4209238816225, Int.negSucc 272704516713, Int.negSucc 3939013732864, Int.ofNat 4013376505225, Int.ofNat 455340170560, Int.negSucc 2911009785600, Int.negSucc 555121043595,
    Int.negSucc 627026344281, Int.ofNat 801865782977, Int.ofNat 1991641714634, Int.ofNat 729219826483, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 58627662415216, Int.ofNat 116381435376204, Int.negSucc 114254080767623, Int.ofNat 110160025876428, Int.negSucc 104298610664585, Int.ofNat 95924901959806, Int.negSucc 84975454771824, Int.ofNat 71005363276990,
    Int.negSucc 53850900981495, Int.ofNat 33855183035117, Int.negSucc 11034060484689, Int.negSucc 12953190917499, Int.ofNat 37658015092478, Int.negSucc 59891212213497, Int.ofNat 78868108148485, Int.negSucc 90523041096753,
    Int.ofNat 94511668363072, Int.negSucc 87755028244184, Int.ofNat 71641413291170, Int.negSucc 46521903171733, Int.ofNat 16167090484846, Int.ofNat 14625278661866, Int.negSucc 41372308092756, Int.ofNat 57406016145194,
    Int.negSucc 61579645178223, Int.ofNat 50878093947329, Int.negSucc 30310068955649, Int.ofNat 3943716854778, Int.ofNat 20402524862962, Int.negSucc 35408635849721, Int.ofNat 38795260188565, Int.negSucc 28443925262353,
    Int.ofNat 10922489827008, Int.ofNat 8022310680078, Int.negSucc 21451395370044, Int.ofNat 23639949740094, Int.negSucc 16967992225780, Int.ofNat 3716388438258, Int.ofNat 8848328708821, Int.negSucc 14768121077170,
    Int.ofNat 13235993121747, Int.negSucc 5314872914963, Int.negSucc 4433787698947, Int.ofNat 9476006304413, Int.negSucc 8567166981513, Int.ofNat 3144489359893, Int.ofNat 4036238531989, Int.negSucc 7175725940840,
    Int.ofNat 3536106448904, Int.ofNat 576293592810, Int.negSucc 3151394873990, Int.ofNat 3182747421459, Int.negSucc 426872467377, Int.negSucc 1609820201487, Int.ofNat 26480879381, Int.negSucc 1918574263152,
    Int.ofNat 374196929559, Int.ofNat 2513426986221, Int.ofNat 956088216944, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2248918880279, Int.ofNat 6092791223199, Int.negSucc 8734034355824, Int.ofNat 14487282130764, Int.negSucc 21099255121261, Int.ofNat 30488850844065, Int.negSucc 40202656576341, Int.ofNat 51839437186452,
    Int.negSucc 62684053005683, Int.ofNat 73791302769846, Int.negSucc 82304071023397, Int.ofNat 88595433691230, Int.negSucc 90163976624265, Int.ofNat 86840763977774, Int.negSucc 77458021479217, Int.ofNat 61817338446087,
    Int.negSucc 41267934148867, Int.ofNat 16215705950775, Int.ofNat 8976632561485, Int.negSucc 33231984138197, Int.ofNat 50577483935513, Int.negSucc 60384167631565, Int.ofNat 58654636325649, Int.negSucc 46970705660411,
    Int.ofNat 26914817751273, Int.negSucc 2547130351978, Int.negSucc 19404660881011, Int.ofNat 35361453176483, Int.negSucc 39574607388178, Int.ofNat 33005293067538, Int.negSucc 17448758262407, Int.negSucc 1883489487859,
    Int.ofNat 17329844759235, Int.negSucc 25463804869379, Int.ofNat 22698314920787, Int.negSucc 11787009962087, Int.negSucc 1779702907630, Int.ofNat 12997339525753, Int.negSucc 16495774802134, Int.ofNat 11551044205457,
    Int.negSucc 2702792924949, Int.negSucc 6728666039134, Int.ofNat 10814444446166, Int.negSucc 7488812834236, Int.ofNat 1527165947093, Int.ofNat 4393366218744, Int.negSucc 7039101787533, Int.ofNat 2905730455535,
    Int.ofNat 993527452989, Int.negSucc 2052816299439, Int.ofNat 2312135427815, Int.negSucc 1744650236182, Int.negSucc 127153185476, Int.ofNat 954183635268, Int.negSucc 3311029986154, Int.negSucc 199503936077,
    Int.ofNat 3050898985738, Int.ofNat 1205502534408, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 41003938540715, Int.negSucc 82307151842957, Int.ofNat 82772557876352, Int.negSucc 83670582192227, Int.ofNat 84249233590562, Int.negSucc 84767507669778, Int.ofNat 84023793142543, Int.negSucc 82454554079767,
    Int.ofNat 78369267706163, Int.negSucc 72632263940795, Int.ofNat 63215858920106, Int.negSucc 51733910850278, Int.ofNat 36235320615200, Int.negSucc 19363862984108, Int.negSucc 156253858500, Int.ofNat 18718980822550,
    Int.negSucc 36473951888032, Int.ofNat 49692701253712, Int.negSucc 57601740390589, Int.ofNat 58096185913104, Int.negSucc 50571388266748, Int.ofNat 36393420764892, Int.negSucc 16461007433322, Int.negSucc 4326898671268,
    Int.ofNat 23481008966172, Int.negSucc 35806852608188, Int.ofNat 39271099653535, Int.negSucc 33328984443332, Int.ofNat 18987332812260, Int.negSucc 1744303956014, Int.negSucc 14624041634794, Int.ofNat 24303175558841,
    Int.negSucc 24768682346849, Int.ofNat 17306767999712, Int.negSucc 4054632533302, Int.negSucc 8417219333001, Int.ofNat 15451678755900, Int.negSucc 15803794511451, Int.ofNat 8129279812242, Int.ofNat 1075607982943,
    Int.negSucc 8028825030638, Int.ofNat 10591630360845, Int.negSucc 5972056653381, Int.negSucc 160328213934, Int.ofNat 3970243745129, Int.negSucc 6060208221758, Int.ofNat 2968649255268, Int.ofNat 595690261000,
    Int.negSucc 1320060715193, Int.ofNat 1988463468911, Int.negSucc 3094586952010, Int.ofNat 1096573235748, Int.ofNat 2057474200192, Int.negSucc 4607252078053, Int.negSucc 856294034872, Int.ofNat 3562532500401,
    Int.ofNat 1461992435346, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24167887953593, Int.ofNat 47385694011147, Int.negSucc 46091425682928, Int.ofNat 42836875128155, Int.negSucc 39066396273442, Int.ofNat 33220650696322, Int.negSucc 26624954880649, Int.ofNat 17982785667161,
    Int.negSucc 8519467487630, Int.negSucc 2503234624424, Int.ofNat 13946941953711, Int.negSucc 25678576792381, Int.ofNat 36710179404953, Int.negSucc 45895293908472, Int.ofNat 52636467104105, Int.negSucc 55079562556616,
    Int.ofNat 53470011498648, Int.negSucc 46173880485298, Int.ofNat 34729619810881, Int.negSucc 19001314419170, Int.ofNat 1694166039240, Int.ofNat 15131388874177, Int.negSucc 28905591683729, Int.ofNat 36376433032312,
    Int.negSucc 37272223006504, Int.ofNat 29858553267365, Int.negSucc 17246968629152, Int.ofNat 1459261343033, Int.ofNat 13242941050635, Int.negSucc 22354497037210, Int.ofNat 25018626850273, Int.negSucc 19058708241156,
    Int.ofNat 8411064497240, Int.ofNat 3492285335082, Int.negSucc 13267354197352, Int.ofNat 15407885769972, Int.negSucc 12584432425514, Int.ofNat 4524634492045, Int.ofNat 4238040870541, Int.negSucc 8325248212364,
    Int.ofNat 9197485859086, Int.negSucc 5011399325749, Int.negSucc 1023779997945, Int.ofNat 3541891650848, Int.negSucc 5158287596509, Int.ofNat 3750809449372, Int.negSucc 369169455430, Int.negSucc 1475171777977,
    Int.ofNat 2519543293313, Int.negSucc 4001635538030, Int.ofNat 1664787855531, Int.ofNat 3091400817104, Int.negSucc 5598828358614, Int.negSucc 1505610457021, Int.ofNat 4002297077400, Int.ofNat 1705657841237,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11887750450643, Int.ofNat 24557453943168, Int.negSucc 25631136079186, Int.ofNat 28198234491099, Int.negSucc 30875305016388, Int.ofNat 34795966194518, Int.negSucc 38417980674409, Int.ofNat 42760908031108,
    Int.negSucc 46126990067842, Int.ofNat 49341191133740, Int.negSucc 50689605371353, Int.ofNat 50728878927114, Int.negSucc 48092469255235, Int.ofNat 43057609109337, Int.negSucc 35202154834267, Int.ofNat 24598909314533,
    Int.negSucc 12396337296140, Int.negSucc 1448632546006, Int.ofNat 14067054709893, Int.negSucc 25679017424953, Int.ofNat 32642189764595, Int.negSucc 35636420835012, Int.ofNat 32390002140020, Int.negSucc 24241724118883,
    Int.ofNat 12440890420509, Int.ofNat 1523343019414, Int.negSucc 13021392308645, Int.ofNat 21727223777133, Int.negSucc 23337641916133, Int.ofNat 19444785837365, Int.negSucc 10790727514111, Int.negSucc 688580885223,
    Int.ofNat 9110051775547, Int.negSucc 14993582613628, Int.ofNat 13874348852688, Int.negSucc 8442323088362, Int.ofNat 1497197238132, Int.ofNat 6100556858767, Int.negSucc 8635120544223, Int.ofNat 7837575319016,
    Int.negSucc 4605466412369, Int.negSucc 1232835843282, Int.ofNat 4016703405378, Int.negSucc 5131434122233, Int.ofNat 4590959324153, Int.negSucc 1142518873932, Int.negSucc 2581105526353, Int.ofNat 3760981192928,
    Int.negSucc 4114052539492, Int.ofNat 1362986686696, Int.ofNat 3807420156236, Int.negSucc 6112692259769, Int.negSucc 2046434346958, Int.ofNat 4326299839759, Int.ofNat 1914513903429, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23127424829292, Int.negSucc 46387495083580, Int.ofNat 45980519053030, Int.negSucc 45782342935818, Int.ofNat 44784528370111, Int.negSucc 43840277508975, Int.ofNat 41615904314025, Int.negSucc 39246402758028,
    Int.ofNat 35009973316138, Int.negSucc 30510659398368, Int.ofNat 23687971585187, Int.negSucc 16769608425981, Int.ofNat 7568204085471, Int.ofNat 1057683615665, Int.negSucc 11048959394836, Int.ofNat 19247630643569,
    Int.negSucc 26917096559758, Int.ofNat 31443582214124, Int.negSucc 33131756270276, Int.ofNat 31175473484728, Int.negSucc 24992302783718, Int.ofNat 16606471447615, Int.negSucc 4988798888296, Int.negSucc 5404524180432,
    Int.ofNat 15482903678149, Int.negSucc 20966210723196, Int.ofNat 22246750497480, Int.negSucc 18878912260843, Int.ofNat 10587032308320, Int.negSucc 1987533282806, Int.negSucc 7768148625124, Int.ofNat 12958104681199,
    Int.negSucc 14439775765443, Int.ofNat 11623395148232, Int.negSucc 4547422152071, Int.negSucc 1665710111640, Int.ofNat 7461460646784, Int.negSucc 9522135491401, Int.ofNat 7102272060192, Int.negSucc 3713735543960,
    Int.negSucc 1814028327175, Int.ofNat 5571844916614, Int.negSucc 5971362565033, Int.ofNat 4578827492319, Int.negSucc 927577448430, Int.negSucc 4186827378543, Int.ofNat 5163876728301, Int.negSucc 3353698576508,
    Int.ofNat 239202194689, Int.ofNat 4031327906809, Int.negSucc 6053096877181, Int.negSucc 2389532862708, Int.ofNat 4499927417727, Int.ofNat 2067675015704, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7064580558048, Int.ofNat 13139327831857, Int.negSucc 12770001549032, Int.ofNat 10432188076855, Int.negSucc 8657165744080, Int.ofNat 4984982767916, Int.negSucc 1798233695399, Int.negSucc 3045599567758,
    Int.ofNat 7430134969800, Int.negSucc 12908299634700, Int.ofNat 17822500241113, Int.negSucc 22813565829777, Int.ofNat 26976753155461, Int.negSucc 29777452595464, Int.ofNat 31440482772217, Int.negSucc 30238822099504,
    Int.ofNat 27857016418667, Int.negSucc 21798806813149, Int.ofNat 15193402291217, Int.negSucc 5675110645620, Int.negSucc 2946385063584, Int.ofNat 11832544637160, Int.negSucc 18173683090329, Int.ofNat 21322800885126,
    Int.negSucc 21427545032773, Int.ofNat 16510834245042, Int.negSucc 10263970005641, Int.ofNat 887561210519, Int.ofNat 6693704247943, Int.negSucc 12634957325316, Int.ofNat 15017321452001, Int.negSucc 12440439810911,
    Int.ofNat 7887455150539, Int.negSucc 462481982072, Int.negSucc 5728576038929, Int.ofNat 9145029262600, Int.negSucc 10102390343560, Int.ofNat 6224046360099, Int.negSucc 1311175370212, Int.negSucc 3599439084832,
    Int.ofNat 7366048698823, Int.negSucc 6784252263669, Int.ofNat 3186471169326, Int.ofNat 585475759163, Int.negSucc 5556960053884, Int.ofNat 6024549943210, Int.negSucc 1949060384389, Int.negSucc 1407246889213,
    Int.ofNat 3718781190948, Int.negSucc 5426045934603, Int.negSucc 2478555678886, Int.ofNat 4503896178450, Int.ofNat 2148760310437, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11402680575258, Int.ofNat 23349557804316, Int.negSucc 23491015290617, Int.ofNat 24710624650587, Int.negSucc 25333263410083, Int.ofNat 26989145072783, Int.negSucc 27658363705572, Int.ofNat 29246817606726,
    Int.negSucc 29289143667117, Int.ofNat 30038306129190, Int.negSucc 28616789999252, Int.ofNat 27608020828607, Int.negSucc 23977801366812, Int.ofNat 20486552679901, Int.negSucc 14474113595529, Int.ofNat 8529990391988,
    Int.negSucc 1100550980530, Int.negSucc 5965333770540, Int.ofNat 12472477282243, Int.negSucc 18009278319689, Int.ofNat 20569053451048, Int.negSucc 21665903579143, Int.ofNat 18412786330227, Int.negSucc 13963377646499,
    Int.ofNat 6304732503822, Int.ofNat 1240770747359, Int.negSucc 8344077486759, Int.ofNat 13655966082880, Int.negSucc 14877332909234, Int.ofNat 13657474195145, Int.negSucc 8323153375781, Int.ofNat 1759503252260,
    Int.ofNat 4535829868318, Int.negSucc 9787462221904, Int.ofNat 10489115474075, Int.negSucc 8720720125537, Int.ofNat 3849010372349, Int.ofNat 2461806473693, Int.negSucc 6280218671959, Int.ofNat 8084249534002,
    Int.negSucc 6398445324609, Int.ofNat 650473020996, Int.ofNat 2976600956623, Int.negSucc 6050003296053, Int.ofNat 5810982570773, Int.negSucc 336309721914, Int.negSucc 3125316066199, Int.ofNat 2966909863342,
    Int.negSucc 4338319561579, Int.negSucc 2303594730969, Int.ofNat 4337756828261, Int.ofNat 2148760310437, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12457151503130, Int.negSucc 24305910701244, Int.ofNat 24418273891381, Int.negSucc 23303036975773, Int.ofNat 22768784046796, Int.negSucc 20994416108572, Int.ofNat 19535137276433, Int.negSucc 16883865075121,
    Int.ofNat 14197086552937, Int.negSucc 10533073284295, Int.ofNat 6486863607512, Int.negSucc 1975532831319, Int.negSucc 3120366815600, Int.ofNat 7782089886745, Int.negSucc 12933235045187, Int.ofNat 16439857964004,
    Int.negSucc 19978699483838, Int.ofNat 20733591859154, Int.negSucc 20858859100751, Int.ofNat 17829954738824, Int.negSucc 13736108527785, Int.ofNat 7579651859718, Int.negSucc 668928808440, Int.negSucc 5761035461439,
    Int.ofNat 11734530917556, Int.negSucc 14563883749818, Int.ofNat 15466612723116, Int.negSucc 12682665499163, Int.ofNat 7530676348882, Int.negSucc 1437545071769, Int.negSucc 5513341720048, Int.ofNat 9427900773084,
    Int.negSucc 11483784431163, Int.ofNat 9647158177396, Int.negSucc 4659609350895, Int.negSucc 417966581483, Int.ofNat 6145790717845, Int.negSucc 8425474111806, Int.ofNat 6876951350495, Int.negSucc 4213983437726,
    Int.negSucc 2145769399319, Int.ofNat 5285754880296, Int.negSucc 5427435017954, Int.ofNat 4403646426149, Int.ofNat 1021121663046, Int.negSucc 4460573119026, Int.ofNat 1978224130769, Int.negSucc 2971307848389,
    Int.negSucc 1902988707108, Int.ofNat 4019977615210, Int.ofNat 2067675015704, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6972748774683, Int.negSucc 14581821801741, Int.ofNat 14932715004861, Int.negSucc 16567243408617, Int.ofNat 17751010081781, Int.negSucc 20229392664537, Int.ofNat 21911157512816, Int.negSucc 24837317807009,
    Int.ofNat 26433670783728, Int.negSucc 29081233813873, Int.ofNat 29729123443121, Int.negSucc 31031721970404, Int.ofNat 29703082308117, Int.negSucc 28457637109537, Int.ofNat 24333710292172, Int.negSucc 19730067699902,
    Int.ofNat 12845864637556, Int.negSucc 5264472565710, Int.negSucc 2836842295779, Int.ofNat 11174801345316, Int.negSucc 17392590332711, Int.ofNat 22703562457159, Int.negSucc 23628775223263, Int.ofNat 22437686318687,
    Int.negSucc 16866369475229, Int.ofNat 9006539158063, Int.negSucc 96517647402, Int.negSucc 9481635532826, Int.ofNat 15170262905636, Int.negSucc 18817330698986, Int.ofNat 16482085646776, Int.negSucc 10628645033597,
    Int.ofNat 2732327052245, Int.ofNat 6782247431564, Int.negSucc 11756315003607, Int.ofNat 14002740706274, Int.negSucc 10936314865836, Int.ofNat 3103576996635, Int.ofNat 2890535574299, Int.negSucc 9510608111551,
    Int.ofNat 10080362433292, Int.negSucc 5484972346118, Int.ofNat 1351575066186, Int.ofNat 5058391507699, Int.negSucc 7024133638800, Int.ofNat 2333839445136, Int.negSucc 1664797124264, Int.negSucc 2814912843530,
    Int.ofNat 3584584953015, Int.ofNat 1914513903429, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r0_e0_M : List (List Int) := c2_LHA_3_r0_e0_p0 ++ c2_LHA_3_r0_e0_p1 ++ c2_LHA_3_r0_e0_p2 ++ c2_LHA_3_r0_e0_p3 ++ c2_LHA_3_r0_e0_p4 ++ c2_LHA_3_r0_e0_p5 ++ c2_LHA_3_r0_e0_p6
private def c2_LHA_3_r0_e0 : List (List Int) × Nat := (c2_LHA_3_r0_e0_M, 17271522720932730)
private def c2_LHA_3_r0 : List (List (List Int) × Nat) := [c2_LHA_3_r0_e0]

private def c2_LHA_3_r1_e0_p0 : List (List Int) := [
  [
    Int.negSucc 402458247460490071, Int.ofNat 731461124797701416, Int.negSucc 537240083197326381, Int.ofNat 288736838026108221, Int.negSucc 63278407603910392, Int.negSucc 82695303720914253, Int.ofNat 132236156841068296, Int.negSucc 106313559532027014,
    Int.ofNat 46173153158358182, Int.ofNat 8900453861326916, Int.negSucc 36948115133489668, Int.ofNat 36424431701693976, Int.negSucc 19132607600149168, Int.negSucc 389266221984265, Int.ofNat 12695450299930996, Int.negSucc 15687395965186268,
    Int.ofNat 12369582450509018, Int.negSucc 7097930027302032, Int.ofNat 2883636069800855, Int.negSucc 660564006589120, Int.negSucc 39606338151135, Int.ofNat 61035703966844, Int.ofNat 21254933296422, Int.negSucc 23701626897625,
    Int.negSucc 16813890708627, Int.ofNat 33772237822932, Int.negSucc 13738199180694, Int.negSucc 15472945514850, Int.ofNat 26348059467194, Int.negSucc 14313109784316, Int.negSucc 5491276672193, Int.ofNat 16143771553285,
    Int.negSucc 11877125042637, Int.negSucc 112022910893, Int.ofNat 8573874337411, Int.negSucc 7938715345575, Int.ofNat 1178811787276, Int.ofNat 4440313848535, Int.negSucc 4731284836239, Int.ofNat 959403612817,
    Int.ofNat 2464589150739, Int.negSucc 2672227775906, Int.ofNat 538312034693, Int.ofNat 1490161127999, Int.negSucc 1511704268609, Int.ofNat 189848145758, Int.ofNat 922071146312, Int.negSucc 919771202684,
    Int.negSucc 23668879990, Int.ofNat 684428572910, Int.negSucc 506973960409, Int.negSucc 120269478550, Int.ofNat 611511225004, Int.negSucc 233625307536, Int.negSucc 372274228753, Int.ofNat 393476546784,
    Int.ofNat 83997503764, Int.negSucc 444427646833, Int.ofNat 93788676217, Int.ofNat 492280536471, Int.negSucc 53333752289, Int.negSucc 453783415613, Int.negSucc 54749890184, Int.ofNat 409941207609,
    Int.ofNat 253944954251, Int.negSucc 233712680334, Int.negSucc 364028307506, Int.ofNat 1512404766, Int.ofNat 380920475268, Int.ofNat 405554935752, Int.ofNat 161896760422, Int.negSucc 107240805981,
    Int.negSucc 246398561039, Int.negSucc 243424622515, Int.negSucc 174505592736, Int.negSucc 100750468454, Int.negSucc 48743665266, Int.negSucc 20591604395, Int.negSucc 7530612127, Int.negSucc 2485036978
],
  [
    Int.ofNat 584181860578242713, Int.negSucc 1047598049679389117, Int.ofNat 730425802602478303, Int.negSucc 331040003951718965, Int.negSucc 19375556789658209, Int.ofNat 228114663269531676, Int.negSucc 272432536608573661, Int.ofNat 194913435561528731,
    Int.negSucc 70772075791025831, Int.negSucc 31871380296395055, Int.ofNat 78233354126080583, Int.negSucc 70530021351426260, Int.ofNat 33684067300692571, Int.ofNat 4476932956634135, Int.negSucc 27063726788646838, Int.ofNat 31363942578101815,
    Int.negSucc 23941073106733639, Int.ofNat 13356665358723838, Int.negSucc 5225700994371495, Int.ofNat 1085699131726499, Int.ofNat 136264264346670, Int.negSucc 119447893237951, Int.negSucc 47425135202356, Int.ofNat 44616193952919,
    Int.ofNat 36945729391144, Int.negSucc 66436221259433, Int.ofNat 23383231446633, Int.ofNat 34649093262996, Int.negSucc 53602494990135, Int.ofNat 27421888614276, Int.ofNat 13080808288452, Int.negSucc 33721742974012,
    Int.ofNat 24439047662476, Int.ofNat 94443880870, Int.negSucc 17337941510620, Int.ofNat 16271992118485, Int.negSucc 3300950627198, Int.negSucc 7964640037501, Int.ofNat 8932615238117, Int.negSucc 2415391819326,
    Int.negSucc 3597943130680, Int.ofNat 4308179263108, Int.negSucc 896078359325, Int.negSucc 1738113887426, Int.ofNat 1707552163982, Int.negSucc 27012697461, Int.negSucc 894739414371, Int.ofNat 316690908087,
    Int.ofNat 271701550443, Int.negSucc 227240687090, Int.negSucc 197232820635, Int.ofNat 262733119418, Int.ofNat 375663716697, Int.negSucc 255543290624, Int.negSucc 309312323308, Int.ofNat 368607647107,
    Int.ofNat 117954763236, Int.negSucc 572004865055, Int.ofNat 48737105041, Int.ofNat 852211316774, Int.ofNat 49463389544, Int.negSucc 911924259735, Int.negSucc 200286667032, Int.ofNat 878885049013,
    Int.ofNat 527088624373, Int.negSucc 519122081226, Int.negSucc 709262523102, Int.ofNat 22176427033, Int.ofNat 745898228395, Int.ofNat 817519439717, Int.ofNat 322485866012, Int.negSucc 222908303670,
    Int.negSucc 489860896949, Int.negSucc 487664445263, Int.negSucc 348248527128, Int.negSucc 200046218369, Int.negSucc 97462933103, Int.negSucc 40630971723, Int.negSucc 15075680284, Int.negSucc 4876896455
],
  [
    Int.negSucc 52987896305462094, Int.ofNat 51693589040081064, Int.ofNat 84802166104610585, Int.negSucc 238368347271485225, Int.ofNat 338736589276315773, Int.negSucc 344819225147386162, Int.ofNat 261277989716506531, Int.negSucc 130420414921123188,
    Int.ofNat 6846599003896936, Int.ofNat 69384618435754782, Int.negSucc 87132754046058990, Int.ofNat 61509809883619133, Int.negSucc 19628439828341896, Int.negSucc 15020971211571541, Int.ofNat 31417349080529089, Int.negSucc 30914989059527846,
    Int.ofNat 21414572006360259, Int.negSucc 10878057878948735, Int.ofNat 3688568556522794, Int.negSucc 449000890370855, Int.negSucc 271887349854312, Int.ofNat 98780867838776, Int.ofNat 65128177325149, Int.negSucc 36756324351898,
    Int.negSucc 47671638078330, Int.ofNat 66213420488068, Int.negSucc 15912513910603, Int.negSucc 39617889924860, Int.ofNat 52097044621586, Int.negSucc 21831554781186, Int.negSucc 17089254206113, Int.ofNat 33432322961054,
    Int.negSucc 20624751252833, Int.negSucc 3995439067432, Int.ofNat 18559762832018, Int.negSucc 14652741923519, Int.ofNat 323420166215, Int.ofNat 9861366209980, Int.negSucc 8987298174905, Int.ofNat 907195309952,
    Int.ofNat 5446938425037, Int.negSucc 5118692532914, Int.ofNat 590496352508, Int.ofNat 3196770945609, Int.negSucc 2886526074845, Int.ofNat 155871091816, Int.ofNat 1907330247147, Int.negSucc 1749662363194,
    Int.negSucc 136843233762, Int.ofNat 1369443705386, Int.negSucc 962161046498, Int.negSucc 261934590359, Int.ofNat 1207448581507, Int.negSucc 455974788137, Int.negSucc 744657750712, Int.ofNat 785898379169,
    Int.ofNat 164326853294, Int.negSucc 891627533338, Int.ofNat 204387973074, Int.ofNat 989572893722, Int.negSucc 133936558726, Int.negSucc 915708926921, Int.negSucc 79593822771, Int.ofNat 833173857979,
    Int.ofNat 484316369680, Int.negSucc 486452372536, Int.negSucc 718781662795, Int.ofNat 24225166809, Int.ofNat 773349788234, Int.ofNat 805185562881, Int.ofNat 308718320797, Int.negSucc 225863342709,
    Int.negSucc 496368575553, Int.negSucc 484939124440, Int.negSucc 345093778099, Int.negSucc 198166972468, Int.negSucc 95401636254, Int.negSucc 40113749058, Int.negSucc 14608724052, Int.negSucc 4797293283
],
  [
    Int.negSucc 479504650885778652, Int.ofNat 935964487022536973, Int.negSucc 863949434364134478, Int.ofNat 738736442543687891, Int.negSucc 564507119680720470, Int.ofNat 361068121239203787, Int.negSucc 162038807529812113, Int.ofNat 3664706827479492,
    Int.ofNat 89654519030622837, Int.negSucc 114781542026147979, Int.ofNat 89107435339519542, Int.negSucc 40780700317734596, Int.negSucc 4085403345061537, Int.ofNat 30499169164745836, Int.negSucc 36496036236733143, Int.ofNat 28903584292423359,
    Int.negSucc 16859555615717278, Int.ofNat 6910744927214837, Int.negSucc 1408821246529598, Int.negSucc 411763134193060, Int.ofNat 411106201630156, Int.negSucc 48012277831687, Int.negSucc 88525790324297, Int.ofNat 19256245109113,
    Int.ofNat 63860804157216, Int.negSucc 61294071201511, Int.negSucc 391958051797, Int.ofNat 50877709772844, Int.negSucc 51097741911937, Int.ofNat 13470020499826, Int.ofNat 24713896924402, Int.negSucc 35208667703983,
    Int.ofNat 17800696139864, Int.ofNat 7428065679684, Int.negSucc 19690305919821, Int.ofNat 13484188265213, Int.ofNat 776095125598, Int.negSucc 9700301659150, Int.ofNat 7750435511594, Int.negSucc 293454011342,
    Int.negSucc 4567644842453, Int.ofNat 3727066824270, Int.ofNat 184011034590, Int.negSucc 2197145537083, Int.ofNat 1363335620669, Int.ofNat 516402923706, Int.negSucc 1082201289872, Int.ofNat 96331707555,
    Int.ofNat 556151153511, Int.negSucc 278356908659, Int.negSucc 346902392699, Int.ofNat 411752848442, Int.ofNat 380042958405, Int.negSucc 377315702400, Int.negSucc 240210076361, Int.ofNat 419243339906,
    Int.ofNat 31755457871, Int.negSucc 567124145395, Int.ofNat 129229954768, Int.ofNat 829996553699, Int.negSucc 18531647340, Int.negSucc 901109570468, Int.negSucc 145569264069, Int.ofNat 892446472560,
    Int.ofNat 488804683640, Int.negSucc 555622670857, Int.negSucc 695324859894, Int.ofNat 67787925774, Int.ofNat 768843525819, Int.ofNat 803242380193, Int.ofNat 293373255819, Int.negSucc 245544329108,
    Int.negSucc 497084267714, Int.negSucc 483357793355, Int.negSucc 340540036449, Int.negSucc 193392497137, Int.negSucc 93309684353, Int.negSucc 38552655655, Int.negSucc 14169855263, Int.negSucc 4547325256
],
  [
    Int.ofNat 720168119206996066, Int.negSucc 1360851519316618950, Int.ofNat 1139690345957742059, Int.negSucc 824243566465105008, Int.ofNat 479587111393918695, Int.negSucc 171289753308293435, Int.negSucc 51651547265694051, Int.ofNat 168305730317087508,
    Int.negSucc 187827491074955722, Int.ofNat 141609481519466693, Int.negSucc 69193979431346160, Int.ofNat 4008939711690448, Int.ofNat 35523422220306467, Int.negSucc 47089110701053660, Int.ofNat 39258490147383523, Int.negSucc 23885087746523081,
    Int.ofNat 10087152872827964, Int.negSucc 1839376622327190, Int.negSucc 1176143150044307, Int.ofNat 1223158948509857, Int.negSucc 446590027955042, Int.negSucc 51774387597886, Int.ofNat 112298691518569, Int.ofNat 10201301123323,
    Int.negSucc 83721359527841, Int.ofNat 52061193443412, Int.ofNat 21049437644923, Int.negSucc 60839601875758, Int.ofNat 44883562188089, Int.ofNat 191356661458, Int.negSucc 33370705344496, Int.ofNat 33913173491512,
    Int.negSucc 9826425620652, Int.negSucc 14686015234545, Int.ofNat 21311162167279, Int.negSucc 10046959169793, Int.negSucc 5648732574469, Int.ofNat 12099369539816, Int.negSucc 7050560035456, Int.negSucc 2108026724088,
    Int.ofNat 6668045024299, Int.negSucc 4192453717596, Int.negSucc 855816516808, Int.ofNat 3684646221242, Int.negSucc 2364734668137, Int.negSucc 498395447576, Int.ofNat 2016839550481, Int.negSucc 1433361964947,
    Int.negSucc 387535511754, Int.ofNat 1329998049454, Int.negSucc 789910259782, Int.negSucc 311397632471, Int.ofNat 1138640216701, Int.negSucc 417846121102, Int.negSucc 731757972908, Int.ofNat 771568990750,
    Int.ofNat 150115518414, Int.negSucc 888965110763, Int.ofNat 252682765131, Int.ofNat 996035606963, Int.negSucc 213103293796, Int.negSucc 933963087186, Int.ofNat 9609854218, Int.ofNat 868841100834,
    Int.ofNat 411476829098, Int.negSucc 541330493777, Int.negSucc 687199327125, Int.ofNat 88297324693, Int.ofNat 805151229248, Int.ofNat 785165339110, Int.ofNat 263170991806, Int.negSucc 259099387560,
    Int.negSucc 505955338659, Int.negSucc 478595752752, Int.negSucc 333253169632, Int.negSucc 188305846364, Int.negSucc 89325771987, Int.negSucc 37031646574, Int.negSucc 13317910902, Int.negSucc 4309140177
],
  [
    Int.negSucc 565916363058751432, Int.ofNat 1035399867912832262, Int.negSucc 774545776567330177, Int.ofNat 424067813919878073, Int.negSucc 77999536004550979, Int.negSucc 182712684399138342, Int.ofNat 314752494336297824, Int.negSucc 320417590685793840,
    Int.ofNat 238031891397555617, Int.negSucc 121220472794766422, Int.ofNat 17168558162601266, Int.ofNat 47374836298657813, Int.negSucc 68648141485273207, Int.ofNat 59017622027461961, Int.negSucc 36277966944444152, Int.ofNat 14768101304035523,
    Int.negSucc 1391956676524831, Int.negSucc 3622936998582354, Int.ofNat 3492982778446918, Int.negSucc 1700363999033466, Int.ofNat 303450631340088, Int.ofNat 188027721103029, Int.negSucc 115495600450097, Int.negSucc 57063426725631,
    Int.ofNat 101918810147526, Int.negSucc 31327905699023, Int.negSucc 50437002478368, Int.ofNat 72757164501356, Int.negSucc 35657851830581, Int.negSucc 16816617149379, Int.ofNat 43370404987541, Int.negSucc 32338066716696,
    Int.ofNat 2073543105717, Int.ofNat 20564276235291, Int.negSucc 21403248622882, Int.ofNat 6196500608119, Int.ofNat 8536099635708, Int.negSucc 11750749760145, Int.ofNat 4439400371516, Int.ofNat 3848867114767,
    Int.negSucc 5848278774123, Int.ofNat 2115072010136, Int.ofNat 2285968546086, Int.negSucc 2805624105380, Int.ofNat 489541681631, Int.ofNat 1548820513588, Int.negSucc 1311601354492, Int.negSucc 406036146529,
    Int.ofNat 1079081407327, Int.negSucc 316829228902, Int.negSucc 655688357324, Int.ofNat 678797127508, Int.ofNat 408267101195, Int.negSucc 615302803730, Int.negSucc 113476638538, Int.ofNat 523632701509,
    Int.negSucc 137522590787, Int.negSucc 557369283278, Int.ofNat 291611800415, Int.ofNat 779051577766, Int.negSucc 157901674254, Int.negSucc 868765401898, Int.negSucc 31528859992, Int.ofNat 908812289543,
    Int.ofNat 406222407660, Int.negSucc 621692855281, Int.negSucc 660316888204, Int.ofNat 158791731372, Int.ofNat 809913393348, Int.ofNat 770206926758, Int.ofNat 234364912639, Int.negSucc 288738519459,
    Int.negSucc 509346237309, Int.negSucc 473583366307, Int.negSucc 324929562155, Int.negSucc 180398987342, Int.negSucc 85358565962, Int.negSucc 34643602767, Int.negSucc 12491140301, Int.negSucc 3944989717
],
  [
    Int.ofNat 146983165351911835, Int.negSucc 218502880274628347, Int.ofNat 21202455459346107, Int.ofNat 223414308720439843, Int.negSucc 427375859893166741, Int.ofNat 525050293543299610, Int.negSucc 496350013605769014, Int.ofNat 368266392250326806,
    Int.negSucc 196818118322725745, Int.ofNat 40350694012652089, Int.ofNat 62621920659293783, Int.negSucc 102396414444000958, Int.ofNat 93133040621734183, Int.negSucc 59805544254061669, Int.ofNat 25048631178168326, Int.negSucc 1629468105878628,
    Int.negSucc 8143514594059457, Int.ofNat 8430761107070805, Int.negSucc 4926666913365020, Int.ofNat 1619731733541148, Int.ofNat 36343057959813, Int.negSucc 327672064262140, Int.ofNat 80876691607626, Int.ofNat 117669942977483,
    Int.negSucc 110112998721488, Int.negSucc 1897871428558, Int.ofNat 82087098811677, Int.negSucc 76786564844409, Int.ofNat 16788321596277, Int.ofNat 38733399080008, Int.negSucc 51759321638092, Int.ofNat 25328110177792,
    Int.ofNat 11263742773924, Int.negSucc 29260043578267, Int.ofNat 20897943530081, Int.ofNat 62340068052, Int.negSucc 14554418086823, Int.ofNat 13371826344376, Int.negSucc 2398064041226, Int.negSucc 6777790406470,
    Int.ofNat 7532277665762, Int.negSucc 1940607701073, Int.negSucc 3098080620604, Int.ofNat 3937187216498, Int.negSucc 1182360213022, Int.negSucc 1478860494368, Int.ofNat 1930282234389, Int.negSucc 779271315453,
    Int.negSucc 726604899965, Int.ofNat 1131414393533, Int.negSucc 460132873302, Int.negSucc 339826535448, Int.ofNat 954955592116, Int.negSucc 344795944437, Int.negSucc 665864403935, Int.ofNat 712658624793,
    Int.ofNat 114614741836, Int.negSucc 848149655558, Int.ofNat 326051390509, Int.ofNat 977583311289, Int.negSucc 335014899556, Int.negSucc 942924037239, Int.ofNat 154825558410, Int.ofNat 913302403384,
    Int.ofNat 284472454253, Int.negSucc 624418220796, Int.negSucc 622634708279, Int.ofNat 195777599072, Int.ofNat 848773938418, Int.ofNat 744588740421, Int.ofNat 186658379882, Int.negSucc 311252322434,
    Int.negSucc 518242788184, Int.negSucc 466115295444, Int.negSucc 313323427805, Int.negSucc 172376580558, Int.negSucc 79798536340, Int.negSucc 32301373003, Int.negSucc 11376636152, Int.negSucc 3589174094
],
  [
    Int.ofNat 276465145287591496, Int.negSucc 587148099639810544, Int.ofNat 667988167427896064, Int.negSucc 741544476337824494, Int.ofNat 750045910403522633, Int.negSucc 661414922175695528, Int.ofNat 484733138310134184, Int.negSucc 264686701872413987,
    Int.ofNat 59694841632873972, Int.ofNat 83663530260305881, Int.negSucc 147132194210326116, Int.ofNat 141990285103947847, Int.negSucc 97532157032968289, Int.ofNat 45033273431112679, Int.negSucc 5622790107830703, Int.negSucc 13674250292203409,
    Int.ofNat 16642301495373497, Int.negSucc 11419092870053994, Int.ofNat 5022011340850294, Int.negSucc 939939878230730, Int.negSucc 483395439778619, Int.ofNat 398970660070805, Int.ofNat 13064102159151, Int.negSucc 184848163793413,
    Int.ofNat 97725756977180, Int.ofNat 52070256462091, Int.negSucc 115623916457025, Int.ofNat 73964318658278, Int.ofNat 8521125220801, Int.negSucc 61004193201311, Int.ofNat 56561593928312, Int.negSucc 14850616197917,
    Int.negSucc 24344991053999, Int.ofNat 34336251196550, Int.negSucc 16643395191110, Int.negSucc 7581631152125, Int.ofNat 18035601883095, Int.negSucc 11166242206262, Int.negSucc 2282802195247, Int.ofNat 9245853242441,
    Int.negSucc 6039383952605, Int.negSucc 1158128121599, Int.ofNat 5039227410857, Int.negSucc 2913413114700, Int.negSucc 1158618125760, Int.ofNat 2853372782321, Int.negSucc 1288572351184, Int.negSucc 1252371027793,
    Int.ofNat 1704226371236, Int.negSucc 221791998939, Int.negSucc 1111789365348, Int.ofNat 984901346014, Int.ofNat 491736618321, Int.negSucc 941800431928, Int.ofNat 42072829628, Int.ofNat 680127980400,
    Int.negSucc 374337276738, Int.negSucc 542104140141, Int.ofNat 530757213176, Int.ofNat 688596789895, Int.negSucc 369903724467, Int.negSucc 795306509832, Int.ofNat 147511820495, Int.ofNat 906549928922,
    Int.ofNat 269382017685, Int.negSucc 701926779356, Int.negSucc 590588945146, Int.ofNat 292815660771, Int.ofNat 858751548457, Int.ofNat 710247252511, Int.ofNat 144782249923, Int.negSucc 347982102560,
    Int.negSucc 522384068317, Int.negSucc 456308998640, Int.negSucc 301225405061, Int.negSucc 161755476815, Int.negSucc 74312801726, Int.negSucc 29368382780, Int.negSucc 10281391402, Int.negSucc 3170203851
]
]

private def c2_LHA_3_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 482877762615657468, Int.ofNat 960688725877331205, Int.negSucc 934124022840265459, Int.ofNat 860216721325625180, Int.negSucc 718117216948407713, Int.ofNat 510277942257833004, Int.negSucc 268012948252707322, Int.ofNat 40728803865109045,
    Int.ofNat 124921852176129070, Int.negSucc 204246208135253888, Int.ofNat 202210522678808215, Int.negSucc 147070418046466936, Int.ofNat 75125244300013856, Int.negSucc 15447896566691510, Int.negSucc 18376532018846088, Int.ofNat 27623550421326616,
    Int.negSucc 21906372425836381, Int.ofNat 11704676811912243, Int.negSucc 3690246749827406, Int.negSucc 152703144546174, Int.ofNat 871902394948312, Int.negSucc 338884312575571, Int.negSucc 158766672579605, Int.ofNat 233382714258248,
    Int.negSucc 51857100133898, Int.negSucc 115127909581985, Int.ofNat 139608975501497, Int.negSucc 53302369099644, Int.negSucc 45324522428485, Int.ofNat 84354959045328, Int.negSucc 54877104861660, Int.negSucc 2873448657064,
    Int.ofNat 41449594757873, Int.negSucc 39705237609711, Int.ofNat 10587174199550, Int.ofNat 16702476642844, Int.negSucc 23001960807862, Int.ofNat 10036900887823, Int.ofNat 5970156415942, Int.negSucc 11672236675782,
    Int.ofNat 6247234409610, Int.ofNat 2197887539829, Int.negSucc 5485941993873, Int.ofNat 3114646871050, Int.ofNat 898846153956, Int.negSucc 2460666575686, Int.ofNat 1269253131377, Int.ofNat 293828546823,
    Int.negSucc 980956931045, Int.ofNat 603810515420, Int.ofNat 41914977015, Int.negSucc 255663103044, Int.ofNat 574592589057, Int.negSucc 239079642461, Int.negSucc 483215721272, Int.ofNat 566547252773,
    Int.ofNat 37466956963, Int.negSucc 717836918647, Int.ofNat 414048603170, Int.ofNat 889892015236, Int.negSucc 480908901685, Int.negSucc 908374295706, Int.ofNat 345074937812, Int.ofNat 941329780778,
    Int.ofNat 100118831930, Int.negSucc 719804350803, Int.negSucc 509651763150, Int.ofNat 344615866425, Int.ofNat 889399142731, Int.ofNat 673789977262, Int.ofNat 79883326101, Int.negSucc 376823336324,
    Int.negSucc 527995652088, Int.negSucc 445117524647, Int.negSucc 285336750451, Int.negSucc 151247753965, Int.negSucc 67693342813, Int.negSucc 26480998399, Int.negSucc 9058866769, Int.negSucc 2754879588
],
  [
    Int.ofNat 409167434451784362, Int.negSucc 791308923156046377, Int.ofNat 708001495150788670, Int.negSucc 566210985316183453, Int.ofNat 373619345799424658, Int.negSucc 154830213750034357, Int.negSucc 51199414328731903, Int.ofNat 203734232769370382,
    Int.negSucc 276379343266849243, Int.ofNat 267664412348757612, Int.negSucc 200266532243747111, Int.ofNat 109739990311413618, Int.negSucc 29285975437833978, Int.negSucc 21636665434635478, Int.ofNat 40330793128631326, Int.negSucc 36139136422321149,
    Int.ofNat 22296476955160867, Int.negSucc 9150456212722399, Int.ofNat 1349952196357893, Int.ofNat 1254963506130697, Int.negSucc 1001063140889887, Int.ofNat 110313177140206, Int.ofNat 327593388997250, Int.negSucc 236641105468982,
    Int.negSucc 31992020486620, Int.ofNat 183024160220051, Int.negSucc 146692168626913, Int.ofNat 16423410643035, Int.ofNat 85959143607964, Int.negSucc 99650940396063, Int.ofNat 42741570241841, Int.ofNat 25657419626680,
    Int.negSucc 55667246044418, Int.ofNat 37764711596248, Int.ofNat 1201554556508, Int.negSucc 26914002944673, Int.ofNat 24219315489690, Int.negSucc 4078921329596, Int.negSucc 12569698057159, Int.ofNat 13626304932236,
    Int.negSucc 3194159952546, Int.negSucc 6250938471052, Int.ofNat 7372782213230, Int.negSucc 1619337417839, Int.negSucc 3593849620886, Int.ofNat 3891933029068, Int.negSucc 624152090739, Int.negSucc 2374302767246,
    Int.ofNat 2145522400034, Int.ofNat 148868057805, Int.negSucc 1623739265595, Int.ofNat 1183389960873, Int.ofNat 652658092102, Int.negSucc 1278049894756, Int.ofNat 173909564208, Int.ofNat 866015415438,
    Int.negSucc 634561818045, Int.negSucc 517683512923, Int.ofNat 819549069225, Int.ofNat 548176506803, Int.negSucc 642139998953, Int.negSucc 657096450952, Int.ofNat 390463655945, Int.ofNat 855135507563,
    Int.ofNat 69343961354, Int.negSucc 770352359084, Int.negSucc 467992547915, Int.ofNat 461701290651, Int.ofNat 898525705144, Int.ofNat 613372709280, Int.ofNat 25773075808, Int.negSucc 415846422659,
    Int.negSucc 530195219294, Int.negSucc 429212494173, Int.negSucc 269588446373, Int.negSucc 138614086224, Int.negSucc 61191372039, Int.negSucc 23345916522, Int.negSucc 7846287158, Int.negSucc 2343365194
],
  [
    Int.negSucc 155753836653535637, Int.ofNat 282936328603112830, Int.negSucc 200299677294814535, Int.ofNat 74291946213772174, Int.ofNat 74368413202426694, Int.negSucc 215798310250160743, Int.ofNat 317719687126988714, Int.negSucc 356442943116577987,
    Int.ofNat 326555626049768755, Int.negSucc 243563889807063915, Int.ofNat 137443491737036084, Int.negSucc 40255703307789906, Int.negSucc 25821679553625704, Int.ofNat 54426292409259219, Int.negSucc 53153299609645962, Int.ofNat 36418300245868581,
    Int.negSucc 17657129958743320, Int.ofNat 4615312633641418, Int.ofNat 1151397810960663, Int.negSucc 1904191232015378, Int.ofNat 752081522754046, Int.ofNat 238910400172930, Int.negSucc 448917488429301, Int.ofNat 161371869511262,
    Int.ofNat 151072272746931, Int.negSucc 238351371418151, Int.ofNat 123245354117780, Int.ofNat 42459969909632, Int.negSucc 129803334150512, Int.ofNat 105793298974787, Int.negSucc 19640922964833, Int.negSucc 53375073692173,
    Int.ofNat 68498424655391, Int.negSucc 32447302188167, Int.negSucc 14667573949283, Int.ofNat 35893524557675, Int.negSucc 24138680362634, Int.negSucc 1512185256460, Int.ofNat 16917270690303, Int.negSucc 13598972288608,
    Int.ofNat 859971296461, Int.ofNat 7864775616926, Int.negSucc 6563941418849, Int.ofNat 309575794971, Int.ofNat 3699657429580, Int.negSucc 2781675174800, Int.negSucc 338230000927, Int.ofNat 1669915062250,
    Int.negSucc 851386667538, Int.negSucc 389962057649, Int.ofNat 640442951291, Int.ofNat 65313318593, Int.negSucc 57450314188, Int.negSucc 132870622110, Int.negSucc 113570208286, Int.ofNat 299933725465,
    Int.negSucc 109945617507, Int.negSucc 440903503828, Int.ofNat 503061966681, Int.ofNat 676386989587, Int.negSucc 619349189768, Int.negSucc 782520036136, Int.ofNat 554869039790, Int.ofNat 914555476945,
    Int.negSucc 135512136543, Int.negSucc 799713528895, Int.negSucc 332680311625, Int.ofNat 525857682392, Int.ofNat 905815176663, Int.ofNat 562053839192, Int.negSucc 53200135705, Int.negSucc 447196140145,
    Int.negSucc 528680612687, Int.negSucc 413245809378, Int.negSucc 249905162190, Int.negSucc 126289483264, Int.negSucc 54156233211, Int.negSucc 20245124642, Int.negSucc 6672069154, Int.negSucc 1930398225
],
  [
    Int.negSucc 105148149780503283, Int.ofNat 227064440230755683, Int.negSucc 272975202176584166, Int.ofNat 335144390015250029, Int.negSucc 393852946494927080, Int.ofNat 426908825186945334, Int.negSucc 416694614604319901, Int.ofNat 357442536414720520,
    Int.negSucc 258874239260519850, Int.ofNat 143500872992207381, Int.negSucc 38200033782648763, Int.negSucc 35990399859079285, Int.ofNat 70868340659067883, Int.negSucc 71796521494009316, Int.ofNat 52671297740946744, Int.negSucc 28521663795385422,
    Int.ofNat 9677020609461007, Int.ofNat 251943694743720, Int.negSucc 2851202629507954, Int.ofNat 1785367284744373, Int.negSucc 160396502588247, Int.negSucc 590421387223520, Int.ofNat 452809745840044, Int.negSucc 2751821719057,
    Int.negSucc 278239456897088, Int.ofNat 257299730454497, Int.negSucc 62785518089753, Int.negSucc 113499116257802, Int.ofNat 162154805737273, Int.negSucc 91225627356093, Int.negSucc 17440785626806, Int.ofNat 82038473485414,
    Int.negSucc 72495331495041, Int.ofNat 16571152543069, Int.ofNat 33348049113485, Int.negSucc 43820481804688, Int.ofNat 19000975182381, Int.ofNat 11721606793268, Int.negSucc 23288203048862, Int.ofNat 12947245968258,
    Int.ofNat 4120185153967, Int.negSucc 11847765634545, Int.ofNat 7354248552116, Int.ofNat 1771001859630, Int.negSucc 6165424466789, Int.ofNat 3753848706084, Int.ofNat 958061611935, Int.negSucc 3399055823238,
    Int.ofNat 1964425434058, Int.ofNat 862151497857, Int.negSucc 1956583152606, Int.ofNat 1068969479261, Int.ofNat 864094414718, Int.negSucc 1468170369035, Int.ofNat 210067205016, Int.ofNat 1015758023482,
    Int.negSucc 830342117665, Int.negSucc 472231479948, Int.ofNat 1089450802014, Int.ofNat 354223307598, Int.negSucc 931869059953, Int.negSucc 435783009467, Int.ofNat 676890300936, Int.ofNat 720589962247,
    Int.negSucc 192851038882, Int.negSucc 789943827147, Int.negSucc 274695627894, Int.ofNat 646960913424, Int.ofNat 905808628180, Int.ofNat 471033637629, Int.negSucc 117364931359, Int.negSucc 481783923170,
    Int.negSucc 525808521663, Int.negSucc 390517303430, Int.negSucc 230948320433, Int.negSucc 112633492745, Int.negSucc 47246464503, Int.negSucc 17255991789, Int.negSucc 5496130912, Int.negSucc 1577361593
],
  [
    Int.ofNat 242240926169860581, Int.negSucc 486711902060309787, Int.ofNat 490256997987491430, Int.negSucc 486570134899309273, Int.ofNat 464430933968015283, Int.negSucc 414325059585471570, Int.ofNat 333315360558501218, Int.negSucc 228241538986125127,
    Int.ofNat 115126961882872984, Int.negSucc 14280210792751573, Int.negSucc 57035166296259653, Int.ofNat 90877773379488785, Int.negSucc 90770620497670752, Int.ofNat 68866987274661058, Int.negSucc 39977635442463452, Int.ofNat 15703107704285848,
    Int.negSucc 1346648527324381, Int.negSucc 3673083093841860, Int.ofNat 3115083097331881, Int.negSucc 924288330146058, Int.negSucc 549662584243591, Int.ofNat 775334673131389, Int.negSucc 285307117540342, Int.negSucc 219155787380379,
    Int.ofNat 377449269895645, Int.negSucc 219226741731570, Int.negSucc 34595299826978, Int.ofNat 188006411310831, Int.negSucc 176096073836717, Int.ofNat 57240903324546, Int.ofNat 62096561440328, Int.negSucc 105478721803707,
    Int.ofNat 66662200488136, Int.ofNat 4553122921384, Int.negSucc 50038544137452, Int.ofNat 45445579277878, Int.negSucc 9757737976207, Int.negSucc 21041539846852, Int.ofNat 25160159545442, Int.negSucc 8192093737723,
    Int.negSucc 9063534012147, Int.ofNat 12778518544808, Int.negSucc 4273302721246, Int.negSucc 4705500379963, Int.ofNat 6179707353426, Int.negSucc 1551572050259, Int.negSucc 2915455490959, Int.ofNat 2853348030284,
    Int.ofNat 8785168730, Int.negSucc 1789482976690, Int.ofNat 1104872721563, Int.ofNat 720265004491, Int.negSucc 888681514610, Int.negSucc 100361573553, Int.ofNat 474390296061, Int.negSucc 76214165400,
    Int.negSucc 352083337615, Int.ofNat 14602064843, Int.ofNat 577523542363, Int.ofNat 288009023509, Int.negSucc 706457446040, Int.negSucc 514110913741, Int.ofNat 738606189611, Int.ofNat 784810122820,
    Int.negSucc 397611300765, Int.negSucc 822532039969, Int.negSucc 83962113639, Int.ofNat 718396723312, Int.ofNat 872276931594, Int.ofNat 401360729309, Int.negSucc 203162993447, Int.negSucc 510563532261,
    Int.negSucc 513612415682, Int.negSucc 369101253968, Int.negSucc 208582954843, Int.negSucc 99387908317, Int.negSucc 40483650759, Int.negSucc 14278406782, Int.negSucc 4496890784, Int.negSucc 1218523343
],
  [
    Int.negSucc 226108113951801234, Int.ofNat 445000538159415765, Int.negSucc 422210641989915058, Int.ofNat 381167712649458460, Int.negSucc 319707884561304871, Int.ofNat 238851747438733951, Int.negSucc 144886474690956468, Int.ofNat 49491785234958156,
    Int.ofNat 32814503942466522, Int.negSucc 89267873972106453, Int.ofNat 113492730823272774, Int.negSucc 107839982019192323, Int.ofNat 82133828627107867, Int.negSucc 49441956625835499, Int.ofNat 21039786614575749, Int.negSucc 2989134015005986,
    Int.negSucc 4393111164105981, Int.ofNat 4582708759335341, Int.negSucc 1977745258765175, Int.negSucc 285779437718844, Int.ofNat 1058208220555784, Int.negSucc 671194062495067, Int.negSucc 31331549212930, Int.ofNat 434529792098520,
    Int.negSucc 396300074247049, Int.ofNat 110093500035086, Int.ofNat 156056771333013, Int.negSucc 243864328912939, Int.ofNat 155689805609028, Int.ofNat 2173262947968, Int.negSucc 111935407307043, Int.ofNat 118297213498211,
    Int.negSucc 46417208202701, Int.negSucc 34328541477009, Int.ofNat 66592124865091, Int.negSucc 42510258216744, Int.negSucc 3960846721876, Int.ofNat 32089904234174, Int.negSucc 26812692136405, Int.ofNat 3160261411723,
    Int.ofNat 14660386553698, Int.negSucc 14453858787715, Int.ofNat 2894453400221, Int.ofNat 6802180378326, Int.negSucc 7262984919028, Int.ofNat 1479250999547, Int.ofNat 3225176574876, Int.negSucc 3559536306224,
    Int.ofNat 734571725295, Int.ofNat 1752265321392, Int.negSucc 1727114851491, Int.ofNat 458930942442, Int.ofNat 1002257461341, Int.negSucc 1289742409257, Int.ofNat 87906704949, Int.ofNat 1007392269537,
    Int.negSucc 832834469719, Int.negSucc 378915669032, Int.ofNat 1218762301127, Int.ofNat 117093621660, Int.negSucc 1150221176263, Int.negSucc 132496707725, Int.ofNat 952019331639, Int.ofNat 477823558069,
    Int.negSucc 493264156069, Int.negSucc 716986953880, Int.negSucc 2184714844, Int.ofNat 816155456814, Int.ofNat 852865392662, Int.ofNat 280821608077, Int.negSucc 272876230881, Int.negSucc 532786649253,
    Int.negSucc 502658999012, Int.negSucc 339949735509, Int.negSucc 187336587236, Int.negSucc 85904274194, Int.negSucc 33811171566, Int.negSucc 11724901655, Int.negSucc 3484581247, Int.negSucc 953421090
],
  [
    Int.ofNat 115178716742282327, Int.negSucc 221043195071873197, Int.ofNat 193442378616624014, Int.negSucc 148942824271416039, Int.ofNat 90853950909910973, Int.negSucc 25222295701215602, Int.negSucc 39179570064870589, Int.ofNat 92243685827353135,
    Int.negSucc 125194358666587817, Int.ofNat 133567621322765429, Int.negSucc 119055099578637016, Int.ofNat 89080571270344479, Int.negSucc 54081632769553192, Int.ofNat 23697518362781907, Int.negSucc 3664921367700609, Int.negSucc 5237402931761217,
    Int.ofNat 6027714500078468, Int.negSucc 3127720479257588, Int.ofNat 134842817805502, Int.ofNat 1262181877220488, Int.negSucc 1103264892928382, Int.ofNat 268219413020732, Int.ofNat 405231400179940, Int.negSucc 561621709401514,
    Int.ofNat 306222862797641, Int.ofNat 55999711534720, Int.negSucc 271739317011512, Int.ofNat 260532881956971, Int.negSucc 97984441629772, Int.negSucc 75007435006325, Int.ofNat 151118497496985, Int.negSucc 110528532236289,
    Int.ofNat 11633756018387, Int.ofNat 64495922155633, Int.negSucc 73421649725377, Int.ofNat 28573848991539, Int.ofNat 21899749593073, Int.negSucc 39675484938170, Int.ofNat 21745935677357, Int.ofNat 6829826011836,
    Int.negSucc 20001759103986, Int.ofNat 12652159991911, Int.ofNat 2692691005697, Int.negSucc 10369726006753, Int.ofNat 6372090540298, Int.ofNat 1762747203531, Int.negSucc 5662763962484, Int.ofNat 2956342967791,
    Int.ofNat 1723932246449, Int.negSucc 3136875351120, Int.ofNat 1065415350201, Int.ofNat 1649560713501, Int.negSucc 1671235316662, Int.negSucc 237414451672, Int.ofNat 1197023147847, Int.negSucc 467513619015,
    Int.negSucc 678329067833, Int.ofNat 604585034131, Int.ofNat 619791467646, Int.negSucc 276379249127, Int.negSucc 693398395082, Int.negSucc 74330541666, Int.ofNat 831745144767, Int.ofNat 508015237759,
    Int.negSucc 634824917296, Int.negSucc 736638863458, Int.ofNat 225560460368, Int.ofNat 884863836679, Int.ofNat 763719140401, Int.ofNat 191714470382, Int.negSucc 353675729352, Int.negSucc 552967882211,
    Int.negSucc 477653579254, Int.negSucc 313232687174, Int.negSucc 164039508843, Int.negSucc 72804484678, Int.negSucc 27935841953, Int.negSucc 9154605694, Int.negSucc 2733319349, Int.negSucc 680013310
],
  [
    Int.ofNat 4008600851974504, Int.negSucc 14326960883881532, Int.ofNat 32359805324637209, Int.negSucc 59390706797559230, Int.ofNat 90873185002877547, Int.negSucc 120780195681030540, Int.ofNat 142553485346285596, Int.negSucc 150680594639189040,
    Int.ofNat 142478714735228460, Int.negSucc 119312638433297116, Int.ofNat 86495559370515667, Int.negSucc 51652309384386338, Int.ofNat 22114050157893916, Int.negSucc 2493859492617631, Int.negSucc 6457923752200858, Int.ofNat 7297694265874772,
    Int.negSucc 4110764811530682, Int.ofNat 542717652397844, Int.ofNat 1415088186456809, Int.negSucc 1532258798198905, Int.ofNat 635089906225025, Int.ofNat 290824395682268, Int.negSucc 684548729715514, Int.ofNat 522006567982962,
    Int.negSucc 101278425095615, Int.negSucc 246778975238266, Int.ofNat 347835542708217, Int.negSucc 220023409113217, Int.ofNat 3269114397850, Int.ofNat 152526481689479, Int.negSucc 172268311758584, Int.ofNat 81216290610572,
    Int.ofNat 33419291147553, Int.negSucc 91838585842862, Int.ofNat 71239592266597, Int.negSucc 8976089909457, Int.negSucc 39188835944896, Int.ofNat 43250083009003, Int.negSucc 14176785363565, Int.negSucc 15157516733706,
    Int.ofNat 22497750828233, Int.negSucc 9468340385951, Int.negSucc 6220488421663, Int.ofNat 10915283521116, Int.negSucc 4771005705697, Int.negSucc 3049843356796, Int.ofNat 5047234802806, Int.negSucc 1940974117369,
    Int.negSucc 1556755670180, Int.ofNat 2295208872043, Int.negSucc 562126911690, Int.negSucc 633056771450, Int.ofNat 836951499969, Int.negSucc 547941080367, Int.negSucc 188168209143, Int.ofNat 686343044403,
    Int.negSucc 516485444244, Int.negSucc 195372861436, Int.ofNat 1051281397213, Int.negSucc 134207083153, Int.negSucc 1162686116233, Int.ofNat 216313726635, Int.ofNat 1117896987464, Int.ofNat 130143002123,
    Int.negSucc 771793315502, Int.negSucc 513668838703, Int.ofNat 335569217669, Int.ofNat 923314932859, Int.ofNat 714051909159, Int.ofNat 51774786877, Int.negSucc 421413986074, Int.negSucc 555411326994,
    Int.negSucc 456533517517, Int.negSucc 279543233844, Int.negSucc 141948025490, Int.negSucc 60702897948, Int.negSucc 22083971751, Int.negSucc 7212898550, Int.negSucc 1961272521, Int.negSucc 507560790
]
]

private def c2_LHA_3_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 72958204855338609, Int.ofNat 147870248619206954, Int.negSucc 152985625804378312, Int.ofNat 159137100063793610, Int.negSucc 163193356335005266, Int.ofNat 161699453983022579, Int.negSucc 151844300678636386, Int.ofNat 132503411187323455,
    Int.negSucc 104971261867520933, Int.ofNat 72954594929284508, Int.negSucc 41634566715769898, Int.ofNat 16033891464278647, Int.ofNat 651104905492915, Int.negSucc 7999373719469255, Int.ofNat 8154994949562987, Int.negSucc 4620310590518588,
    Int.ofNat 704508526685441, Int.ofNat 1606759809929986, Int.negSucc 1931929103823872, Int.ofNat 1004694252266387, Int.ofNat 132244374777474, Int.negSucc 765406967282339, Int.ofNat 736220406378975, Int.negSucc 299306577114282,
    Int.negSucc 166777545494152, Int.ofNat 399764792701767, Int.negSucc 344786539406330, Int.ofNat 116164203897868, Int.ofNat 111535325735702, Int.negSucc 210542054087667, Int.ofNat 158026824573459, Int.negSucc 25779867178442,
    Int.negSucc 83626496961866, Int.ofNat 106836407225601, Int.negSucc 52809911720964, Int.negSucc 20036795322720, Int.ofNat 55693778416348, Int.negSucc 40073684567136, Int.ofNat 427066969430, Int.ofNat 26277669462684,
    Int.negSucc 23671194295894, Int.ofNat 3655325088380, Int.ofNat 12447001030688, Int.negSucc 12831110140120, Int.ofNat 2386477728947, Int.ofNat 6306035773206, Int.negSucc 6761807999844, Int.ofNat 1132742548049,
    Int.ofNat 3777074010357, Int.negSucc 3529750728616, Int.ofNat 207855781284, Int.ofNat 2482897366949, Int.negSucc 1951483703174, Int.negSucc 585150786360, Int.ofNat 1783417632697, Int.negSucc 685239931435,
    Int.negSucc 997716879068, Int.ofNat 1157179707668, Int.ofNat 606688177943, Int.negSucc 914823432968, Int.negSucc 543684019218, Int.ofNat 500075346550, Int.ofNat 765734642818, Int.ofNat 73148878557,
    Int.negSucc 770069082380, Int.negSucc 495298356474, Int.ofNat 555553125533, Int.ofNat 972507135324, Int.ofNat 564950504822, Int.negSucc 53058819005, Int.negSucc 482221522811, Int.negSucc 560957634778,
    Int.negSucc 419189518724, Int.negSucc 248839862980, Int.negSucc 119873854282, Int.negSucc 48843560532, Int.negSucc 17514509964, Int.negSucc 5230297350, Int.negSucc 1468742112, Int.negSucc 326642783
],
  [
    Int.ofNat 81838992971975651, Int.negSucc 162620627478245494, Int.ofNat 159109825628882227, Int.negSucc 152251998974533375, Int.ofNat 140947285312367322, Int.negSucc 124410315172071993, Int.ofNat 102728497136534043, Int.negSucc 77255338394278959,
    Int.ofNat 50608306748139677, Int.negSucc 26148540653839697, Int.ofNat 7034291285613677, Int.ofNat 4804851202112522, Int.negSucc 9314288320398228, Int.ofNat 8245993821007712, Int.negSucc 4383138225817670, Int.ofNat 427398989996421,
    Int.ofNat 1918098925546643, Int.negSucc 2277497798368166, Int.ofNat 1299372064273090, Int.negSucc 2614688351231, Int.negSucc 828847162380427, Int.ofNat 933624663321432, Int.negSucc 508253324775155, Int.negSucc 52707734615771,
    Int.ofNat 418439303270162, Int.negSucc 460086350295448, Int.ofNat 249858454183205, Int.ofNat 32994961948455, Int.negSucc 218333078486065, Int.ofNat 230572532289848, Int.negSucc 107756155423320, Int.negSucc 43160762363874,
    Int.ofNat 123420431456577, Int.negSucc 102258884101862, Int.ofNat 21311104254719, Int.ofNat 48164975472613, Int.negSucc 62134550776410, Int.ofNat 27719488409347, Int.ofNat 15306994452491, Int.negSucc 31944512359563,
    Int.ofNat 18543901382776, Int.ofNat 4698103567661, Int.negSucc 15853338070118, Int.ofNat 9871176070619, Int.ofNat 2165054929194, Int.negSucc 7994587265813, Int.ofNat 4571891547217, Int.ofNat 1727416250279,
    Int.negSucc 4025643764327, Int.ofNat 1733963692898, Int.ofNat 1519818629540, Int.negSucc 1802112512595, Int.ofNat 137099907037, Int.ofNat 726996137003, Int.negSucc 486072651761, Int.negSucc 39125697567,
    Int.ofNat 141779352400, Int.ofNat 115604776423, Int.ofNat 471837574937, Int.negSucc 352574298296, Int.negSucc 829724315615, Int.ofNat 530240309016, Int.ofNat 1047389100719, Int.negSucc 269345044547,
    Int.negSucc 928376787404, Int.negSucc 169799299549, Int.ofNat 688462403450, Int.ofNat 917141979420, Int.ofNat 476994320218, Int.negSucc 191835213634, Int.negSucc 537652270648, Int.negSucc 539254382466,
    Int.negSucc 387662086038, Int.negSucc 213900945930, Int.negSucc 98766357833, Int.negSucc 39087747351, Int.negSucc 12896284456, Int.negSucc 3935962183, Int.negSucc 953582371, Int.negSucc 231559080
],
  [
    Int.negSucc 54945005015550285, Int.ofNat 107898788136811130, Int.negSucc 101916603740814343, Int.ofNat 91984497688543554, Int.negSucc 78371052336310186, Int.ofNat 61789103010170870, Int.negSucc 43544489124753538, Int.ofNat 25497034253218120,
    Int.negSucc 9764589448266838, Int.negSucc 1796375188973187, Int.ofNat 8161751512337297, Int.negSucc 9513210812154040, Int.ofNat 7199575832442967, Int.negSucc 3253146082056051, Int.negSucc 351844864244718, Int.ofNat 2360982844119393,
    Int.negSucc 2529485596881508, Int.ofNat 1445584204192254, Int.negSucc 43051169676216, Int.negSucc 911546904988820, Int.ofNat 1111220945226779, Int.negSucc 702001065830198, Int.ofNat 70721487331849, Int.ofNat 411733726646139,
    Int.negSucc 555109629484656, Int.ofNat 384888560069033, Int.negSucc 69061189791634, Int.negSucc 195469708308855, Int.ofNat 285130461346833, Int.negSucc 195906825457147, Int.ofNat 21655784900573, Int.ofNat 115899725822078,
    Int.negSucc 144706452121613, Int.ofNat 75568247574906, Int.ofNat 20781265529611, Int.negSucc 73591187519095, Int.ofNat 60068045864390, Int.negSucc 9274248280548, Int.negSucc 31127283988549, Int.ofNat 35290060108162,
    Int.negSucc 11711546823551, Int.negSucc 12398372042144, Int.ofNat 18408869170233, Int.negSucc 7753904446332, Int.negSucc 5334277254942, Int.ofNat 9164085753168, Int.negSucc 4169145941813, Int.negSucc 2464847935657,
    Int.ofNat 4791388246529, Int.negSucc 2024014740216, Int.negSucc 1343282765254, Int.ofNat 2528834887075, Int.negSucc 1261185314220, Int.negSucc 1014683966378, Int.ofNat 1798145590159, Int.negSucc 512783582220,
    Int.negSucc 1112741620028, Int.ofNat 1372642839297, Int.ofNat 504972164797, Int.negSucc 1386010404052, Int.negSucc 258076742763, Int.ofNat 1062039279327, Int.ofNat 500816184660, Int.negSucc 457535167855,
    Int.negSucc 718718190408, Int.negSucc 85514994795, Int.ofNat 832690627608, Int.ofNat 923971658781, Int.ofNat 282227523322, Int.negSucc 301785326465, Int.negSucc 564155056460, Int.negSucc 525772278119,
    Int.negSucc 341698055277, Int.negSucc 181744369054, Int.negSucc 79993601518, Int.negSucc 29378024655, Int.negSucc 9768893566, Int.negSucc 2589634298, Int.negSucc 678559514, Int.negSucc 129782549
],
  [
    Int.ofNat 22883957119994012, Int.negSucc 44245012521516544, Int.ofNat 39804072336473238, Int.negSucc 32844452725503160, Int.ofNat 24063591801247518, Int.negSucc 14459146157971513, Int.ofNat 5250405926415580, Int.ofNat 2307473916817442,
    Int.negSucc 7206617615440251, Int.ofNat 8982010670091618, Int.negSucc 7898587657013585, Int.ofNat 4910261513619504, Int.negSucc 1362799932832878, Int.negSucc 1467817795157575, Int.ofNat 2807339609500948, Int.negSucc 2590919744526225,
    Int.ofNat 1360160375835527, Int.ofNat 80302768341548, Int.negSucc 1055470387328423, Int.ofNat 1275713971888221, Int.negSucc 859763704290911, Int.ofNat 173076461949324, Int.ofNat 401774807456293, Int.negSucc 636083219714825,
    Int.ofNat 513933219934006, Int.negSucc 183705046911669, Int.negSucc 146540207096007, Int.ofNat 316428016707866, Int.negSucc 279323360538455, Int.ofNat 104323921470535, Int.ofNat 80101276244422, Int.negSucc 167487359020627,
    Int.ofNat 131004510538071, Int.negSucc 25217469901363, Int.negSucc 64846176336868, Int.ofNat 84899891836494, Int.negSucc 41650650098891, Int.negSucc 16421746351386, Int.ofNat 44021815070550, Int.negSucc 30169992312233,
    Int.negSucc 1410704990072, Int.ofNat 21286729299053, Int.negSucc 17743443248527, Int.ofNat 1007330979406, Int.ofNat 10694664467801, Int.negSucc 9504928782712, Int.ofNat 557540710268, Int.ofNat 6020529810450,
    Int.negSucc 4863279046431, Int.negSucc 339759049012, Int.ofNat 3669495648692, Int.negSucc 2251258816847, Int.negSucc 1069758478495, Int.ofNat 2065143019709, Int.negSucc 551205091708, Int.negSucc 1034513409090,
    Int.ofNat 940711050372, Int.ofNat 532027495185, Int.negSucc 459296012247, Int.negSucc 480080877932, Int.negSucc 104698630384, Int.ofNat 697010479230, Int.ofNat 640286911241, Int.negSucc 608238892361,
    Int.negSucc 844397754250, Int.ofNat 271897255633, Int.ofNat 965435611701, Int.ofNat 759076137856, Int.ofNat 156290569239, Int.negSucc 411450944866, Int.negSucc 595925291038, Int.negSucc 481108387346,
    Int.negSucc 302067643140, Int.negSucc 149561970367, Int.negSucc 61728073828, Int.negSucc 22444074893, Int.negSucc 6544427440, Int.negSucc 1851955362, Int.negSucc 384692752, Int.negSucc 86950795
],
  [
    Int.negSucc 3236491511788440, Int.ofNat 5794242044652334, Int.negSucc 3876721298545899, Int.ofNat 1065205830198761, Int.ofNat 2108746629383942, Int.negSucc 5004494583964760, Int.ofNat 6994807523295318, Int.negSucc 7620374677427241,
    Int.ofNat 6738181733841999, Int.negSucc 4603771457481878, Int.ofNat 1832511582612884, Int.ofNat 777630505921753, Int.negSucc 2513619702112032, Int.ofNat 3001330072800457, Int.negSucc 2329597502591226, Int.ofNat 981736436766450,
    Int.ofNat 394870038991740, Int.negSucc 1267700480210934, Int.ofNat 1413846571639474, Int.negSucc 951098743433473, Int.ofNat 217613940483195, Int.ofNat 417703299862400, Int.negSucc 714293106771657, Int.ofNat 630067440600569,
    Int.negSucc 292637061804653, Int.negSucc 89358545947501, Int.ofNat 332590191101679, Int.negSucc 354251096382897, Int.ofNat 194352425675380, Int.ofNat 23770172812894, Int.negSucc 170718788036382, Int.ofNat 181836214623857,
    Int.negSucc 84797948322377, Int.negSucc 34919304123410, Int.ofNat 97133747243526, Int.negSucc 77989367012955, Int.ofNat 13666234167362, Int.ofNat 39275870152858, Int.negSucc 47141359254209, Int.ofNat 18680081870897,
    Int.ofNat 13703836691061, Int.negSucc 24465234194872, Int.ofNat 12522021556637, Int.ofNat 4950142158801, Int.negSucc 12105690471978, Int.ofNat 6609199651679, Int.ofNat 2297754876727, Int.negSucc 5823649026300,
    Int.ofNat 3135031593909, Int.ofNat 1404117934391, Int.negSucc 2709590818261, Int.ofNat 1146815978070, Int.ofNat 447369537128, Int.negSucc 1175855507382, Int.ofNat 873262807045, Int.ofNat 125390316000,
    Int.negSucc 779832831369, Int.ofNat 947465613335, Int.ofNat 278532086476, Int.negSucc 1358162871725, Int.ofNat 102875434683, Int.ofNat 1351021414010, Int.ofNat 70212680042, Int.negSucc 919050489660,
    Int.negSucc 428836818845, Int.ofNat 435413330410, Int.ofNat 963366673224, Int.ofNat 700831923895, Int.negSucc 47780643398, Int.negSucc 508732219319, Int.negSucc 580180993608, Int.negSucc 447877118617,
    Int.negSucc 253967459374, Int.negSucc 119292014478, Int.negSucc 47672618438, Int.negSucc 15388457607, Int.negSucc 4709631808, Int.negSucc 1066753164, Int.negSucc 258762324, Int.negSucc 40015263
],
  [
    Int.negSucc 2464077764973858, Int.ofNat 5031875533026694, Int.negSucc 5285652193437260, Int.ofNat 5530231416996217, Int.negSucc 5548254784912689, Int.ofNat 5128438041196915, Int.negSucc 4144610824385091, Int.ofNat 2622659228616425,
    Int.negSucc 773097650325616, Int.negSucc 1041096830747628, Int.ofNat 2402447914208649, Int.negSucc 2982814162999063, Int.ofNat 2674750880594234, Int.negSucc 1650987953710562, Int.ofNat 311713573179608, Int.ofNat 865966140644365,
    Int.negSucc 1511455886594292, Int.ofNat 1494596479135989, Int.negSucc 947588232190404, Int.ofNat 178520286143051, Int.ofNat 478711686968333, Int.negSucc 797216226643380, Int.ofNat 727460887266476, Int.negSucc 381650482847259,
    Int.negSucc 38753456373190, Int.ofNat 340192084084574, Int.negSucc 415897296219769, Int.ofNat 279169040488711, Int.negSucc 41382005622729, Int.negSucc 156623836311756, Int.ofNat 220035310154355, Int.negSucc 145662691329509,
    Int.ofNat 8877010190528, Int.ofNat 94217149770743, Int.negSucc 109503328915460, Int.ofNat 51146691264186, Int.ofNat 22495064184252, Int.negSucc 57805786103794, Int.ofNat 42141680304199, Int.negSucc 1766071670878,
    Int.negSucc 26321854714135, Int.ofNat 25577801049950, Int.negSucc 5840078166515, Int.negSucc 11819878735194, Int.ofNat 13957430676480, Int.negSucc 4283284354841, Int.negSucc 5510046359590, Int.ofNat 7677374633863,
    Int.negSucc 2429882670806, Int.negSucc 3138241236749, Int.ofNat 4239596963623, Int.negSucc 1241992982865, Int.negSucc 2222176178621, Int.ofNat 2571177195249, Int.negSucc 153501075767, Int.negSucc 1815605813662,
    Int.ofNat 1419611503160, Int.ofNat 905021144788, Int.negSucc 1381755052933, Int.negSucc 462268017277, Int.ofNat 835691099324, Int.ofNat 616615588838, Int.negSucc 76948272298, Int.negSucc 737269022231,
    Int.negSucc 442307393229, Int.ofNat 701942375358, Int.ofNat 1052077904618, Int.ofNat 447906851646, Int.negSucc 197088536047, Int.negSucc 562769165627, Int.negSucc 579554737460, Int.negSucc 388018731621,
    Int.negSucc 211074312757, Int.negSucc 93407422103, Int.negSucc 33642343221, Int.negSucc 11159930551, Int.negSucc 2769295185, Int.negSucc 721025021, Int.negSucc 120751761, Int.negSucc 25197426
],
  [
    Int.ofNat 1049221887367140, Int.negSucc 2018599831072217, Int.ofNat 1769073917720407, Int.negSucc 1327267106231420, Int.ofNat 679652681371264, Int.ofNat 150986040051467, Int.negSucc 1081651667996996, Int.ofNat 1964068557873120,
    Int.negSucc 2606234747153547, Int.ofNat 2825365992957440, Int.negSucc 2515638389095607, Int.ofNat 1708358078059363, Int.negSucc 588631484285609, Int.negSucc 545530458817821, Int.ofNat 1380365033098846, Int.negSucc 1698139103400772,
    Int.ofNat 1459646677936899, Int.negSucc 813426984111699, Int.ofNat 31617569441849, Int.ofNat 601367480707640, Int.negSucc 893809673710043, Int.ofNat 805436393632100, Int.negSucc 441008048511845, Int.negSucc 8941413906109,
    Int.ofNat 352193061506169, Int.negSucc 469969543799922, Int.ofNat 356737071864613, Int.negSucc 109109940532808, Int.negSucc 129483185486425, Int.ofNat 243849926683888, Int.negSucc 202506155812391, Int.ofNat 62818429363768,
    Int.ofNat 73548353525400, Int.negSucc 128525597873685, Int.ofNat 89853215056070, Int.negSucc 6576683590744, Int.negSucc 55171563336479, Int.ofNat 61116160706048, Int.negSucc 23115073430834, Int.negSucc 18701763063872,
    Int.ofNat 33160091280339, Int.negSucc 18313754811778, Int.negSucc 5663648395692, Int.ofNat 17024297594383, Int.negSucc 10883748300375, Int.negSucc 2048423291039, Int.ofNat 8950350052453, Int.negSucc 5700241535251,
    Int.negSucc 1394530967139, Int.ofNat 4930778206337, Int.negSucc 2543117644885, Int.negSucc 1473758922127, Int.ofNat 2364383116002, Int.negSucc 670515637804, Int.negSucc 853803348744, Int.ofNat 964658349782,
    Int.ofNat 89002853973, Int.negSucc 153968927407, Int.negSucc 72927886313, Int.negSucc 605698800759, Int.ofNat 415984717700, Int.ofNat 1092094033682, Int.negSucc 388630001147, Int.negSucc 1068113076287,
    Int.ofNat 65908184639, Int.ofNat 918111947638, Int.ofNat 868454255376, Int.ofNat 315083886068, Int.negSucc 359351407245, Int.negSucc 625962738921, Int.negSucc 525112169166, Int.negSucc 339493161751,
    Int.negSucc 168230709367, Int.negSucc 68280736610, Int.negSucc 24628451818, Int.negSucc 6732551245, Int.negSucc 1882549510, Int.negSucc 342690315, Int.negSucc 76341428, Int.negSucc 8514197
],
  [
    Int.ofNat 918880180575641, Int.negSucc 1880722572358739, Int.ofNat 2002437765660822, Int.negSucc 2180209068419884, Int.ofNat 2371827875230091, Int.negSucc 2514466747802923, Int.ofNat 2529401976621921, Int.negSucc 2338233626599815,
    Int.ofNat 1888158808127215, Int.negSucc 1181942333851622, Int.ofNat 298045017148695, Int.ofNat 610750822894385, Int.negSucc 1350480017432625, Int.ofNat 1744039789565407, Int.negSucc 1696171600961127, Int.ofNat 1236514256531401,
    Int.negSucc 518670930946879, Int.negSucc 228342687981384, Int.ofNat 780126816173111, Int.negSucc 992831633225367, Int.ofNat 849078038238271, Int.negSucc 452119730626348, Int.negSucc 19432111786809, Int.ofNat 384286139382072,
    Int.negSucc 523866731722388, Int.ofNat 423268499589500, Int.negSucc 167763023012459, Int.negSucc 102741008218159, Int.ofNat 261104298752458, Int.negSucc 254330555767423, Int.ofNat 120339293306436, Int.ofNat 41938568623891,
    Int.negSucc 137072910546512, Int.ofNat 127441777856948, Int.negSucc 45063506775754, Int.negSucc 40140336187578, Int.ofNat 74051913673279, Int.negSucc 49099276921072, Int.negSucc 700867573119, Int.ofNat 33694185776463,
    Int.negSucc 31883068198044, Int.ofNat 7638261140118, Int.ofNat 13888963443882, Int.negSucc 17478036983514, Int.ofNat 6191381851293, Int.ofNat 5859554618847, Int.negSucc 8788264140594, Int.ofNat 3802286511433,
    Int.ofNat 2687203570331, Int.negSucc 4481797445420, Int.ofNat 1885536012707, Int.ofNat 1057739851754, Int.negSucc 2317305159386, Int.ofNat 1449897955255, Int.ofNat 645293626990, Int.negSucc 1688568497606,
    Int.ofNat 1062992099847, Int.ofNat 958179577664, Int.negSucc 1680908361668, Int.negSucc 272462377439, Int.ofNat 1533030271549, Int.ofNat 272937625462, Int.negSucc 856209716119, Int.negSucc 538250945849,
    Int.ofNat 226500783006, Int.ofNat 963032459422, Int.ofNat 859863718067, Int.ofNat 39283858823, Int.negSucc 501070606321, Int.negSucc 611652001857, Int.negSucc 490569148260, Int.negSucc 276995898777,
    Int.negSucc 128337285423, Int.negSucc 50562654570, Int.negSucc 15327616672, Int.negSucc 4607614062, Int.negSucc 915523379, Int.negSucc 217637813, Int.negSucc 26216214, Int.negSucc 5008453
]
]

private def c2_LHA_3_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 976523077871362, Int.ofNat 1929488985250775, Int.negSucc 1853860383283051, Int.ofNat 1712345601294836, Int.negSucc 1485147037084586, Int.ofNat 1152768248385389, Int.negSucc 704943171815794, Int.ofNat 152664169352147,
    Int.ofNat 462288439734539, Int.negSucc 1062700444412759, Int.ofNat 1545511462868806, Int.negSucc 1803157437737880, Int.ofNat 1758872407548217, Int.negSucc 1398071366679214, Int.ofNat 789293469449719, Int.negSucc 73691844491735,
    Int.negSucc 569239037912784, Int.ofNat 979073044916484, Int.negSucc 1064822530291079, Int.ofNat 836975043411536, Int.negSucc 401049383290474, Int.negSucc 79441505786826, Int.ofNat 440967083355060, Int.negSucc 577017495616988,
    Int.ofNat 472889083405710, Int.negSucc 207369430242223, Int.negSucc 85480913603252, Int.ofNat 275844194025402, Int.negSucc 297183487348459, Int.ofNat 172182766568873, Int.ofNat 7483112424495, Int.negSucc 137065030472765,
    Int.ofNat 158056163312653, Int.negSucc 84458474970731, Int.negSucc 17558475822660, Int.ofNat 79374622276255, Int.negSucc 73213547474706, Int.ofNat 22115584985622, Int.ofNat 27908177224708, Int.negSucc 43049055282075,
    Int.ofNat 23291454314790, Int.ofNat 6533839395850, Int.negSucc 22075834159370, Int.ofNat 15836780116646, Int.ofNat 509006430784, Int.negSucc 10924494229082, Int.ofNat 9488076144187, Int.negSucc 587520994719,
    Int.negSucc 6002588049759, Int.ofNat 5389429484078, Int.negSucc 219984385280, Int.negSucc 3730563759720, Int.ofNat 2964894855513, Int.ofNat 517187283573, Int.negSucc 2411571035378, Int.ofNat 1379870008374,
    Int.ofNat 1160457632027, Int.negSucc 1422112564184, Int.negSucc 446563099353, Int.ofNat 685880167563, Int.ofNat 531033038690, Int.ofNat 218744639684, Int.negSucc 655060089921, Int.negSucc 703157281549,
    Int.ofNat 611811371355, Int.ofNat 1150163062451, Int.ofNat 532887294846, Int.negSucc 148626594247, Int.negSucc 575728745517, Int.negSucc 623876149168, Int.negSucc 413417649874, Int.negSucc 222514933133,
    Int.negSucc 96386364633, Int.negSucc 32661401973, Int.negSucc 10572463978, Int.negSucc 2304145233, Int.negSucc 584393560, Int.negSucc 76288670, Int.negSucc 15482064, Int.negSucc 937854
],
  [
    Int.negSucc 118371718131684, Int.ofNat 273735822019911, Int.negSucc 383271689457542, Int.ofNat 561650245882377, Int.negSucc 799148098604816, Int.ofNat 1078096416331162, Int.negSucc 1368218737786396, Int.ofNat 1626519416474703,
    Int.negSucc 1798577741718673, Int.ofNat 1828132123166271, Int.negSucc 1670322373287301, Int.ofNat 1310127507436739, Int.negSucc 776358155664025, Int.ofNat 146989290496837, Int.ofNat 462323271826488, Int.negSucc 925152865294243,
    Int.ofNat 1140981625898066, Int.negSucc 1068844885998837, Int.ofNat 744833202962078, Int.negSucc 275215219063544, Int.negSucc 194419845820329, Int.ofNat 525290948106226, Int.negSucc 630428634815935, Int.ofNat 504557367296580,
    Int.negSucc 223778855333073, Int.negSucc 84330347312422, Int.ofNat 293998479183181, Int.negSucc 334268597028296, Int.ofNat 217143681596739, Int.negSucc 26807020669256, Int.negSucc 130092447911517, Int.ofNat 180572279668137,
    Int.negSucc 121698392500073, Int.ofNat 11672864183502, Int.ofNat 74378211226361, Int.negSucc 90972714666647, Int.ofNat 46855769244764, Int.ofNat 13779188801098, Int.negSucc 46662534737785, Int.ofNat 37492080905017,
    Int.negSucc 5355880608783, Int.negSucc 20311711499989, Int.ofNat 22682457762323, Int.negSucc 7098095791430, Int.negSucc 8737846593304, Int.ofNat 12400615134969, Int.negSucc 4691980830243, Int.negSucc 4178653501615,
    Int.ofNat 6611383880433, Int.negSucc 2350073103889, Int.negSucc 2560197458039, Int.ofNat 3062769693931, Int.negSucc 709715853524, Int.negSucc 1044115795783, Int.ofNat 1323816983200, Int.negSucc 313051372780,
    Int.negSucc 219553868529, Int.ofNat 462440259392, Int.negSucc 865450816190, Int.ofNat 48612101388, Int.ofNat 1423322148339, Int.negSucc 201509832080, Int.negSucc 1249355378953, Int.negSucc 22390589592,
    Int.ofNat 920617026228, Int.ofNat 914994923972, Int.ofNat 395548699345, Int.negSucc 357542319751, Int.negSucc 670014265225, Int.negSucc 551581932648, Int.negSucc 353742743714, Int.negSucc 170102534248,
    Int.negSucc 65072329441, Int.negSucc 22735958675, Int.negSucc 5465465194, Int.negSucc 1479115901, Int.negSucc 210049177, Int.negSucc 45240172, Int.negSucc 2952291, Int.negSucc 511945
],
  [
    Int.ofNat 872127059775321, Int.negSucc 1753431225603950, Int.ofNat 1777587666554088, Int.negSucc 1806973604762224, Int.ofNat 1825159265438098, Int.negSucc 1810024459256470, Int.ofNat 1735444906920437, Int.negSucc 1575375593234017,
    Int.ofNat 1310093021753916, Int.negSucc 934022777952450, Int.ofNat 464015767760245, Int.ofNat 56590549159002, Int.negSucc 558967288061062, Int.ofNat 960933096888426, Int.negSucc 1184556191927616, Int.ofNat 1181233246435473,
    Int.negSucc 949041599878380, Int.ofNat 543205871108261, Int.negSucc 64744622318725, Int.negSucc 362420154293902, Int.ofNat 629227486510713, Int.negSucc 674464078854564, Int.ofNat 507267203332162, Int.negSucc 205675668413264,
    Int.negSucc 110914421159210, Int.ofNat 325017447308359, Int.negSucc 369722459431865, Int.ofNat 253024229747123, Int.negSucc 52873293270067, Int.negSucc 125023788268492, Int.ofNat 200553602869601, Int.negSucc 156943076642006,
    Int.ofNat 43261831952036, Int.ofNat 63396953756505, Int.negSucc 104665600101929, Int.ofNat 73188425340508, Int.negSucc 6945413255168, Int.negSucc 43618995208433, Int.ofNat 50652698824764, Int.negSucc 22031863733041,
    Int.negSucc 12298033897918, Int.ofNat 26814279419933, Int.negSucc 17595003596838, Int.negSucc 1461221067826, Int.ofNat 12971352469351, Int.negSucc 10538641117473, Int.ofNat 1189388482513, Int.ofNat 6065806380388,
    Int.negSucc 6072331873336, Int.ofNat 1105435131991, Int.ofNat 2845230448187, Int.negSucc 3355892734139, Int.ofNat 1182675766251, Int.ofNat 1675599869787, Int.negSucc 2370661471800, Int.ofNat 768516832736,
    Int.ofNat 1652239015896, Int.negSucc 1869439868034, Int.negSucc 611601666863, Int.ofNat 1754514303189, Int.ofNat 353286371709, Int.negSucc 893197372735, Int.negSucc 528795780049, Int.ofNat 139035158131,
    Int.ofNat 964544991645, Int.ofNat 960246286228, Int.ofNat 43291246282, Int.negSucc 545872147124, Int.negSucc 641722876297, Int.negSucc 510667743608, Int.negSucc 276675878316, Int.negSucc 120997729610,
    Int.negSucc 45787956982, Int.negSucc 12220999437, Int.negSucc 3530631441, Int.negSucc 547757580, Int.negSucc 125111578, Int.negSucc 8822890, Int.negSucc 1617747, Int.ofNat 0
],
  [
    Int.negSucc 679159878025333, Int.ofNat 1339983725307465, Int.negSucc 1282568771581773, Int.ofNat 1182102568717343, Int.negSucc 1031370646270960, Int.ofNat 824892519906073, Int.negSucc 558994918847423, Int.ofNat 238399608507910,
    Int.ofNat 123021547911938, Int.negSucc 496762989458062, Int.ofNat 842618227271309, Int.negSucc 1110111505298022, Int.ofNat 1249975838456650, Int.negSucc 1224518722657311, Int.ofNat 1023079525974135, Int.negSucc 670298324018301,
    Int.ofNat 228574960942101, Int.ofNat 212225596259207, Int.negSucc 555510853866465, Int.ofNat 723925966411209, Int.negSucc 685348613174684, Int.ofNat 465211683949422, Int.negSucc 144015975589237, Int.negSucc 168145727458376,
    Int.ofNat 368166689809669, Int.negSucc 399163665061869, Int.ofNat 272765607037398, Int.negSucc 62914842220611, Int.negSucc 128174321546104, Int.ofNat 218980882015450, Int.negSucc 185986857622871, Int.ofNat 69952890840616,
    Int.ofNat 52333277895810, Int.negSucc 114612933514117, Int.ofNat 96805213163409, Int.negSucc 28274905236493, Int.negSucc 37183328074649, Int.ofNat 60884302253992, Int.negSucc 39092267908113, Int.negSucc 1686907680334,
    Int.ofNat 28522478789179, Int.negSucc 27667713986616, Int.ofNat 7575157291121, Int.ofNat 11855819561695, Int.negSucc 16134767157026, Int.ofNat 7103378704890, Int.ofNat 4702742378480, Int.negSucc 9231676548037,
    Int.ofNat 4805209075648, Int.ofNat 2355476973866, Int.negSucc 5436364796262, Int.ofNat 2678737532979, Int.ofNat 1789523400215, Int.negSucc 3091873992300, Int.ofNat 1154283422431, Int.ofNat 1599709306971,
    Int.negSucc 1650853676482, Int.negSucc 434534632871, Int.ofNat 815361662198, Int.ofNat 352563189325, Int.ofNat 309549787766, Int.negSucc 531542881178, Int.negSucc 856762589581, Int.ofNat 602076312950,
    Int.ofNat 1265851418191, Int.ofNat 528365685272, Int.negSucc 193735427090, Int.negSucc 618041430446, Int.negSucc 658526484659, Int.negSucc 411938374994, Int.negSucc 209390287564, Int.negSucc 86238557227,
    Int.negSucc 25757271418, Int.negSucc 7950162149, Int.negSucc 1354030748, Int.negSucc 327783278, Int.negSucc 25064656, Int.negSucc 4853241, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 55888523844178, Int.ofNat 134687111323580, Int.negSucc 202731183061800, Int.ofNat 313519899337146, Int.negSucc 462156369163696, Int.ofNat 639911718152125, Int.negSucc 833042223449739, Int.ofNat 1021696206175507,
    Int.negSucc 1180347813002703, Int.ofNat 1279402964918613, Int.negSucc 1289767359371622, Int.ofNat 1188778354408026, Int.negSucc 968204481583780, Int.ofNat 640685775721476, Int.negSucc 243478524606086, Int.negSucc 164172162818203,
    Int.ofNat 510864151614457, Int.negSucc 728863339129106, Int.ofNat 773763863909928, Int.negSucc 639779999763088, Int.ofNat 367901352717737, Int.negSucc 37798777891629, Int.negSucc 252522604002983, Int.ofNat 418617601075827,
    Int.negSucc 419575564629337, Int.ofNat 274193514080204, Int.negSucc 55599718035145, Int.negSucc 140740223071417, Int.ofNat 236797560880609, Int.negSucc 208159229113810, Int.ofNat 90755813839849, Int.ofNat 42085006430159,
    Int.negSucc 120124286005403, Int.ofNat 115350278306961, Int.negSucc 48791084939756, Int.negSucc 26900083618120, Int.ofNat 65323470064524, Int.negSucc 53251068481292, Int.ofNat 11179390119399, Int.ofNat 25338011761468,
    Int.negSucc 33834118239669, Int.ofNat 16634934481715, Int.ofNat 7030664187666, Int.negSucc 18083019744055, Int.ofNat 12186367459625, Int.ofNat 1178621253121, Int.negSucc 9124255587849, Int.ofNat 7317256206054,
    Int.negSucc 90510872648, Int.negSucc 4902666177917, Int.ofNat 3671759766449, Int.ofNat 180315945497, Int.negSucc 2004829018444, Int.ofNat 1711657116696, Int.negSucc 188400939673, Int.negSucc 743722512054,
    Int.ofNat 888757612512, Int.negSucc 753903354472, Int.negSucc 350386674526, Int.ofNat 1619367765766, Int.negSucc 48737298921, Int.negSucc 1460029903305, Int.ofNat 6791280695, Int.ofNat 1050547803365,
    Int.ofNat 907847796986, Int.ofNat 363802058745, Int.negSucc 424278567797, Int.negSucc 735216359958, Int.negSucc 555401897441, Int.negSucc 335789729259, Int.negSucc 151580545217, Int.negSucc 51144488527,
    Int.negSucc 16887830052, Int.negSucc 3174962027, Int.negSucc 814259741, Int.negSucc 67769574, Int.negSucc 13840726, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 604254752242554, Int.negSucc 1216278941258740, Int.ofNat 1238370468559243, Int.negSucc 1269117315006646, Int.ofNat 1300420357466167, Int.negSucc 1319827829759178, Int.ofNat 1313314620910392, Int.negSucc 1264305613943405,
    Int.ofNat 1158370939722909, Int.negSucc 983927974701903, Int.ofNat 738883842738577, Int.negSucc 431697369941021, Int.ofNat 86773662541747, Int.ofNat 258632339110231, Int.negSucc 555937416564286, Int.ofNat 756361679872903,
    Int.negSucc 820732177163294, Int.ofNat 733580716587512, Int.negSucc 511373425341418, Int.ofNat 204138729428436, Int.ofNat 112521725131582, Int.negSucc 358008196426813, Int.ofNat 468900299630157, Int.negSucc 424081890764539,
    Int.ofNat 252045962422969, Int.negSucc 25344875867616, Int.negSucc 167919018341026, Int.ofNat 258815645612220, Int.negSucc 225911688021489, Int.ofNat 104242646923596, Int.ofNat 36556100081195, Int.negSucc 126468720361437,
    Int.ofNat 132156316203381, Int.negSucc 68841011159684, Int.negSucc 14377294957856, Int.ofNat 66831318663124, Int.negSucc 66286632679880, Int.ofNat 26737706497696, Int.ofNat 17545037343239, Int.negSucc 37451868515443,
    Int.ofNat 26861308004027, Int.negSucc 1867678037588, Int.negSucc 16555481928889, Int.ofNat 17618487057341, Int.negSucc 5462870178182, Int.negSucc 6307946342452, Int.ofNat 9653538124037, Int.negSucc 4852429972273,
    Int.negSucc 2283106874323, Int.ofNat 5155923750388, Int.negSucc 3146668992203, Int.negSucc 401549218295, Int.ofNat 2945739613900, Int.negSucc 2445663788983, Int.negSucc 87696432892, Int.ofNat 2353840168884,
    Int.negSucc 1837114895706, Int.negSucc 1055572646756, Int.ofNat 2093619184758, Int.ofNat 413077915856, Int.negSucc 1159914712205, Int.negSucc 435428268676, Int.ofNat 257341519686, Int.ofNat 981335146676,
    Int.ofNat 981422004825, Int.negSucc 53358126568, Int.negSucc 660682569845, Int.negSucc 665818770695, Int.negSucc 495699643926, Int.negSucc 247854645300, Int.negSucc 95586945760, Int.negSucc 33830570710,
    Int.negSucc 7065529730, Int.negSucc 1919243443, Int.negSucc 174585803, Int.negSucc 37567686, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 570084468303129, Int.ofNat 1131017045030840, Int.negSucc 1102003391238253, Int.ofNat 1050411997213308, Int.negSucc 971131456543713, Int.ofNat 859214035338097, Int.negSucc 709710488023473, Int.ofNat 520749806690463,
    Int.negSucc 294520746900057, Int.ofNat 40018987774592, Int.ofNat 225972391065172, Int.negSucc 478827390551990, Int.ofNat 687613664914517, Int.negSucc 820444634875549, Int.ofNat 849875266668674, Int.negSucc 762604870710445,
    Int.ofNat 564540623535097, Int.negSucc 286744648478941, Int.negSucc 19151867497882, Int.ofNat 288352853640784, Int.negSucc 460514724844934, Int.ofNat 496845407413071, Int.negSucc 395391997313763, Int.ofNat 195594631637330,
    Int.ofNat 32489333508442, Int.negSucc 210489337709116, Int.ofNat 282069705085636, Int.negSucc 234509731633451, Int.ofNat 103909815791589, Int.ofNat 42127505046319, Int.negSucc 137278699159679, Int.ofNat 147353191433625,
    Int.negSucc 84103773790277, Int.negSucc 5270489685795, Int.ofNat 69138779731718, Int.negSucc 78468797419026, Int.ofNat 41252192551186, Int.ofNat 9356606793252, Int.negSucc 40294285759313, Int.ofNat 37106136548596,
    Int.negSucc 11359381759958, Int.negSucc 14022530063639, Int.ofNat 22761307901773, Int.negSucc 12869353731234, Int.negSucc 2979363498082, Int.ofNat 11881178006792, Int.negSucc 9522689706568, Int.ofNat 508472552835,
    Int.ofNat 6379319813003, Int.negSucc 6158736552006, Int.ofNat 792390527824, Int.ofNat 3839119578949, Int.negSucc 3545222645558, Int.ofNat 273757794945, Int.ofNat 2492280188980, Int.negSucc 1923294700791,
    Int.negSucc 756360939951, Int.ofNat 1348978986849, Int.ofNat 235801270582, Int.ofNat 42556704191, Int.negSucc 389254842297, Int.negSucc 834555030456, Int.ofNat 671533954342, Int.ofNat 1402256279068,
    Int.ofNat 417543877506, Int.negSucc 365713346172, Int.negSucc 685321070933, Int.negSucc 666406812587, Int.negSucc 375236932429, Int.negSucc 167894365402, Int.negSucc 63867547915, Int.negSucc 14927886446,
    Int.negSucc 4294612942, Int.negSucc 428966812, Int.negSucc 97157809, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 104144557936924, Int.negSucc 193369974482107, Int.ofNat 148527203093270, Int.negSucc 74533791241271, Int.negSucc 27362362954426, Int.ofNat 153887733168001, Int.negSucc 299645288721709, Int.ofNat 455563485766834,
    Int.negSucc 608966312333479, Int.ofNat 743194731482208, Int.negSucc 839033987180154, Int.ofNat 876980597184311, Int.negSucc 840786377339487, Int.ofNat 722393475815713, Int.negSucc 525758762805261, Int.ofNat 270819238837602,
    Int.ofNat 7703845740169, Int.negSucc 263386337063233, Int.ofNat 448411579691804, Int.negSucc 524688037897256, Int.ofNat 477095564843948, Int.negSucc 321347398901686, Int.ofNat 103186170645287, Int.ofNat 111654114051656,
    Int.negSucc 259350878740894, Int.ofNat 298456858221750, Int.negSucc 228209118777922, Int.ofNat 87890660871720, Int.ofNat 58679998988653, Int.negSucc 150449118154263, Int.ofNat 157993212881574, Int.negSucc 92213397691592,
    Int.negSucc 1294141544648, Int.ofNat 71403334004805, Int.negSucc 87316639179082, Int.ofNat 52173013640799, Int.ofNat 2228155665365, Int.negSucc 40752511127609, Int.ofNat 44358905907419, Int.negSucc 19531849649186,
    Int.negSucc 10329211765668, Int.ofNat 24937866053914, Int.negSucc 18444194953411, Int.ofNat 1070688849734, Int.ofNat 11914823249629, Int.negSucc 12112362651698, Int.ofNat 3273724183894, Int.ofNat 5333720386321,
    Int.negSucc 7220637101966, Int.ofNat 2383942142004, Int.ofNat 2819186185150, Int.negSucc 3352089467509, Int.ofNat 1259952024024, Int.ofNat 921035128248, Int.negSucc 1541016756871, Int.ofNat 811747049337,
    Int.negSucc 85265531117, Int.negSucc 687971079664, Int.ofNat 1518174773971, Int.ofNat 117419678883, Int.negSucc 1668541117845, Int.ofNat 128730091077, Int.ofNat 1350833139994, Int.ofNat 826460975767,
    Int.ofNat 162687330033, Int.negSucc 557192590764, Int.negSucc 800706665110, Int.negSucc 522208464046, Int.negSucc 276498706382, Int.negSucc 113494842946, Int.negSucc 29948015404, Int.negSucc 9126600495,
    Int.negSucc 1006195838, Int.negSucc 239655931, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 344874906804652, Int.negSucc 697472315052187, Int.ofNat 720445612726881, Int.negSucc 755231529013620, Int.ofNat 797838235555789, Int.negSucc 840870635082297, Int.ofNat 876276330338835, Int.negSucc 893086473447999,
    Int.ofNat 880692269447797, Int.negSucc 827977562198624, Int.ofNat 727350494083541, Int.negSucc 575548952538016, Int.ofNat 377366374030891, Int.negSucc 146784993429815, Int.negSucc 92662131555461, Int.ofNat 309344158496857,
    Int.negSucc 469809898375437, Int.ofNat 544079184377443, Int.negSucc 516927253932031, Int.ofNat 391830392640378, Int.negSucc 197429339194572, Int.negSucc 19650700395542, Int.ofNat 203039218807947, Int.negSucc 305038198679469,
    Int.ofNat 302271703938806, Int.negSucc 204916388016333, Int.ofNat 56409430945353, Int.ofNat 85075067144198, Int.negSucc 166553052115629, Int.ofNat 165217749813375, Int.negSucc 94879546625480, Int.negSucc 1583502395138,
    Int.ofNat 74648204639675, Int.negSucc 94262891582527, Int.ofNat 61545148190828, Int.negSucc 5046995059932, Int.negSucc 39114819972752, Int.ofNat 49369422708861, Int.negSucc 28060850896795, Int.negSucc 4170486152469,
    Int.ofNat 24338627278346, Int.negSucc 23027573223862, Int.ofNat 7261745762153, Int.ofNat 8911214520592, Int.negSucc 13631880281420, Int.ofNat 7324002534935, Int.ofNat 1823780734701, Int.negSucc 7010896637247,
    Int.ofNat 5322225710260, Int.negSucc 136685639182, Int.negSucc 3045768323664, Int.ofNat 3344830902986, Int.negSucc 1218194760912, Int.negSucc 1480552797515, Int.ofNat 2700938644411, Int.negSucc 1247138917878,
    Int.negSucc 1670621790011, Int.ofNat 2386338715694, Int.ofNat 602388061997, Int.negSucc 1697404309882, Int.negSucc 298533555234, Int.ofNat 689530074599, Int.ofNat 984411951556, Int.ofNat 836711749232,
    Int.negSucc 256659467404, Int.negSucc 828212595042, Int.negSucc 660457861594, Int.negSucc 425433616313, Int.negSucc 189501151685, Int.negSucc 57046424826, Int.negSucc 18423454727, Int.negSucc 2255049051,
    Int.negSucc 564351063, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 429375334795292, Int.ofNat 855223373063573, Int.negSucc 844406082622963, Int.ofNat 823532925626673, Int.negSucc 789693247050970, Int.ofNat 737966274552804, Int.negSucc 664440455101219, Int.ofNat 564556234797106,
    Int.negSucc 436987898345003, Int.ofNat 282045855630901, Int.negSucc 106040081212213, Int.negSucc 81029446876701, Int.ofNat 262093997670197, Int.negSucc 417428646270239, Int.ofNat 524281128578652, Int.negSucc 563929660282787,
    Int.ofNat 524559903715347, Int.negSucc 407953741379535, Int.ofNat 231561346551295, Int.negSucc 27957643165245, Int.negSucc 159922665822327, Int.ofNat 290300165484228, Int.negSucc 332869684329573, Int.ofNat 281789576009017,
    Int.negSucc 157962329296831, Int.ofNat 5715820133176, Int.ofNat 122556236123771, Int.negSucc 185438153017602, Int.ofNat 168232693942418, Int.negSucc 89242049198472, Int.negSucc 9651596619318, Int.ofNat 83039269006960,
    Int.negSucc 102231054108722, Int.ofNat 69090408875933, Int.negSucc 10099037805090, Int.negSucc 39404077405859, Int.ofNat 55038947170358, Int.negSucc 36746313887320, Int.ofNat 2383440832501, Int.ofNat 24015010220777,
    Int.negSucc 28232030860547, Int.ofNat 14260309563731, Int.ofNat 5102145268153, Int.negSucc 15563812270619, Int.ofNat 12388486838201, Int.negSucc 1981768478509, Int.negSucc 6978598030017, Int.ofNat 8610916078906,
    Int.negSucc 3281134340751, Int.negSucc 3126866005635, Int.ofNat 5513526988762, Int.negSucc 2592449757485, Int.negSucc 1664074403771, Int.ofNat 3530106832949, Int.negSucc 1667748996365, Int.negSucc 1693298871091,
    Int.ofNat 2166731355333, Int.ofNat 434538213754, Int.negSucc 755339553435, Int.negSucc 266888631164, Int.negSucc 440793287347, Int.ofNat 783635632895, Int.ofNat 1453905494451, Int.ofNat 176136757595,
    Int.negSucc 670173549383, Int.negSucc 744342062856, Int.negSucc 608278509303, Int.negSucc 296497926159, Int.negSucc 103143517243, Int.negSucc 35327062813, Int.negSucc 4832641819, Int.negSucc 1269789892,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 157938471736093, Int.negSucc 306779933053832, Int.ofNat 279373475613593, Int.negSucc 233495673500268, Int.ofNat 169149513492199, Int.negSucc 86914003553909, Int.negSucc 11367226786734, Int.ofNat 122246640677327,
    Int.negSucc 239658224905716, Int.ofNat 355241396566339, Int.negSucc 457570750462370, Int.ofNat 534011178829343, Int.negSucc 571004838230965, Int.ofNat 557920111556946, Int.negSucc 488489934846499, Int.ofNat 365286229832470,
    Int.negSucc 200418016037567, Int.ofNat 16729590703617, Int.ofNat 155487134510522, Int.negSucc 284164268609629, Int.ofNat 342831471970130, Int.negSucc 320139851979943, Int.ofNat 223805415193766, Int.negSucc 82866829759878,
    Int.negSucc 60897327556148, Int.ofNat 164460680532378, Int.negSucc 198567461539031, Int.ofNat 159928421438837, Int.negSucc 70566793762435, Int.negSucc 27926809104638, Int.ofNat 95656129559438, Int.negSucc 108847177655624,
    Int.ofNat 70981295039250, Int.negSucc 9335002683677, Int.negSucc 42823033812000, Int.ofNat 60651023875133, Int.negSucc 42556919520442, Int.ofNat 6238518059587, Int.ofNat 24602715361651, Int.negSucc 32756889974594,
    Int.ofNat 19335708334405, Int.ofNat 2381170129096, Int.negSucc 16854064037740, Int.ofNat 16244162292828, Int.negSucc 4728591202347, Int.negSucc 6792267060912, Int.ofNat 10245002961970, Int.negSucc 5305846379251,
    Int.negSucc 2491944757921, Int.ofNat 6182503531963, Int.negSucc 3218165822390, Int.negSucc 1088998354112, Int.ofNat 2832370693024, Int.negSucc 1799658475483, Int.negSucc 327143258106, Int.ofNat 1164342611469,
    Int.negSucc 619328184935, Int.ofNat 757038097963, Int.ofNat 282030897679, Int.negSucc 1605197645379, Int.ofNat 302265129216, Int.ofNat 1742674849038, Int.ofNat 621785889896, Int.negSucc 269978341772,
    Int.negSucc 719250690610, Int.negSucc 801268028445, Int.negSucc 432994366061, Int.negSucc 176901650660, Int.negSucc 64329689503, Int.negSucc 9910170610, Int.negSucc 2731972192, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 173969428227599, Int.negSucc 354063601021661, Int.ofNat 372093437687275, Int.negSucc 400545575201694, Int.ofNat 437051878452317, Int.negSucc 477989670449716, Int.ofNat 518453314676180, Int.negSucc 552448753323281,
    Int.ofNat 572673136358115, Int.negSucc 571907352715574, Int.ofNat 542734433229884, Int.negSucc 480580718940760, Int.ofNat 383135065338127, Int.negSucc 254594535293396, Int.ofNat 103664766958391, Int.ofNat 52890799227388,
    Int.negSucc 195347788910383, Int.ofNat 300615054643322, Int.negSucc 350375815952725, Int.ofNat 333803513617938, Int.negSucc 253928254045923, Int.ofNat 128874241858887, Int.ofNat 11464888125313, Int.negSucc 130275733571411,
    Int.ofNat 197794313539877, Int.negSucc 197335672253201, Int.ofNat 136165582104354, Int.negSucc 40229654631590, Int.negSucc 52634198225401, Int.ofNat 108230268970919, Int.negSucc 110827630027925, Int.ofNat 66878368529783,
    Int.negSucc 3671563263758, Int.negSucc 47198903904054, Int.ofNat 64201125625417, Int.negSucc 45281252928955, Int.ofNat 7942455858301, Int.ofNat 24374077736599, Int.negSucc 35029517787450, Int.ofNat 22754225834411,
    Int.negSucc 287069851514, Int.negSucc 16025223957683, Int.ofNat 18047308092603, Int.negSucc 7604795403777, Int.negSucc 4961384650721, Int.ofNat 10008480672185, Int.negSucc 6900023959559, Int.negSucc 61673160786,
    Int.ofNat 5084769881330, Int.negSucc 4221332211719, Int.ofNat 937899566050, Int.ofNat 1490115450170, Int.negSucc 2425241652977, Int.ofNat 1760522411812, Int.ofNat 186093193450, Int.negSucc 2059745876524,
    Int.ofNat 2076779334940, Int.ofNat 976844073782, Int.negSucc 2247463596950, Int.negSucc 176490573317, Int.ofNat 1471613257443, Int.ofNat 907762787001, Int.ofNat 366808561144, Int.negSucc 541090766010,
    Int.negSucc 958370783802, Int.negSucc 586677204196, Int.negSucc 287502071550, Int.negSucc 111185363074, Int.negSucc 19459546648, Int.negSucc 5624648631, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 284299151987500, Int.ofNat 567457526052515, Int.negSucc 564611297303443, Int.ofNat 557620533173262, Int.negSucc 545293692185821, Int.ofNat 523721796419465, Int.negSucc 490631950533718, Int.ofNat 441867434886753,
    Int.negSucc 375779588831984, Int.ofNat 290427198692158, Int.negSucc 187629101847221, Int.ofNat 70934983578230, Int.ofNat 51662210044104, Int.negSucc 169370840187828, Int.ofNat 268737422905229, Int.negSucc 335406142383115,
    Int.ofNat 357971183070753, Int.negSucc 329259146815551, Int.ofNat 252162472889489, Int.negSucc 137795143034290, Int.ofNat 8604658466416, Int.ofNat 109204797576086, Int.negSucc 188683220089692, Int.ofNat 212357993045643,
    Int.negSucc 177168551763687, Int.ofNat 97042222794195, Int.negSucc 397881200724, Int.negSucc 80567856771008, Int.ofNat 119776335610942, Int.negSucc 108489026421239, Int.ofNat 58197477032598, Int.ofNat 5486266832643,
    Int.negSucc 53293196853962, Int.ofNat 67192914578704, Int.negSucc 47165129255910, Int.ofNat 8913046826952, Int.ofNat 24316772126252, Int.negSucc 36793308703195, Int.ofNat 26616644149847, Int.negSucc 3882851901186,
    Int.negSucc 14521857901967, Int.ofNat 19636828472644, Int.negSucc 11689365687338, Int.negSucc 1672350741262, Int.ofNat 9754820515240, Int.negSucc 9352791938178, Int.ofNat 3351784206899, Int.ofNat 3603621658645,
    Int.negSucc 6079352704242, Int.ofNat 3741201850751, Int.ofNat 670512672072, Int.negSucc 3630492559343, Int.ofNat 3329746915574, Int.negSucc 223581713136, Int.negSucc 2916496975898, Int.ofNat 2593018680690,
    Int.ofNat 1182698643765, Int.negSucc 1994529092272, Int.negSucc 285738624768, Int.ofNat 584988981501, Int.ofNat 881740472547, Int.ofNat 1139387302073, Int.negSucc 203637873654, Int.negSucc 1012443890783,
    Int.negSucc 730642072361, Int.negSucc 442044697088, Int.negSucc 182228428855, Int.negSucc 36610255194, Int.negSucc 11088593015, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 132427103018932, Int.negSucc 259526051389756, Int.ofNat 243900281277563, Int.negSucc 217215656754100, Int.ofNat 179656959549528, Int.negSucc 130598815875250, Int.ofNat 71014672687905, Int.negSucc 1639358939858,
    Int.negSucc 74315639532865, Int.ofNat 153312635389316, Int.negSucc 228817856472428, Int.ofNat 294077297370289, Int.negSucc 340180752548092, Int.ofNat 359603549601425, Int.negSucc 345620077044690, Int.ofNat 295931319882045,
    Int.negSucc 213108018009855, Int.ofNat 106258192389172, Int.ofNat 9203053726286, Int.negSucc 114272034527001, Int.ofNat 188868687596602, Int.negSucc 218388725447335, Int.ofNat 196933935578929, Int.negSucc 131533461065741,
    Int.ofNat 41285478810567, Int.ofNat 47888303165853, Int.negSucc 109310473033098, Int.ofNat 127201938053072, Int.negSucc 99600394547822, Int.ofNat 41999574263913, Int.ofNat 20335063678748, Int.negSucc 62998581243033,
    Int.ofNat 70744138124885, Int.negSucc 46926520458562, Int.ofNat 7038663020459, Int.ofNat 27372026378028, Int.negSucc 40121622232465, Int.ofNat 30218016956611, Int.negSucc 6448395601963, Int.negSucc 14860359574774,
    Int.ofNat 22363668407371, Int.negSucc 15520612495346, Int.ofNat 926774978350, Int.ofNat 10570771961067, Int.negSucc 12293090407016, Int.ofNat 5839537107027, Int.ofNat 2971500725107, Int.negSucc 7725802371492,
    Int.ofNat 5831804064655, Int.ofNat 439386371618, Int.negSucc 4522048381797, Int.ofNat 3718763882119, Int.negSucc 321665221575, Int.negSucc 2500943769514, Int.ofNat 2299985666207, Int.ofNat 438006540404,
    Int.negSucc 912661945353, Int.ofNat 195842165419, Int.negSucc 710232165395, Int.ofNat 508667539634, Int.ofNat 1848427115979, Int.ofNat 236913309645, Int.negSucc 886457593662, Int.negSucc 823311773831,
    Int.negSucc 641435163482, Int.negSucc 282810673610, Int.negSucc 66028661056, Int.negSucc 20945120140, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 89860539377568, Int.negSucc 183783930966263, Int.ofNat 195331981796797, Int.negSucc 214086067457207, Int.ofNat 238347268470314, Int.negSucc 266718246738605, Int.ofNat 296066143104552, Int.negSucc 323616131615045,
    Int.ofNat 344680126771221, Int.negSucc 355439144883472, Int.ofNat 350606150484044, Int.negSucc 327049772249078, Int.ofNat 281585840677916, Int.negSucc 215035223600445, Int.ofNat 130109387896061, Int.negSucc 34537339763297,
    Int.negSucc 61295712821301, Int.ofNat 144186884240309, Int.negSucc 200689090704550, Int.ofNat 220952541019306, Int.negSucc 199764099856581, Int.ofNat 142248892209193, Int.negSucc 60022181728079, Int.negSucc 26020277972527,
    Int.ofNat 95255911382288, Int.negSucc 129608660639084, Int.ofNat 121907610126425, Int.negSucc 78552020905713, Int.ofNat 16209290442432, Int.ofNat 40579163539823, Int.negSucc 72991704853346, Int.ofNat 71278417990090,
    Int.negSucc 41131680088791, Int.ofNat 62176950291, Int.ofNat 33042904186667, Int.negSucc 43460926515330, Int.ofNat 30948216840102, Int.negSucc 5878379469561, Int.negSucc 16730591723069, Int.ofNat 24885858137260,
    Int.negSucc 17220116108296, Int.ofNat 1681857917849, Int.ofNat 11280008780651, Int.negSucc 14076019677122, Int.ofNat 6891017945500, Int.ofNat 2726111454286, Int.negSucc 7867749701569, Int.ofNat 6557149486645,
    Int.negSucc 261960242527, Int.negSucc 4127702544712, Int.ofNat 3462601440834, Int.negSucc 904479057744, Int.negSucc 1025887422458, Int.ofNat 1792680648081, Int.negSucc 1136664901232, Int.ofNat 484197853742,
    Int.ofNat 1140596740075, Int.negSucc 1980246004266, Int.negSucc 61409766630, Int.ofNat 2240353260046, Int.ofNat 656214622018, Int.negSucc 516219959643, Int.negSucc 814930507914, Int.negSucc 875211686263,
    Int.negSucc 414718105374, Int.negSucc 114220079752, Int.negSucc 37927649983, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 173273610671394, Int.ofNat 346199332882923, Int.negSucc 345347555954274, Int.ofNat 342769809895663, Int.negSucc 337596181190596, Int.ofNat 327823984026195, Int.negSucc 311762931034866, Int.ofNat 287280510855132,
    Int.negSucc 252628570338369, Int.ofNat 206849547295594, Int.negSucc 149581772398052, Int.ofNat 82893294910057, Int.negSucc 9478343380439, Int.negSucc 64224170091330, Int.ofNat 132094900803841, Int.negSucc 184561802919307,
    Int.ofNat 215034637032028, Int.negSucc 216196259545844, Int.ofNat 187319753175803, Int.negSucc 130701957401537, Int.ofNat 56355287083281, Int.ofNat 21914024413622, Int.negSucc 87895653662218, Int.ofNat 126518774632575,
    Int.negSucc 130337459821167, Int.ofNat 99257665985109, Int.negSucc 45212125685583, Int.negSucc 14542477153179, Int.ofNat 60353475512338, Int.negSucc 78143178468831, Int.ofNat 65435489741704, Int.negSucc 30169195436657,
    Int.negSucc 10131104025011, Int.ofNat 38368207563291, Int.negSucc 44423880688061, Int.ofNat 28904197559700, Int.negSucc 3192650401482, Int.negSucc 18189814311228, Int.ofNat 25766832679799, Int.negSucc 17522842605215,
    Int.ofNat 1843798771258, Int.ofNat 10721594821013, Int.negSucc 14310870579472, Int.ofNat 7925934002878, Int.ofNat 1592499875894, Int.negSucc 6818625340532, Int.ofNat 6822735982169, Int.negSucc 2177272558506,
    Int.negSucc 2543139115204, Int.ofNat 3665825819711, Int.negSucc 2438871023163, Int.ofNat 525352892275, Int.ofNat 1750887444695, Int.negSucc 2817977634730, Int.ofNat 1534438446687, Int.ofNat 2058789003623,
    Int.negSucc 2742546255266, Int.negSucc 513016039834, Int.ofNat 2097595610603, Int.ofNat 888880977814, Int.ofNat 119127835717, Int.negSucc 662077946908, Int.negSucc 1116596900423, Int.negSucc 572780626199,
    Int.negSucc 189598001378, Int.negSucc 65874339445, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 83567820647664, Int.negSucc 163919287156939, Int.ofNat 155399834200969, Int.negSucc 140198001617887, Int.ofNat 119294492162825, Int.negSucc 91355373100849, Int.ofNat 57683635615529, Int.negSucc 17665740906228,
    Int.negSucc 26343196587440, Int.ofNat 73372253764376, Int.negSucc 119414264385222, Int.ofNat 161442020927307, Int.negSucc 194129926827746, Int.ofNat 213277189510974, Int.negSucc 214397276462797, Int.ofNat 194995831210396,
    Int.negSucc 155224741421187, Int.ofNat 98044257591252, Int.negSucc 31022379787666, Int.negSucc 36530903597003, Int.ofNat 92379513988348, Int.negSucc 126605603321545, Int.ofNat 131999712605542, Int.negSucc 108089157204512,
    Int.ofNat 61744912323974, Int.negSucc 5332974700079, Int.negSucc 44610354736351, Int.ofNat 74740032063838, Int.negSucc 77179373479916, Int.ofNat 53923424659839, Int.negSucc 16264406384739, Int.negSucc 21029768925321,
    Int.ofNat 43071537108773, Int.negSucc 43634110111865, Int.ofNat 26007941178373, Int.negSucc 86075421568, Int.negSucc 19680928161539, Int.ofNat 26158192512169, Int.negSucc 18289092118176, Int.ofNat 2547475562700,
    Int.ofNat 10080490751090, Int.negSucc 14601377523834, Int.ofNat 9973180439918, Int.negSucc 413922246512, Int.negSucc 6269652380007, Int.ofNat 7898385930944, Int.negSucc 4601538904755, Int.negSucc 974801473371,
    Int.ofNat 4745991478341, Int.negSucc 4456601054723, Int.ofNat 1252231120608, Int.ofNat 2318662339403, Int.negSucc 3751099934205, Int.ofNat 1869021557921, Int.ofNat 2344749024651, Int.negSucc 2715142924925,
    Int.negSucc 494815815807, Int.ofNat 1344953146366, Int.ofNat 790039241603, Int.ofNat 968841370757, Int.negSucc 348345533009, Int.negSucc 1319873936747, Int.negSucc 741417024646, Int.negSucc 302126725072,
    Int.negSucc 109790565742, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 53452281332596, Int.negSucc 109246117031571, Int.ofNat 115710008434162, Int.negSucc 126373850125036, Int.ofNat 140108191656588, Int.negSucc 156415212115841, Int.ofNat 173390066367330, Int.negSucc 189811938975808,
    Int.ofNat 202917398799339, Int.negSucc 210865791127476, Int.ofNat 210490928774191, Int.negSucc 200090485309442, Int.ofNat 177468944281685, Int.negSucc 142627202897705, Int.ofNat 96432583892215, Int.negSucc 42242713001189,
    Int.negSucc 14606576255168, Int.ofNat 67542322423081, Int.negSucc 108391298143013, Int.ofNat 131140852125339, Int.negSucc 130471095748157, Int.ofNat 107096729228930, Int.negSucc 64728693490452, Int.ofNat 13229591013064,
    Int.ofNat 35551928990397, Int.negSucc 70050150046740, Int.ofNat 81251525256644, Int.negSucc 68717379121439, Int.ofNat 36945441093302, Int.ofNat 1292911846262, Int.negSucc 32960794785866, Int.ofNat 47985543740006,
    Int.negSucc 41907967305397, Int.ofNat 21375617463562, Int.ofNat 4547465913342, Int.negSucc 23226564735389, Int.ofNat 27615453883157, Int.negSucc 18941909674942, Int.ofNat 2517583861756, Int.ofNat 11330350459482,
    Int.negSucc 16202166946908, Int.ofNat 11924899577675, Int.negSucc 1683790922524, Int.negSucc 7169374318732, Int.ofNat 9764792479269, Int.negSucc 6054419272216, Int.negSucc 518024333338, Int.ofNat 5936497380377,
    Int.negSucc 5899341762389, Int.ofNat 1152234795650, Int.ofNat 2940455855395, Int.negSucc 3598293435631, Int.ofNat 1678372416691, Int.ofNat 1666148349556, Int.negSucc 1995746063257, Int.ofNat 186355652599,
    Int.ofNat 120283216181, Int.ofNat 312740042109, Int.ofNat 1898758738070, Int.ofNat 95044541598, Int.negSucc 1422541455040, Int.negSucc 892415299811, Int.negSucc 462353385859, Int.negSucc 175664905187,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 101881925476402, Int.ofNat 203658408374284, Int.negSucc 202775057138733, Int.ofNat 201150777020893, Int.negSucc 197628553546687, Int.ofNat 191886889542509, Int.negSucc 182263840541402, Int.ofNat 168441209814511,
    Int.negSucc 148611665502205, Int.ofNat 123122771613032, Int.negSucc 90758589186289, Int.ofNat 53440875333744, Int.negSucc 11491428151881, Int.negSucc 30931606307629, Int.ofNat 71491869158195, Int.negSucc 104384316012207,
    Int.ofNat 126282729158058, Int.negSucc 132462925294273, Int.ofNat 121505724928530, Int.negSucc 93883062710798, Int.ofNat 53067574274471, Int.negSucc 6723134760939, Int.negSucc 37543538770865, Int.ofNat 69193458293890,
    Int.negSucc 82905226772545, Int.ofNat 74835946444956, Int.negSucc 48811557884138, Int.ofNat 12950220481751, Int.ofNat 22249537077958, Int.negSucc 44836051524675, Int.ofNat 50062411133365, Int.negSucc 36658038733382,
    Int.ofNat 12373831330224, Int.ofNat 12317508893969, Int.negSucc 28108061288746, Int.ofNat 28815818029966, Int.negSucc 17058977947442, Int.negSucc 112115778377, Int.ofNat 14186918926619, Int.negSucc 18095866272830,
    Int.ofNat 12030601283989, Int.negSucc 1034275185656, Int.negSucc 8574107498781, Int.ofNat 11131851723895, Int.negSucc 6009942008963, Int.negSucc 1017417483920, Int.ofNat 6164529902941, Int.negSucc 6140946882028,
    Int.ofNat 1087002204042, Int.ofNat 2853211316182, Int.negSucc 2832834024808, Int.ofNat 1576869146462, Int.ofNat 236233641877, Int.negSucc 1041045308677, Int.ofNat 1413198199350, Int.negSucc 1240342283745,
    Int.negSucc 435290088328, Int.ofNat 2708764067199, Int.ofNat 578331799132, Int.negSucc 1354129215409, Int.negSucc 985563081116, Int.negSucc 679731489880, Int.negSucc 269924122605, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 42047388910507, Int.negSucc 82087847798932, Int.ofNat 77416163806653, Int.negSucc 68646967645492, Int.ofNat 57030827065423, Int.negSucc 41265945227814, Int.ofNat 22665325407162, Int.negSucc 470771987140,
    Int.negSucc 23669998377185, Int.ofNat 49452966643695, Int.negSucc 74695677153539, Int.ofNat 97693255264057, Int.negSucc 115960005569986, Int.ofNat 126722159748169, Int.negSucc 128248484688506, Int.ofNat 118100139161333,
    Int.negSucc 97112720719286, Int.ofNat 65296560756635, Int.negSucc 27426331793669, Int.negSucc 12877114146670, Int.ofNat 48146443265097, Int.negSucc 73099156981261, Int.ofNat 82529465737002, Int.negSucc 74458576000045,
    Int.ofNat 51511957591236, Int.negSucc 18458606677720, Int.negSucc 14846324649636, Int.ofNat 40605162713852, Int.negSucc 51211971520581, Int.ofNat 44869772486492, Int.negSucc 25308951444792, Int.negSucc 208632655684,
    Int.ofNat 21338222751849, Int.negSucc 31015518326095, Int.ofNat 27055821465457, Int.negSucc 12190455259249, Int.negSucc 4798578312632, Int.ofNat 16508365229891, Int.negSucc 18442923653682, Int.ofNat 10396469449381,
    Int.ofNat 783482057098, Int.negSucc 9087749996692, Int.ofNat 11134270855566, Int.negSucc 5501137774395, Int.negSucc 1354471848034, Int.ofNat 5354486802815, Int.negSucc 5646595271793, Int.ofNat 1877400486594,
    Int.ofNat 1830028743867, Int.negSucc 2381272537075, Int.ofNat 2127444149826, Int.negSucc 1258724318780, Int.negSucc 424204431765, Int.ofNat 2758191381690, Int.negSucc 2319037419554, Int.negSucc 1194696355719,
    Int.ofNat 3183381572116, Int.ofNat 961644244721, Int.negSucc 1051813667263, Int.negSucc 973501610796, Int.negSucc 960312097911, Int.negSucc 398459419083, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 37737465924968, Int.negSucc 76818331113397, Int.ofNat 79811708119935, Int.negSucc 85225495238737, Int.ofNat 91685210985501, Int.negSucc 99688145294874, Int.ofNat 107413359375717, Int.negSucc 115044967160476,
    Int.ofNat 120299298361335, Int.negSucc 123101956958918, Int.ofNat 120989511925956, Int.negSucc 113949851413661, Int.ofNat 100104192533503, Int.negSucc 80156191376714, Int.ofNat 53963651759740, Int.negSucc 23633909865392,
    Int.negSucc 8372403276032, Int.ofNat 38626597508436, Int.negSucc 62674093077646, Int.ofNat 77463215443807, Int.negSucc 79360606677672, Int.ofNat 68605958778061, Int.negSucc 46039612615525, Int.ofNat 16681644155581,
    Int.ofNat 13440605642281, Int.negSucc 37632556691012, Int.ofNat 49651333896673, Int.negSucc 47727268348932, Int.ofNat 32492866753725, Int.negSucc 9790128730200, Int.negSucc 12527808934800, Int.ofNat 27898843879195,
    Int.negSucc 30481906126293, Int.ofNat 22036424866080, Int.negSucc 6359550678592, Int.negSucc 9322610681673, Int.ofNat 17485688008904, Int.negSucc 17164266985095, Int.ofNat 8666974215347, Int.ofNat 2262446222566,
    Int.negSucc 8899558246344, Int.ofNat 10481829194539, Int.negSucc 5758308775142, Int.negSucc 870661422206, Int.ofNat 4644036951906, Int.negSucc 5530769831337, Int.ofNat 3400568162348, Int.ofNat 488210033758,
    Int.negSucc 2863641779607, Int.ofNat 3373922577057, Int.negSucc 2078580466311, Int.negSucc 496832583250, Int.ofNat 3673614301104, Int.negSucc 2795675220175, Int.negSucc 1635700007757, Int.ofNat 3164680921638,
    Int.ofNat 1087189177311, Int.negSucc 480317208161, Int.negSucc 811182730530, Int.negSucc 1304119012822, Int.negSucc 565256385211, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 56625986033099, Int.ofNat 113042035235420, Int.negSucc 112073311049952, Int.ofNat 110437133220419, Int.negSucc 107487015212675, Int.ofNat 103192211192122, Int.negSucc 96621825817253, Int.ofNat 87841641475015,
    Int.negSucc 75801902045077, Int.ofNat 61008928749099, Int.negSucc 42650091106611, Int.ofNat 22089330543176, Int.ofNat 771764577573, Int.negSucc 23471751936375, Int.ofNat 45092432950118, Int.negSucc 62478292978985,
    Int.ofNat 74040695391367, Int.negSucc 77366356528235, Int.ofNat 71439789609886, Int.negSucc 56688474381957, Int.ofNat 34179506766672, Int.negSucc 8260075443278, Int.negSucc 17778540272908, Int.ofNat 37786911159093,
    Int.negSucc 48673055096885, Int.ofNat 47707293151484, Int.negSucc 35370128359693, Int.ofNat 16116422284819, Int.ofNat 5912016421289, Int.negSucc 22521100749379, Int.ofNat 30704960338419, Int.negSucc 27628517118526,
    Int.ofNat 15515896028759, Int.negSucc 563369415840, Int.negSucc 12942805345913, Int.ofNat 18380857745465, Int.negSucc 15663357410926, Int.ofNat 7346877922171, Int.ofNat 3327086098730, Int.negSucc 9525558967127,
    Int.ofNat 10502017012524, Int.negSucc 6552894480797, Int.negSucc 258298449432, Int.ofNat 5189244305797, Int.negSucc 6412283676359, Int.ofNat 4618388498500, Int.negSucc 169232038851, Int.negSucc 4068165763879,
    Int.ofNat 4759689341147, Int.negSucc 1926081631652, Int.negSucc 1167548549578, Int.ofNat 3789085726751, Int.negSucc 2606536230258, Int.negSucc 1496652846167, Int.ofNat 2622355998858, Int.ofNat 829946093045,
    Int.ofNat 349141402502, Int.negSucc 468659320386, Int.negSucc 1702768226247, Int.negSucc 770804161652, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16181323513099, Int.negSucc 31248427790497, Int.ofNat 28634407936680, Int.negSucc 23799518859947, Int.ofNat 17412961834731, Int.negSucc 8924483121077, Int.negSucc 1044413934503, Int.ofNat 12615743649040,
    Int.negSucc 25163216311418, Int.ofNat 38082357207686, Int.negSucc 50732172023613, Int.ofNat 61593766725136, Int.negSucc 70184445319941, Int.ofNat 74245988912851, Int.negSucc 73937464662686, Int.ofNat 67022502658874,
    Int.negSucc 55003888523615, Int.ofNat 36900436709922, Int.negSucc 15920372817330, Int.negSucc 6698745141378, Int.ofNat 26948545548361, Int.negSucc 41817285576509, Int.ofNat 49060023164499, Int.negSucc 46150725473873,
    Int.ofNat 35326740632339, Int.negSucc 17038618726232, Int.negSucc 2411503207008, Int.ofNat 19767567368191, Int.negSucc 29846444615560, Int.ofNat 30172688146407, Int.negSucc 22352231743904, Int.ofNat 7876046487891,
    Int.ofNat 6368944870533, Int.negSucc 16653268861866, Int.ofNat 19609544393562, Int.negSucc 14173927441480, Int.ofNat 4885070081679, Int.ofNat 5358185412387, Int.negSucc 11544704720704, Int.ofNat 11278985566813,
    Int.negSucc 6363692347620, Int.negSucc 831094223510, Int.ofNat 6871910236125, Int.negSucc 7742030808808, Int.ofNat 4550848127314, Int.ofNat 398911081297, Int.negSucc 5136911632991, Int.ofNat 5526741304996,
    Int.negSucc 1155354263465, Int.negSucc 1956682746767, Int.ofNat 3145516764961, Int.negSucc 1992663380005, Int.negSucc 720865587750, Int.ofNat 1689895937085, Int.ofNat 151033709050, Int.ofNat 1367608718792,
    Int.ofNat 55879907651, Int.negSucc 2138045835328, Int.negSucc 1010609900832, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27476440220438, Int.negSucc 55894020579922, Int.ofNat 56845504671215, Int.negSucc 59525826475512, Int.ofNat 61872761558560, Int.negSucc 65457116532776, Int.ofNat 67996879266768, Int.negSucc 70891507297243,
    Int.ofNat 71697047292184, Int.negSucc 71626633993146, Int.ofNat 68328985468909, Int.negSucc 62881123488637, Int.ofNat 53557636907883, Int.negSucc 41434124588789, Int.ofNat 26151287957418, Int.negSucc 8894597106499,
    Int.negSucc 8753562846531, Int.ofNat 25682473906174, Int.negSucc 38610304682370, Int.ofNat 47230681891966, Int.negSucc 48115737816825, Int.ofNat 42786282159719, Int.negSucc 30042006265283, Int.ofNat 13453066385657,
    Int.ofNat 4639385946571, Int.negSucc 20421392173812, Int.ofNat 29765494448011, Int.negSucc 31860927352256, Int.ofNat 25000958614555, Int.negSucc 12721243925243, Int.negSucc 1892899458901, Int.ofNat 14380618055151,
    Int.negSucc 20147808796831, Int.ofNat 19039212708977, Int.negSucc 10968516834078, Int.ofNat 39186404727, Int.ofNat 8951543624821, Int.negSucc 13462598834423, Int.ofNat 11325354090804, Int.negSucc 4203520317992,
    Int.negSucc 2993261704866, Int.ofNat 8384893354568, Int.negSucc 8320896339243, Int.ofNat 3226537666843, Int.ofNat 1806055450819, Int.negSucc 5325302118223, Int.ofNat 5298674560165, Int.negSucc 510830288570,
    Int.negSucc 2312540437805, Int.ofNat 2207431266542, Int.negSucc 1396120300699, Int.ofNat 480300277872, Int.ofNat 643862710419, Int.negSucc 868063153791, Int.ofNat 2450860320304, Int.ofNat 727133370338,
    Int.negSucc 2582127939172, Int.negSucc 1274247266267, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 30522756221318, Int.ofNat 60762832052883, Int.negSucc 59847298341246, Int.ofNat 58277859504275, Int.negSucc 55778143561385, Int.ofNat 52399992679494, Int.negSucc 47586544358379, Int.ofNat 41672029315413,
    Int.negSucc 33823224556707, Int.ofNat 24910144998154, Int.negSucc 13931455348973, Int.ofNat 2529945369316, Int.ofNat 10263511153076, Int.negSucc 21975532284414, Int.ofNat 33349425881511, Int.negSucc 41455987369038,
    Int.ofNat 46803272270878, Int.negSucc 46993417332571, Int.ofNat 42593654808786, Int.negSucc 33099978467816, Int.ofNat 19560514795420, Int.negSucc 4170519027116, Int.negSucc 11540108685687, Int.ofNat 23692211135296,
    Int.negSucc 31149417378230, Int.ofNat 31403356011003, Int.negSucc 24963253488416, Int.ofNat 13549728731535, Int.ofNat 598014602471, Int.negSucc 12512189653638, Int.ofNat 20163644734273, Int.negSucc 20706724188073,
    Int.ofNat 14526191966265, Int.negSucc 4848790600368, Int.negSucc 5906829373759, Int.ofNat 12555216984758, Int.negSucc 13317070205602, Int.ofNat 9265041527358, Int.negSucc 835820719676, Int.negSucc 5687873631128,
    Int.ofNat 8613843012729, Int.negSucc 7479231965742, Int.ofNat 1634669570003, Int.ofNat 3096161667972, Int.negSucc 4670807468694, Int.ofNat 4380302321017, Int.negSucc 564665886576, Int.negSucc 1991620516566,
    Int.ofNat 1619427022071, Int.negSucc 1242698443732, Int.ofNat 1683660197046, Int.negSucc 175407761289, Int.negSucc 2029077517867, Int.ofNat 3438124237737, Int.ofNat 1471909171587, Int.negSucc 2999857786097,
    Int.negSucc 1545363705898, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1485144582457, Int.negSucc 2132074859492, Int.ofNat 913847909696, Int.ofNat 1944262170611, Int.negSucc 5149837307427, Int.ofNat 9837962771615, Int.negSucc 14736353643604, Int.ofNat 20710835529391,
    Int.negSucc 26536464407170, Int.ofNat 32630672361760, Int.negSucc 37905361066299, Int.ofNat 42189181939292, Int.negSucc 44740857535118, Int.ofNat 44827225067857, Int.negSucc 42401605084007, Int.ofNat 36491581994566,
    Int.negSucc 28110023742910, Int.ofNat 16653893825662, Int.negSucc 4235661657405, Int.negSucc 8782494510010, Int.ofNat 19927349181661, Int.negSucc 27838527208881, Int.ofNat 31282937055419, Int.negSucc 28803439101307,
    Int.ofNat 21933085839392, Int.negSucc 10506446044361, Int.negSucc 1569153536055, Int.ofNat 12628521955306, Int.negSucc 19608092147438, Int.ofNat 20363578877536, Int.negSucc 16236993973384, Int.ofNat 6964646306047,
    Int.ofNat 2674134728483, Int.negSucc 10309829654783, Int.ofNat 13924185217824, Int.negSucc 10883644297249, Int.ofNat 5423108400615, Int.ofNat 2110991165350, Int.negSucc 7456562305222, Int.ofNat 7747369553976,
    Int.negSucc 5688535301674, Int.ofNat 714721538875, Int.ofNat 3604675908228, Int.negSucc 3963482543734, Int.ofNat 3517216998785, Int.negSucc 1265328545640, Int.negSucc 1246582379239, Int.ofNat 1835290312080,
    Int.negSucc 1717796450340, Int.ofNat 2417992920253, Int.negSucc 477279373565, Int.negSucc 3064110821613, Int.ofNat 4164350603915, Int.ofNat 2188807372688, Int.negSucc 3353016606267, Int.negSucc 1802924323548,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19527662418318, Int.negSucc 39505113663094, Int.ofNat 39595929280609, Int.negSucc 40503557876094, Int.ofNat 40850777625964, Int.negSucc 41759217478415, Int.ofNat 41718248514824, Int.negSucc 41805957439754,
    Int.ofNat 40433196981062, Int.negSucc 38628459155964, Int.ofNat 34908500818353, Int.negSucc 30232305317217, Int.ofNat 23574064487986, Int.negSucc 15775296187827, Int.ofNat 6733494448520, Int.ofNat 2951823353569,
    Int.negSucc 12099242878449, Int.ofNat 20615520604230, Int.negSucc 26160309890628, Int.ofNat 29523353793376, Int.negSucc 28138424264600, Int.ofNat 23885247011764, Int.negSucc 15533110051295, Int.ofNat 5551757085265,
    Int.ofNat 4776610312512, Int.negSucc 13886080756493, Int.ofNat 18587852874436, Int.negSucc 19849621698153, Int.ofNat 15272875436191, Int.negSucc 8074959873749, Int.negSucc 661919141005, Int.ofNat 8663962238354,
    Int.negSucc 11995780290905, Int.ofNat 12444206959932, Int.negSucc 7584895414555, Int.ofNat 1382757402248, Int.ofNat 3963962980608, Int.negSucc 7858948727913, Int.ofNat 6867987965361, Int.negSucc 3984005923596,
    Int.ofNat 413460547490, Int.ofNat 3523608354511, Int.negSucc 4025824185704, Int.ofNat 3292452429924, Int.negSucc 1944189230346, Int.negSucc 684144908047, Int.ofNat 2840386042383, Int.negSucc 2654939773569,
    Int.ofNat 2364984447771, Int.negSucc 125814932901, Int.negSucc 3714031230458, Int.ofNat 4498078363160, Int.ofNat 2767394466892, Int.negSucc 3605953573738, Int.negSucc 2023690567248, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13566759470531, Int.ofNat 26997517248557, Int.negSucc 26157618421151, Int.ofNat 25039137948035, Int.negSucc 23064011212328, Int.ofNat 20814819168596, Int.negSucc 17455454125976, Int.ofNat 13911258731272,
    Int.negSucc 9017313391565, Int.ofNat 4228549411842, Int.ofNat 1955913316133, Int.negSucc 7426756769819, Int.ofNat 13943050444141, Int.negSucc 18802622902527, Int.ofNat 23855199855648, Int.negSucc 26214475348227,
    Int.ofNat 27582461886184, Int.negSucc 25728281612131, Int.ofNat 21926794849464, Int.negSucc 15672106392121, Int.ofNat 7514637471278, Int.ofNat 674242124570, Int.negSucc 9329686901148, Int.ofNat 14858879304587,
    Int.negSucc 18704361151196, Int.ofNat 17833625948597, Int.negSucc 14107264669700, Int.ofNat 7697024136963, Int.ofNat 423850065685, Int.negSucc 6517161629334, Int.ofNat 11606445378089, Int.negSucc 11770322086678,
    Int.ofNat 9309158069424, Int.negSucc 4422295330772, Int.negSucc 1800014337857, Int.ofNat 5458532168898, Int.negSucc 7624161186525, Int.ofNat 6529064673112, Int.negSucc 2840153998833, Int.negSucc 221000772558,
    Int.ofNat 3644877750031, Int.negSucc 4930298862295, Int.ofNat 3637961375383, Int.negSucc 1788485978477, Int.negSucc 875198337927, Int.ofNat 4140251322626, Int.negSucc 3601217633658, Int.ofNat 1501508361889,
    Int.ofNat 806543875342, Int.negSucc 3810828955974, Int.ofNat 4373963623729, Int.ofNat 3112421671270, Int.negSucc 3731458985755, Int.negSucc 2185585812628, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3866305677482, Int.ofNat 8601739018886, Int.negSucc 8712349420618, Int.ofNat 10519947606868, Int.negSucc 11533022730266, Int.ofNat 14094134533491, Int.negSucc 15775217810547, Int.ofNat 18681589791949,
    Int.negSucc 20561387622622, Int.ofNat 23095627885904, Int.negSucc 24419211898864, Int.ofNat 25560337979929, Int.negSucc 25372476121331, Int.ofNat 24027154664449, Int.negSucc 21508129751698, Int.ofNat 17058780467452,
    Int.negSucc 12116526035084, Int.ofNat 5169050776957, Int.ofNat 977507919652, Int.negSucc 8132286324005, Int.ofNat 12961431974229, Int.negSucc 16924878079509, Int.ofNat 17773156039930, Int.negSucc 16036942328279,
    Int.ofNat 12173756104865, Int.negSucc 5594156646571, Int.negSucc 386220620623, Int.ofNat 7051656555971, Int.negSucc 10551182150209, Int.ofNat 11933022769752, Int.negSucc 10270597168774, Int.ofNat 5630603650573,
    Int.negSucc 901760423583, Int.negSucc 4399194219758, Int.ofNat 7309657131022, Int.negSucc 7444035485832, Int.ofNat 5978568396671, Int.negSucc 1707681748841, Int.negSucc 1988715229535, Int.ofNat 4521538953331,
    Int.negSucc 5845212530192, Int.ofNat 3854370135968, Int.negSucc 438927994435, Int.negSucc 1968223025557, Int.ofNat 5026432244929, Int.negSucc 4029920665517, Int.ofNat 112769506173, Int.ofNat 2059883034748,
    Int.negSucc 3332573030750, Int.ofNat 3809824467467, Int.ofNat 3166321854722, Int.negSucc 3715554453704, Int.negSucc 2271295060182, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12006206649382, Int.negSucc 24240426917585, Int.ofNat 24023705348547, Int.negSucc 24256142524991, Int.ofNat 23873781178676, Int.negSucc 23920229830773, Int.ofNat 23030863338067, Int.negSucc 22541997546055,
    Int.ofNat 20703340338136, Int.negSucc 19251465547355, Int.ofNat 16070058623374, Int.negSucc 13325413466089, Int.ofNat 8718589190468, Int.negSucc 4726779280504, Int.negSucc 754351281683, Int.ofNat 5286440771712,
    Int.negSucc 10265629131648, Int.ofNat 13906449848387, Int.negSucc 16442251035843, Int.ofNat 17485644566482, Int.negSucc 16019715627906, Int.ofNat 13522708018740, Int.negSucc 8259023273462, Int.ofNat 3164887019834,
    Int.ofNat 3157033611908, Int.negSucc 7891255856369, Int.ofNat 11151347638938, Int.negSucc 12248225387481, Int.ofNat 10105161974068, Int.negSucc 6732014285380, Int.ofNat 1325582199733, Int.ofNat 3575423019225,
    Int.negSucc 6915422714533, Int.ofNat 8777060698311, Int.negSucc 6910308416328, Int.ofNat 3949466618294, Int.ofNat 293271543835, Int.negSucc 4569923192563, Int.ofNat 5823007746895, Int.negSucc 5653283328756,
    Int.ofNat 3132929532537, Int.ofNat 1719116469971, Int.negSucc 3556239419932, Int.ofNat 4960703593766, Int.negSucc 3592026855539, Int.negSucc 1330086029692, Int.ofNat 3274712991188, Int.negSucc 2409379957214,
    Int.ofNat 2902643646382, Int.ofNat 2923172793644, Int.negSucc 3560040490647, Int.negSucc 2271295060182, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5533754871546, Int.ofNat 10482812524834, Int.negSucc 10403675596709, Int.ofNat 9165146758189, Int.negSucc 8365110434886, Int.ofNat 6455281035415, Int.negSucc 4864075015242, Int.ofNat 2309002867554,
    Int.ofNat 68542487862, Int.negSucc 3085051675512, Int.ofNat 6037345512262, Int.negSucc 9049716662230, Int.ofNat 12029809876678, Int.negSucc 14237698237957, Int.ofNat 16339049869416, Int.negSucc 16751283275868,
    Int.ofNat 16925582228069, Int.negSucc 14803436632671, Int.ofNat 12397016173186, Int.negSucc 7921772081980, Int.ofNat 3374747417975, Int.ofNat 1868337668737, Int.negSucc 6662853525398, Int.ofNat 10043905396549,
    Int.negSucc 12373040556070, Int.ofNat 11776090936783, Int.negSucc 9888674519659, Int.ofNat 5704051861459, Int.negSucc 703027043725, Int.negSucc 3706865048713, Int.ofNat 7849540655268, Int.negSucc 8657192789708,
    Int.ofNat 8115593587991, Int.negSucc 4899808812844, Int.ofNat 185334006823, Int.ofNat 3239538418969, Int.negSucc 6591447922573, Int.ofNat 6479800441935, Int.negSucc 3831118857990, Int.ofNat 1185985973405,
    Int.ofNat 3768835173446, Int.negSucc 4880279637999, Int.ofNat 3852735978192, Int.negSucc 2280183512107, Int.negSucc 2366948767114, Int.ofNat 4111686732284, Int.negSucc 1278419452859, Int.ofNat 1804724247413,
    Int.ofNat 2429761815190, Int.negSucc 3282163082978, Int.negSucc 2185585812628, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 11066093386320, Int.ofNat 22546865637456, Int.negSucc 22533641531363, Int.ofNat 23347556432897, Int.negSucc 23563194730978, Int.ofNat 24590213037652, Int.negSucc 24683442579846, Int.ofNat 25536124967691,
    Int.negSucc 24986478565108, Int.ofNat 25086710946797, Int.negSucc 23281002933402, Int.ofNat 21961592162651, Int.negSucc 18400598139918, Int.ofNat 15161566082445, Int.negSucc 9819842780947, Int.ofNat 4740115389264,
    Int.ofNat 1524129882081, Int.negSucc 7375437383599, Int.ofNat 12662420838222, Int.negSucc 17176825867126, Int.ofNat 19070998986140, Int.negSucc 19841128666107, Int.ofNat 16826545642982, Int.negSucc 12736449269036,
    Int.ofNat 5914509526867, Int.ofNat 1255599196672, Int.negSucc 7727993682573, Int.ofNat 13366760362147, Int.negSucc 14651825005345, Int.ofNat 14261043684761, Int.negSucc 9250278459301, Int.ofNat 2885204021239,
    Int.ofNat 3562347758626, Int.negSucc 9803238729837, Int.ofNat 10989782962500, Int.negSucc 10174785230329, Int.ofNat 5426388938560, Int.ofNat 1591547738692, Int.negSucc 5433485668927, Int.ofNat 9107154405414,
    Int.negSucc 7128806687969, Int.ofNat 2064922145325, Int.ofNat 1375927639259, Int.negSucc 5884263791986, Int.ofNat 5684169813719, Int.negSucc 790413999932, Int.ofNat 178906371095, Int.ofNat 3318852404377,
    Int.negSucc 2911484118868, Int.negSucc 2023690567248, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r1_e0_M : List (List Int) := c2_LHA_3_r1_e0_p0 ++ c2_LHA_3_r1_e0_p1 ++ c2_LHA_3_r1_e0_p2 ++ c2_LHA_3_r1_e0_p3 ++ c2_LHA_3_r1_e0_p4 ++ c2_LHA_3_r1_e0_p5 ++ c2_LHA_3_r1_e0_p6
private def c2_LHA_3_r1_e0 : List (List Int) × Nat := (c2_LHA_3_r1_e0_M, 19292921568176715)
private def c2_LHA_3_r1 : List (List (List Int) × Nat) := [c2_LHA_3_r1_e0]

private def c2_LHA_3_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 216741363418874106, Int.negSucc 394060559306124850, Int.ofNat 289827362180298968, Int.negSucc 156466611896969229, Int.ofNat 35476923911006910, Int.ofNat 42862918617456277, Int.negSucc 69480054553796059, Int.ofNat 55655799481356775,
    Int.negSucc 23544138818142853, Int.negSucc 5776442564231501, Int.ofNat 20552980519957721, Int.negSucc 20005166950334163, Int.ofNat 10512793346207363, Int.ofNat 99656801706694, Int.negSucc 6769911800109625, Int.ofNat 8398072757924724,
    Int.negSucc 6624152019933507, Int.ofNat 3800964810167697, Int.negSucc 1545591622081205, Int.ofNat 354572968267354, Int.ofNat 24526178168437, Int.negSucc 39875169292371, Int.negSucc 5809055060461, Int.ofNat 14796873112467,
    Int.negSucc 1381472343089, Int.negSucc 5597781613531, Int.ofNat 1064377561506, Int.ofNat 4559809075525, Int.negSucc 3794263281056, Int.negSucc 1630636634604, Int.ofNat 5397426555680, Int.negSucc 4136505014468,
    Int.negSucc 495756427435, Int.ofNat 4113297564153, Int.negSucc 3940367904120, Int.ofNat 763324446587, Int.ofNat 2395053672453, Int.negSucc 2993273229596, Int.ofNat 1148214202810, Int.ofNat 1161776786079,
    Int.negSucc 1955350504756, Int.ofNat 954181696750, Int.ofNat 510364433396, Int.negSucc 1185304292105, Int.ofNat 644596399228, Int.ofNat 258099408693, Int.negSucc 686253140222, Int.ofNat 429268752680,
    Int.ofNat 183656609538, Int.negSucc 454919631049, Int.ofNat 235353505539, Int.ofNat 151735653256, Int.negSucc 375651310354, Int.ofNat 87432327662, Int.ofNat 258156971884, Int.negSucc 221690102417,
    Int.negSucc 84610533946, Int.ofNat 277490186734, Int.negSucc 28040506470, Int.negSucc 311061854565, Int.ofNat 9370999872, Int.ofNat 280911993123, Int.ofNat 52772956559, Int.negSucc 242573578490,
    Int.negSucc 168653854341, Int.ofNat 125267342476, Int.ofNat 224775544058, Int.ofNat 17906656601, Int.negSucc 219061986457, Int.negSucc 247233563013, Int.negSucc 106577394197, Int.ofNat 55854451288,
    Int.ofNat 144470476388, Int.ofNat 146384603504, Int.ofNat 106226047590, Int.ofNat 62058360283, Int.ofNat 30182953527, Int.ofNat 12866369917, Int.ofNat 4719513400, Int.ofNat 1569568702
],
  [
    Int.negSucc 315018297907091829, Int.ofNat 565225566219981141, Int.negSucc 395012296809059353, Int.ofNat 180684502541481250, Int.ofNat 7360952871774263, Int.negSucc 119396463663239746, Int.ofNat 143260754668474418, Int.negSucc 101858373724526211,
    Int.ofNat 35584516137831722, Int.ofNat 19018884152395086, Int.negSucc 43351918743036128, Int.ofNat 38700091873846906, Int.negSucc 18523081576363007, Int.negSucc 2207698780155408, Int.ofNat 14447170503804478, Int.negSucc 16793210497677882,
    Int.ofNat 12821062466173304, Int.negSucc 7152497935668230, Int.ofNat 2801102022870617, Int.negSucc 582573215349351, Int.negSucc 80289653667452, Int.ofNat 78557977079854, Int.ofNat 14909734372610, Int.negSucc 29217898845629,
    Int.ofNat 1776555741080, Int.ofNat 10700572060758, Int.negSucc 739818270508, Int.negSucc 10248805279069, Int.ofNat 7763742569932, Int.ofNat 3580281079002, Int.negSucc 11367948258456, Int.ofNat 8716330545061,
    Int.ofNat 510592733643, Int.negSucc 7823749499571, Int.ofNat 7733231015450, Int.negSucc 1772884938839, Int.negSucc 4047690888715, Int.ofNat 5291091527079, Int.negSucc 1987651824144, Int.negSucc 1888943112238,
    Int.ofNat 3012604937737, Int.negSucc 1294712461070, Int.negSucc 1019244569782, Int.ofNat 1531401100474, Int.negSucc 514652171565, Int.negSucc 641710490504, Int.ofNat 717674379964, Int.ofNat 40769172516,
    Int.negSucc 409122518056, Int.ofNat 172132967166, Int.ofNat 230709096979, Int.negSucc 229048136519, Int.negSucc 241007788253, Int.ofNat 182548706040, Int.ofNat 168696554880, Int.negSucc 222321063243,
    Int.negSucc 64987590939, Int.ofNat 339252710664, Int.negSucc 5452271193, Int.negSucc 507766093722, Int.negSucc 74618132258, Int.ofNat 543303531644, Int.ofNat 171925622555, Int.negSucc 515172105113,
    Int.negSucc 359048265091, Int.ofNat 284576374618, Int.ofNat 442445852021, Int.ofNat 19989264090, Int.negSucc 427642214832, Int.negSucc 496902219509, Int.negSucc 214384904685, Int.ofNat 117901871991,
    Int.ofNat 287107177820, Int.ofNat 292942865922, Int.ofNat 212414442693, Int.ofNat 122946703193, Int.ofNat 60505345670, Int.ofNat 25322921451, Int.ofNat 9473891040, Int.ofNat 3072137445
],
  [
    Int.ofNat 29944672222303228, Int.negSucc 30761791287102599, Int.negSucc 42480286727057573, Int.ofNat 124882568172811991, Int.negSucc 178751400537559431, Int.ofNat 182068549339513805, Int.negSucc 137378372749321107, Int.ofNat 67422412029486149,
    Int.negSucc 1510902655658313, Int.negSucc 38893674954900431, Int.ofNat 47887947461426339, Int.negSucc 33670511293318602, Int.ofNat 10856817624740864, Int.ofNat 7930537792103308, Int.negSucc 16808956125039322, Int.ofNat 16559896473475144,
    Int.negSucc 11468576476146180, Int.ofNat 5825633050787749, Int.negSucc 1978259181693608, Int.ofNat 240565991609687, Int.ofNat 154610289335769, Int.negSucc 67794660368651, Int.negSucc 26386102696406, Int.ofNat 28066723498943,
    Int.ofNat 2263149116520, Int.negSucc 11592541140357, Int.negSucc 264088571515, Int.ofNat 10109410868311, Int.negSucc 6158559985813, Int.negSucc 5214609866803, Int.ofNat 11304314301089, Int.negSucc 7126447191824,
    Int.negSucc 2540880518824, Int.ofNat 8873095113669, Int.negSucc 7327745356575, Int.ofNat 491429265704, Int.ofNat 5391250352801, Int.negSucc 5807796268153, Int.ofNat 1699845002727, Int.ofNat 2739134160336,
    Int.negSucc 3870609722487, Int.ofNat 1591409030297, Int.ofNat 1257185988241, Int.negSucc 2353382517588, Int.ofNat 1124805739740, Int.ofNat 630117754764, Int.negSucc 1350275397008, Int.ofNat 773571265029,
    Int.ofNat 409627893176, Int.negSucc 885833763362, Int.ofNat 430393555558, Int.ofNat 308933578304, Int.negSucc 732998768086, Int.ofNat 166407902906, Int.ofNat 512767746021, Int.negSucc 439413537196,
    Int.negSucc 166992729151, Int.ofNat 555084418812, Int.negSucc 64993659944, Int.negSucc 625736501245, Int.ofNat 34045192334, Int.ofNat 568484373071, Int.ofNat 88288169083, Int.negSucc 494974048304,
    Int.negSucc 323810597471, Int.ofNat 263090522453, Int.ofNat 444786651007, Int.ofNat 23089416595, Int.negSucc 445528421855, Int.negSucc 491546177681, Int.negSucc 204248614761, Int.ofNat 118763669111,
    Int.ofNat 291288476158, Int.ofNat 291770623273, Int.ofNat 210136691951, Int.ofNat 122093627156, Int.ofNat 59091386230, Int.ofNat 25068635562, Int.ofNat 9158155447, Int.ofNat 3030375701
],
  [
    Int.ofNat 255806858458762735, Int.negSucc 499242654620158051, Int.ofNat 460589253468468042, Int.negSucc 393402403235771057, Int.ofNat 299955687106373876, Int.negSucc 190915359094898001, Int.ofNat 84355949655189577, Int.ofNat 259728963128100,
    Int.negSucc 49861391461940638, Int.ofNat 62825957351194065, Int.negSucc 48566956066072475, Int.ofNat 22260870220128417, Int.ofNat 2045949762666332, Int.negSucc 16323332295717678, Int.ofNat 19565451317489943, Int.negSucc 15488885525524947,
    Int.ofNat 9028660510698582, Int.negSucc 3701439490628954, Int.ofNat 757333450538804, Int.ofNat 222775593422415, Int.negSucc 232101684463097, Int.ofNat 40745671430595, Int.ofNat 42749733839130, Int.negSucc 23954017187517,
    Int.negSucc 8206946141531, Int.ofNat 10794281451488, Int.ofNat 4157096809637, Int.negSucc 11893539264584, Int.ofNat 4691916629156, Int.ofNat 7340121913174, Int.negSucc 12068593180687, Int.ofNat 6229910144733,
    Int.ofNat 3559917488737, Int.negSucc 8905419015638, Int.ofNat 6440681812494, Int.ofNat 352534320863, Int.negSucc 5173769357765, Int.ofNat 4813038199548, Int.negSucc 716310755842, Int.negSucc 2733020217739,
    Int.ofNat 2886434265959, Int.negSucc 602553533666, Int.negSucc 1537472516078, Int.ofNat 1504939202561, Int.negSucc 146844639733, Int.negSucc 920634836998, Int.ofNat 704799160241, Int.ofNat 238069665412,
    Int.negSucc 555150006430, Int.ofNat 149398835515, Int.ofNat 342708592998, Int.negSucc 302945250877, Int.negSucc 267534275993, Int.ofNat 261520544164, Int.ofNat 138586005956, Int.negSucc 263365574980,
    Int.negSucc 13939253466, Int.ofNat 344517037385, Int.negSucc 57616568331, Int.negSucc 499117427761, Int.negSucc 30210281132, Int.ofNat 539310832201, Int.ofNat 137725701041, Int.negSucc 524968964576,
    Int.negSucc 337011099548, Int.ofNat 307494256280, Int.ofNat 436301147956, Int.negSucc 7151693311, Int.negSucc 442942277403, Int.negSucc 489332741458, Int.negSucc 197134942027, Int.ofNat 131785292399,
    Int.ofNat 291968277529, Int.ofNat 290606444827, Int.ofNat 207851048783, Int.ofNat 118927984377, Int.ofNat 57949932617, Int.ofNat 24041575174, Int.ofNat 8907137015, Int.ofNat 2866297326
],
  [
    Int.negSucc 384944395021320991, Int.ofNat 727238944585142850, Int.negSucc 608579154505853687, Int.ofNat 439367680863771458, Int.negSucc 254562595339610535, Int.ofNat 89382260367872287, Int.ofNat 29868801417643192, Int.negSucc 91981675568862173,
    Int.ofNat 101928608265098707, Int.negSucc 76636682409193042, Int.ofNat 37399266298194611, Int.negSucc 2193062959757407, Int.negSucc 19106860462452014, Int.ofNat 25308650728397443, Int.negSucc 21072440812857448, Int.ofNat 12801785929437390,
    Int.negSucc 5400204475865422, Int.ofNat 986633961855147, Int.ofNat 627275683806393, Int.negSucc 660828662897775, Int.ofNat 254598303134131, Int.ofNat 13751420574738, Int.negSucc 61632346281329, Int.ofNat 15186430183887,
    Int.ofNat 16385564745661, Int.negSucc 9809093166422, Int.negSucc 7816747146107, Int.ofNat 11615063663595, Int.negSucc 886354617325, Int.negSucc 10684077078645, Int.ofNat 11793203076693, Int.negSucc 3070063957374,
    Int.negSucc 6982135721917, Int.ofNat 10158891673897, Int.negSucc 5192544756618, Int.negSucc 2597955964617, Int.ofNat 6837961876875, Int.negSucc 4947623236362, Int.negSucc 140898782433, Int.ofNat 3809891403324,
    Int.negSucc 3560085510553, Int.ofNat 592717629299, Int.ofNat 1882203920182, Int.negSucc 2200638497422, Int.ofNat 604298301411, Int.ofNat 929741969327, Int.negSucc 1233524709461, Int.ofNat 506485806675,
    Int.ofNat 513695207633, Int.negSucc 789381263137, Int.ofNat 306101879460, Int.ofNat 312156892669, Int.negSucc 665792712946, Int.ofNat 141591680668, Int.ofNat 492778926118, Int.negSucc 421821052966,
    Int.negSucc 156861987955, Int.ofNat 548544474719, Int.negSucc 91370031438, Int.negSucc 630848489221, Int.ofNat 78769573110, Int.ofNat 584378497193, Int.ofNat 36672322717, Int.negSucc 521860458189,
    Int.negSucc 281974052792, Int.ofNat 299585659845, Int.ofNat 428225523189, Int.negSucc 15550055469, Int.negSucc 466160120855, Int.negSucc 481369146332, Int.negSucc 177287406243, Int.ofNat 139414755311,
    Int.ofNat 297653648169, Int.ofNat 288386212873, Int.ofNat 203127236700, Int.ofNat 116103682367, Int.ofNat 55376133119, Int.ofNat 23153820629, Int.ofNat 8356455995, Int.ofNat 2722998008
],
  [
    Int.ofNat 302233423149350146, Int.negSucc 552744139706576886, Int.ofNat 412850213328222670, Int.negSucc 224948961557721381, Int.ofNat 39528628358987544, Int.ofNat 99962431653523525, Int.negSucc 170302808439711404, Int.ofNat 172787295419050300,
    Int.negSucc 128068724560887960, Int.ofNat 65006982689621770, Int.negSucc 8969482604336059, Int.negSucc 25698834672137823, Int.ofNat 37037974800616050, Int.negSucc 31762129742964117, Int.ofNat 19481405258564154, Int.negSucc 7911601643395367,
    Int.ofNat 741484274910373, Int.ofNat 1937250579364795, Int.negSucc 1869806023609079, Int.ofNat 921946186173819, Int.negSucc 181647669592513, Int.negSucc 89917095725787, Int.ofNat 72440326097212, Int.ofNat 1455675917697,
    Int.negSucc 24641070915404, Int.ofNat 5159494535293, Int.ofNat 14084568565688, Int.negSucc 12076169753092, Int.negSucc 3188445216321, Int.ofNat 13839822533651, Int.negSucc 11362493887309, Int.ofNat 153537469825,
    Int.ofNat 9122238936694, Int.negSucc 9745473652411, Int.ofNat 2974059697256, Int.ofNat 4496880431956, Int.negSucc 6699017787432, Int.ofNat 3250719597684, Int.ofNat 1879576617840, Int.negSucc 4057378578599,
    Int.ofNat 2280286666476, Int.ofNat 844031369518, Int.negSucc 2394676047093, Int.ofNat 1268281872135, Int.ofNat 619134486201, Int.negSucc 1386610772770, Int.ofNat 592420824684, Int.ofNat 637414724874,
    Int.negSucc 797898091906, Int.ofNat 68410632391, Int.ofNat 559060321222, Int.negSucc 425383441714, Int.negSucc 329430609400, Int.ofNat 410961271293, Int.ofNat 86966753518, Int.negSucc 345562697196,
    Int.ofNat 84279877895, Int.ofNat 355269352581, Int.negSucc 162002847699, Int.negSucc 478657802546, Int.ofNat 60948528957, Int.ofNat 525472211561, Int.ofNat 65797122076, Int.negSucc 538442959115,
    Int.negSucc 288657690603, Int.ofNat 349424078503, Int.ofNat 419453632202, Int.negSucc 61503490961, Int.negSucc 470743777677, Int.negSucc 471452117100, Int.negSucc 162008213746, Int.ofNat 158358314807,
    Int.ofNat 300360044304, Int.ofNat 285211861873, Int.ofNat 198579834123, Int.ofNat 111070492496, Int.ofNat 53053052476, Int.ofNat 21629325473, Int.ofNat 7856212508, Int.ofNat 2489750802
],
  [
    Int.negSucc 77705464733919952, Int.ofNat 114969538459060837, Int.negSucc 9261475501098890, Int.negSucc 121712371586505316, Int.ofNat 230742487852718778, Int.negSucc 282634416484635742, Int.ofNat 266670455309703721, Int.negSucc 197425824336883343,
    Int.ofNat 105055079251850556, Int.negSucc 20927993765554178, Int.negSucc 34288611745766871, Int.ofNat 55450856855033631, Int.negSucc 50255104613776166, Int.ofNat 32190820613834062, Int.negSucc 13446782311036491, Int.ofNat 862980921244701,
    Int.ofNat 4364950349536177, Int.negSucc 4510015008850442, Int.ofNat 2641403256098466, Int.negSucc 885740414486937, Int.ofNat 1772316214543, Int.ofNat 171834950868834, Int.negSucc 66207408599031, Int.negSucc 25372595486315,
    Int.ofNat 30621203755144, Int.ofNat 2215569798222, Int.negSucc 19249661796015, Int.ofNat 8729290259300, Int.ofNat 10158240495785, Int.negSucc 17563281800635, Int.ofNat 9111248082677, Int.ofNat 5154127444894,
    Int.negSucc 13160307164861, Int.ofNat 10043785627617, Int.negSucc 338170241654, Int.negSucc 7369357647356, Int.ofNat 7959711228185, Int.negSucc 2560034784398, Int.negSucc 3199313659766, Int.ofNat 4932883100272,
    Int.negSucc 2460014451903, Int.negSucc 1139791858987, Int.ofNat 2600489228233, Int.negSucc 1632605670636, Int.negSucc 310276607914, Int.ofNat 1269634549506, Int.negSucc 884746710905, Int.ofNat 41177901505,
    Int.ofNat 604326089685, Int.negSucc 554944682581, Int.ofNat 96587151693, Int.ofNat 272896468585, Int.negSucc 517235367192, Int.ofNat 104869804382, Int.ofNat 429039252410, Int.negSucc 375352003404,
    Int.negSucc 128008103571, Int.ofNat 515314607171, Int.negSucc 134255162804, Int.negSucc 619983926749, Int.ofNat 148785113751, Int.ofNat 596623672055, Int.negSucc 47886322352, Int.negSucc 557317701786,
    Int.negSucc 208584640177, Int.ofNat 355798401697, Int.ofNat 393391636478, Int.negSucc 80964547243, Int.negSucc 495081400426, Int.negSucc 459843516670, Int.negSucc 131825358862, Int.ofNat 171983038700,
    Int.ofNat 306040154381, Int.ofNat 281530652052, Int.ofNat 191294453958, Int.ofNat 106408987574, Int.ofNat 49542795006, Int.ofNat 20212303171, Int.ofNat 7149304657, Int.ofNat 2269376079
],
  [
    Int.negSucc 148908753357003551, Int.ofNat 316104912304781740, Int.negSucc 359263794538302657, Int.ofNat 398378225425816453, Int.negSucc 402478640193825107, Int.ofNat 354413113506851314, Int.negSucc 259144528982376285, Int.ofNat 140749830345688845,
    Int.negSucc 30649750162441055, Int.negSucc 46147135860363136, Int.ofNat 79901263929333052, Int.negSucc 76773265437497647, Int.ofNat 52596766120965022, Int.negSucc 24226455170633801, Int.ofNat 3006263510325304, Int.ofNat 7342033010756892,
    Int.negSucc 8912143214217812, Int.ofNat 6109782441356162, Int.negSucc 2700116674357783, Int.ofNat 529764087072391, Int.ofNat 238957038821673, Int.negSucc 222262820826365, Int.ofNat 30880763964364, Int.ofNat 54600558041325,
    Int.negSucc 30212858613963, Int.negSucc 14632908466702, Int.ofNat 24619536526135, Int.negSucc 4125090388998, Int.negSucc 17103898732023, Int.ofNat 19338849959927, Int.negSucc 5204648077846, Int.negSucc 10456523462662,
    Int.ofNat 15132646716829, Int.negSucc 7655754227202, Int.negSucc 3789802658511, Int.ofNat 9822363838984, Int.negSucc 7024083341419, Int.negSucc 320620113592, Int.ofNat 5548992350108, Int.negSucc 5006577079404,
    Int.ofNat 607638484768, Int.ofNat 2984435367724, Int.negSucc 3154692180647, Int.ofNat 506757912330, Int.ofNat 1754075553740, Int.negSucc 1818239916660, Int.ofNat 232705988184, Int.ofNat 1206174415956,
    Int.negSucc 1022880525177, Int.negSucc 127787966806, Int.ofNat 844969284224, Int.negSucc 540058730467, Int.negSucc 436272720489, Int.ofNat 604089030388, Int.ofNat 32416639660, Int.negSucc 463124092111,
    Int.ofNat 216818751959, Int.ofNat 370449039129, Int.negSucc 313648722504, Int.negSucc 440825967688, Int.ofNat 199812542451, Int.ofNat 490976123907, Int.negSucc 48567624781, Int.negSucc 543346151637,
    Int.negSucc 206683339549, Int.ofNat 401615632464, Int.ofNat 383059474664, Int.negSucc 142060654379, Int.negSucc 504939370025, Int.negSucc 438227970724, Int.negSucc 108298438053, Int.ofNat 195008786698,
    Int.ofNat 309671419784, Int.ofNat 275487412506, Int.ofNat 184434007015, Int.ofNat 99773604100, Int.ofNat 46239792446, Int.ofNat 18369001472, Int.ofNat 6471584508, Int.ofNat 2004639177
]
]

private def c2_LHA_3_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 258746812796898360, Int.negSucc 514702546312957154, Int.ofNat 500241009735649907, Int.negSucc 460272541395073569, Int.ofNat 383666976444938120, Int.negSucc 271822552942660472, Int.ofNat 141634958427278974, Int.negSucc 19691023510633886,
    Int.negSucc 68949717245567602, Int.ofNat 111080531200664697, Int.negSucc 109470836630849686, Int.ofNat 79409974274303389, Int.negSucc 40474370856715728, Int.ofNat 8294960705240718, Int.ofNat 9878981364929412, Int.negSucc 14809893099139662,
    Int.ofNat 11723391325809265, Int.negSucc 6266165879565828, Int.ofNat 1998448692266466, Int.ofNat 49306684931124, Int.negSucc 455249314020203, Int.ofNat 208727874877681, Int.ofNat 31209848950442, Int.negSucc 78717734951496,
    Int.ofNat 18862703718640, Int.ofNat 29580166134817, Int.negSucc 25298816413115, Int.negSucc 6138380608730, Int.ofNat 26082574814764, Int.negSucc 19960273255605, Int.negSucc 1205795765221, Int.ofNat 17420336187695,
    Int.negSucc 17706513545081, Int.ofNat 5309553766447, Int.ofNat 7977434118661, Int.negSucc 12248693571930, Int.ofNat 6698741857010, Int.ofNat 2221831442891, Int.negSucc 6869336400011, Int.ofNat 4963252501502,
    Int.ofNat 51751849322, Int.negSucc 3397174562624, Int.ofNat 2829898487944, Int.negSucc 296283741195, Int.negSucc 1538144528435, Int.ofNat 1366967981410, Int.negSucc 132574669603, Int.negSucc 582886642850,
    Int.ofNat 544885356653, Int.negSucc 105601108173, Int.negSucc 172501018377, Int.ofNat 126413941021, Int.negSucc 250526933683, Int.ofNat 71758799612, Int.ofNat 281018736288, Int.negSucc 281609151790,
    Int.negSucc 61941297229, Int.ofNat 425135357608, Int.negSucc 192379852207, Int.negSucc 564207431058, Int.ofNat 235545345704, Int.ofNat 582424702030, Int.negSucc 160042302487, Int.negSucc 585246530015,
    Int.negSucc 101101572634, Int.ofNat 422496446151, Int.ofNat 330797535842, Int.negSucc 172741054602, Int.negSucc 523587769516, Int.negSucc 420757407052, Int.negSucc 68034751180, Int.ofNat 213263361582,
    Int.ofNat 313278321586, Int.ofNat 269671158895, Int.ofNat 174611648773, Int.ofNat 93515049152, Int.ofNat 42116314996, Int.ofNat 16588041260, Int.ofNat 5705348890, Int.ofNat 1743252997
],
  [
    Int.negSucc 218184885417176609, Int.ofNat 421825727407705084, Int.negSucc 377011318281471182, Int.ofNat 300786604051204444, Int.negSucc 197338322646562690, Int.ofNat 79944550986828170, Int.ofNat 30424978886925871, Int.negSucc 111884028785704585,
    Int.ofNat 150300320730649024, Int.negSucc 144976104150681357, Int.ofNat 108204309834409984, Int.negSucc 59174091482494910, Int.ofNat 15753177320539503, Int.ofNat 11641493532649385, Int.negSucc 21643268390717690, Int.ofNat 19354190317851922,
    Int.negSucc 11926831593005891, Int.ofNat 4909914226028901, Int.negSucc 759431946371898, Int.negSucc 639432474319527, Int.ofNat 542110132162744, Int.negSucc 110123610664166, Int.negSucc 108619685187676, Int.ofNat 87176739134498,
    Int.ofNat 4848987702901, Int.negSucc 44735877217105, Int.ofNat 20729459903784, Int.ofNat 18597836386511, Int.negSucc 32442997041298, Int.ofNat 15728950680593, Int.ofNat 10367503918524, Int.negSucc 23577012568388,
    Int.ofNat 16797839772721, Int.ofNat 642745292199, Int.negSucc 13668804596718, Int.ofNat 13818445064920, Int.negSucc 3835980041969, Int.negSucc 6363952561531, Int.ofNat 9128411083318, Int.negSucc 4199980556225,
    Int.negSucc 2586572038817, Int.ofNat 5301070162948, Int.negSucc 3073578757965, Int.negSucc 1058861243648, Int.ofNat 3005108895385, Int.negSucc 1837308652205, Int.negSucc 506470523174, Int.ofNat 1799677708314,
    Int.negSucc 1040694052239, Int.negSucc 480180082415, Int.ofNat 1106347671511, Int.negSucc 558079835570, Int.negSucc 580423648374, Int.ofNat 780521680264, Int.ofNat 2963261382, Int.negSucc 592871082414,
    Int.ofNat 353647291546, Int.ofNat 384194045856, Int.negSucc 492967742392, Int.negSucc 379109338447, Int.ofNat 378227339621, Int.ofNat 422378867094, Int.negSucc 206008011448, Int.negSucc 522055858646,
    Int.negSucc 83862383809, Int.ofNat 449156801264, Int.ofNat 315059708211, Int.negSucc 244574606966, Int.negSucc 535391104907, Int.negSucc 383403605604, Int.negSucc 36294653416, Int.ofNat 237385320182,
    Int.ofNat 316190779394, Int.ofNat 259957528513, Int.ofNat 165445354929, Int.ofNat 85712565302, Int.ofNat 38129816051, Int.ofNat 14638614778, Int.ofNat 4943882991, Int.ofNat 1485763549
],
  [
    Int.ofNat 81465749209718799, Int.negSucc 147607146894087821, Int.ofNat 103297933908907779, Int.negSucc 35777012249094092, Int.negSucc 43790993971542063, Int.ofNat 119327787419616991, Int.negSucc 173495398058880091, Int.ofNat 193608648296088900,
    Int.negSucc 176839771972492386, Int.ofNat 131619727862164586, Int.negSucc 74141259716193086, Int.ofNat 21671158072049098, Int.ofNat 13898447541043478, Int.negSucc 29226141195046773, Int.ofNat 28485155496069743, Int.negSucc 19483701226016228,
    Int.ofNat 9448287805771509, Int.negSucc 2501627191795016, Int.negSucc 569189316386396, Int.ofNat 999531390604082, Int.negSucc 437950559052298, Int.negSucc 51129622556407, Int.ofNat 168932308519865, Int.negSucc 65717537249750,
    Int.negSucc 39575844927884, Int.ofNat 53670098128682, Int.negSucc 6666150989559, Int.negSucc 35233708527042, Int.ofNat 36941597924493, Int.negSucc 8174980337018, Int.negSucc 21157793307816, Int.ofNat 28889158650936,
    Int.negSucc 14452265924187, Int.negSucc 6773152118050, Int.ofNat 18116708596825, Int.negSucc 13691134805982, Int.ofNat 718130191982, Int.ofNat 9202119659849, Int.negSucc 9374290199974, Int.ofNat 2395060760990,
    Int.ofNat 4158150316479, Int.negSucc 5358273765680, Int.ofNat 1751330819644, Int.ofNat 1971906936152, Int.negSucc 2701489507065, Int.ofNat 824329935315, Int.ofNat 1100534042524, Int.negSucc 1189156214078,
    Int.ofNat 157332651120, Int.ofNat 582479019930, Int.negSucc 416977249408, Int.negSucc 197013867717, Int.ofNat 143689939749, Int.ofNat 75603296666, Int.ofNat 10333164814, Int.negSucc 131750887542,
    Int.ofNat 64049142621, Int.ofNat 246842627648, Int.negSucc 264068304108, Int.negSucc 427493090713, Int.ofNat 324485664986, Int.ofNat 509850367892, Int.negSucc 286763946171, Int.negSucc 580599658159,
    Int.ofNat 38051337754, Int.ofNat 482840118573, Int.ofNat 230555232787, Int.negSucc 286424195578, Int.negSucc 539083158952, Int.negSucc 357033429515, Int.ofNat 12047673301, Int.ofNat 258126910317,
    Int.ofNat 315378082316, Int.ofNat 251254180499, Int.ofNat 153390268423, Int.ofNat 78234451614, Int.ofNat 33789073490, Int.ofNat 12698478690, Int.ofNat 4214562841, Int.ofNat 1222728941
],
  [
    Int.ofNat 58713350584716367, Int.negSucc 126371261203935977, Int.ofNat 150841004666733896, Int.negSucc 183907005630001815, Int.ofNat 214973740730120426, Int.negSucc 232134195914011255, Int.ofNat 225965473949906428, Int.negSucc 193438754635277376,
    Int.ofNat 139863534495951105, Int.negSucc 77413573295583471, Int.ofNat 20572916285175504, Int.ofNat 19367244694181050, Int.negSucc 38065108728628054, Int.ofNat 38491997111031596, Int.negSucc 28187412954646857, Int.ofNat 15249728430622742,
    Int.negSucc 5198690220352562, Int.negSucc 81274530604558, Int.ofNat 1481426662481112, Int.negSucc 965659129521316, Int.ofNat 158671365418714, Int.ofNat 219727839364705, Int.negSucc 181890520358800, Int.ofNat 13922615137072,
    Int.ofNat 74035997114006, Int.negSucc 49263792773825, Int.negSucc 16029057996080, Int.ofNat 49704482174969, Int.negSucc 33491487135208, Int.negSucc 6284248992366, Int.ofNat 33428095556974, Int.negSucc 31007012836355,
    Int.ofNat 7339612290136, Int.ofNat 16195922836565, Int.negSucc 22946085292102, Int.ofNat 12040264412822, Int.ofNat 4654815459517, Int.negSucc 13541578489550, Int.ofNat 10118473518939, Int.negSucc 218020079715,
    Int.negSucc 6924927356973, Int.ofNat 6521411604581, Int.negSucc 1286617364251, Int.negSucc 3335226859763, Int.ofNat 3740023731342, Int.negSucc 989567857287, Int.negSucc 1588545686589, Int.ofNat 2094266353203,
    Int.negSucc 627117904033, Int.negSucc 946649498597, Int.ofNat 1166871506753, Int.negSucc 378315389152, Int.negSucc 711032811520, Int.ofNat 837057763469, Int.ofNat 27944423084, Int.negSucc 680977564895,
    Int.ofNat 441604167646, Int.ofNat 380342702386, Int.negSucc 654453772843, Int.negSucc 287965131061, Int.ofNat 567998415157, Int.ofNat 308106831867, Int.negSucc 394615853127, Int.negSucc 454478394877,
    Int.ofNat 81164999916, Int.ofNat 470488814711, Int.ofNat 203002636698, Int.negSucc 358796373664, Int.negSucc 547650620802, Int.negSucc 301399890870, Int.ofNat 51238281307, Int.ofNat 279233292034,
    Int.ofNat 315549041423, Int.ofNat 237445337751, Int.ofNat 142110293071, Int.ofNat 69871330104, Int.ofNat 29490119315, Int.ofNat 10855358106, Int.ofNat 3467283693, Int.ofNat 1003603303
],
  [
    Int.negSucc 131869663273305756, Int.ofNat 264859403090398770, Int.negSucc 266533249693220544, Int.ofNat 264180758044308754, Int.negSucc 251798828945653560, Int.ofNat 224318766690734374, Int.negSucc 180223719249685028, Int.ofNat 123260140049951043,
    Int.negSucc 62102749216418463, Int.ofNat 7701551648998532, Int.ofNat 30673402609654879, Int.negSucc 48806444909219010, Int.ofNat 48668511556739679, Int.negSucc 36860281628582003, Int.ofNat 21370352599739527, Int.negSucc 8410381765530554,
    Int.ofNat 774310856447136, Int.ofNat 1901567946872734, Int.negSucc 1649058366651029, Int.ofNat 552499374819455, Int.ofNat 183922933101122, Int.negSucc 315495206927217, Int.ofNat 123977965374095, Int.ofNat 59473318427847,
    Int.negSucc 95585695027526, Int.ofNat 26814277050356, Int.ofNat 44995637659691, Int.negSucc 59565517628207, Int.ofNat 22692365864910, Int.ofNat 23498235584749, Int.negSucc 42988248787475, Int.ofNat 28167157217308,
    Int.ofNat 2677037531965, Int.negSucc 24456863004772, Int.ofNat 24096055607612, Int.negSucc 6923708343144, Int.negSucc 10576632660503, Int.ofNat 15696829728014, Int.negSucc 7769111298009, Int.negSucc 3708152173542,
    Int.ofNat 8773834871423, Int.negSucc 5456704367285, Int.negSucc 1281059984918, Int.ofNat 4719070464051, Int.negSucc 3031410819790, Int.negSucc 683957994465, Int.ofNat 2593144753360, Int.negSucc 1418886968158,
    Int.negSucc 684290853658, Int.ofNat 1382807289678, Int.negSucc 481409618161, Int.negSucc 719696885055, Int.ofNat 601953570412, Int.ofNat 163737323666, Int.negSucc 386548211670, Int.ofNat 55398517394,
    Int.ofNat 264363424451, Int.negSucc 31863086888, Int.negSucc 345491161012, Int.negSucc 180223535762, Int.ofNat 394530500827, Int.ofNat 344571292958, Int.negSucc 404044377967, Int.negSucc 511150014120,
    Int.ofNat 196001524429, Int.ofNat 510655592768, Int.ofNat 86933499938, Int.negSucc 410032050010, Int.negSucc 526040191762, Int.negSucc 262995922285, Int.ofNat 103143899339, Int.ofNat 299401513148,
    Int.ofNat 308196070012, Int.ofNat 225284791737, Int.ofNat 128508226879, Int.ofNat 61704315619, Int.ofNat 25349619959, Int.ofNat 8969467527, Int.ofNat 2851382583, Int.ofNat 772696321
],
  [
    Int.ofNat 122478986135419763, Int.negSucc 241015777121328401, Int.ofNat 228582273338947928, Int.negSucc 206239832472659297, Int.ofNat 172862128095091584, Int.negSucc 129046423536038447, Int.ofNat 78225839550237279, Int.negSucc 26725501261580645,
    Int.negSucc 17624717737053266, Int.ofNat 47969468654382298, Int.negSucc 60921323576590746, Int.ofNat 57804499145818869, Int.negSucc 43956202176258709, Int.ofNat 26426206106013750, Int.negSucc 11256466385775192, Int.ofNat 1652321282146524,
    Int.ofNat 2271869019532418, Int.negSucc 2408153849974627, Int.ofNat 1095643633531290, Int.ofNat 39330987639837, Int.negSucc 434705120427034, Int.ofNat 284812307629491, Int.negSucc 8911695970326, Int.negSucc 124097040996742,
    Int.ofNat 86027863171300, Int.ofNat 14668299257818, Int.negSucc 72816022850461, Int.ofNat 56830112582672, Int.negSucc 672916500801, Int.negSucc 44324780898933, Int.ofNat 49040829129413, Int.negSucc 19550692387104,
    Int.negSucc 16417281983450, Int.ofNat 33139944606955, Int.negSucc 23443831527485, Int.ofNat 280382522290, Int.ofNat 17012038475931, Int.negSucc 17573197792672, Int.ofNat 5380947758503, Int.ofNat 7029405455932,
    Int.negSucc 10424033453811, Int.ofNat 4806902371912, Int.ofNat 2548599348977, Int.negSucc 5442579920160, Int.ofNat 3006700045522, Int.ofNat 959465145196, Int.negSucc 2618454974665, Int.ofNat 1622031467587,
    Int.ofNat 339773659784, Int.negSucc 1327031846521, Int.ofNat 798319611965, Int.ofNat 52302496199, Int.negSucc 714712283730, Int.ofNat 645890702111, Int.ofNat 117626581694, Int.negSucc 639064265918,
    Int.ofNat 410554203979, Int.ofNat 327667907872, Int.negSucc 721509608523, Int.negSucc 164983779504, Int.ofNat 711004452694, Int.ofNat 145392200126, Int.negSucc 579758473904, Int.negSucc 324588272859,
    Int.ofNat 275295203638, Int.ofNat 439603987431, Int.ofNat 39627532579, Int.negSucc 466161512771, Int.negSucc 524143080810, Int.negSucc 190099974833, Int.ofNat 147534890836, Int.ofNat 312730320468,
    Int.ofNat 303544985377, Int.ofNat 207656788920, Int.ofNat 115610087776, Int.ofNat 53504617731, Int.ofNat 21143878831, Int.ofNat 7406376515, Int.ofNat 2201289930, Int.ofNat 609324958
],
  [
    Int.negSucc 62276536694598630, Int.ofNat 119510979348609429, Int.negSucc 104575453578245932, Int.ofNat 80512449823382244, Int.negSucc 49130761254781294, Int.ofNat 13714627718300283, Int.ofNat 20990584948949551, Int.negSucc 49535560703193606,
    Int.ofNat 67208641318211360, Int.negSucc 71638691597269231, Int.ofNat 63777888945393031, Int.negSucc 47656617722440346, Int.ofNat 28902246131848286, Int.negSucc 12677832735889728, Int.ofNat 2019013956541061, Int.ofNat 2709707816151679,
    Int.negSucc 3159698696766592, Int.ofNat 1691728627531296, Int.negSucc 184106813589183, Int.negSucc 518916440138691, Int.ofNat 471739322978958, Int.negSucc 128117137220736, Int.negSucc 121731636371722, Int.ofNat 150273564281876,
    Int.negSucc 41599839901009, Int.negSucc 64214604771097, Int.ofNat 87939819632677, Int.negSucc 38370129548775, Int.negSucc 28071462748066, Int.ofNat 60625170168790, Int.negSucc 45327803122455, Int.ofNat 3352920443340,
    Int.ofNat 31396578539112, Int.negSucc 37242172495901, Int.ofNat 16735885139837, Int.ofNat 10121390950203, Int.negSucc 22965083610991, Int.ofNat 16162164299878, Int.ofNat 415299845671, Int.negSucc 11963201532488,
    Int.ofNat 11014213035574, Int.negSucc 2010170358536, Int.negSucc 5867686911105, Int.ofNat 6527808421380, Int.negSucc 1611829909623, Int.negSucc 3008147863127, Int.ofNat 3648960776281, Int.negSucc 832536993071,
    Int.negSucc 1869270950003, Int.ofNat 1939747533949, Int.negSucc 189195025852, Int.negSucc 1331990289336, Int.ofNat 952325565289, Int.ofNat 369606734327, Int.negSucc 831435859566, Int.ofNat 218230940405,
    Int.ofNat 519955759296, Int.negSucc 374930289132, Int.negSucc 425488576383, Int.ofNat 174683843820, Int.ofNat 420157910470, Int.ofNat 67039947008, Int.negSucc 476847902346, Int.negSucc 346258288329,
    Int.ofNat 344661216330, Int.ofNat 472323563676, Int.negSucc 95271412206, Int.negSucc 521107197413, Int.negSucc 468926276811, Int.negSucc 137708641145, Int.ofNat 195790088724, Int.ofNat 328435684727,
    Int.ofNat 288445773597, Int.ofNat 191954781104, Int.ofNat 101528491174, Int.ofNat 45307406641, Int.ofNat 17571403785, Int.ofNat 5760308134, Int.ofNat 1741437820, Int.ofNat 431752600
],
  [
    Int.negSucc 2043237453112664, Int.ofNat 7488556602031645, Int.negSucc 17208826323215943, Int.ofNat 31771356390165029, Int.negSucc 48717545679975484, Int.ofNat 64794661539937850, Int.negSucc 76472091153216422, Int.ofNat 80793650647484084,
    Int.negSucc 76337023824130470, Int.ofNat 63862983493236209, Int.negSucc 46250662510361685, Int.ofNat 27604382377295956, Int.negSucc 11844748557984162, Int.ofNat 1409014663797924, Int.ofNat 3346764428438589, Int.negSucc 3823812628597274,
    Int.ofNat 2206166734323673, Int.negSucc 403069023830388, Int.negSucc 579855584179236, Int.ofNat 661984013178102, Int.negSucc 282133241122612, Int.negSucc 83163061923644, Int.ofNat 203568284822055, Int.negSucc 113103736556849,
    Int.negSucc 32630427486044, Int.ofNat 107175911509039, Int.negSucc 81390632199098, Int.ofNat 3247614891565, Int.ofNat 59772011183041, Int.negSucc 69806203691706, Int.ofNat 32653894006399, Int.ofNat 17049621534256,
    Int.negSucc 44406783933094, Int.ofNat 36706193627853, Int.negSucc 6785463804545, Int.negSucc 19908833663098, Int.ofNat 25966284883796, Int.negSucc 12332244168837, Int.negSucc 6136338345764, Int.ofNat 14497888745668,
    Int.negSucc 9598775852935, Int.negSucc 1019068357976, Int.ofNat 7256080898828, Int.negSucc 5638874543051, Int.ofNat 82237238006, Int.ofNat 3537210570442, Int.negSucc 2791989281945, Int.ofNat 29836124822,
    Int.ofNat 1653826842296, Int.negSucc 1257366166539, Int.negSucc 144376085076, Int.ofNat 644329745947, Int.negSucc 437257089647, Int.ofNat 123637235077, Int.ofNat 234919849493, Int.negSucc 369423857104,
    Int.ofNat 203236291321, Int.ofNat 183604745461, Int.negSucc 601298542363, Int.negSucc 13537497437, Int.ofNat 720541264774, Int.negSucc 51572229521, Int.negSucc 697910420588, Int.negSucc 131015222290,
    Int.ofNat 461776682106, Int.ofNat 332905224512, Int.negSucc 168631910105, Int.negSucc 539714280737, Int.negSucc 447967042830, Int.negSucc 54070137962, Int.ofNat 240976250476, Int.ofNat 329639196884,
    Int.ofNat 277349504946, Int.ofNat 171685730956, Int.ofNat 87866354950, Int.ofNat 37995515801, Int.ofNat 13838076950, Int.ofNat 4579684527, Int.ofNat 1240812235, Int.ofNat 326186224
]
]

private def c2_LHA_3_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 39096326516229315, Int.negSucc 79241919504233223, Int.ofNat 81987602475008312, Int.negSucc 85284908873812868, Int.ofNat 87449211277860687, Int.negSucc 86625502742346814, Int.ofNat 81310411692623115, Int.negSucc 70912454031432802,
    Int.ofNat 56142025393919920, Int.negSucc 39000873083493998, Int.ofNat 22270162130937116, Int.negSucc 8628203984648462, Int.negSucc 242680702327133, Int.ofNat 4153373283539182, Int.negSucc 4276160393514497, Int.ofNat 2480986553639602,
    Int.negSucc 500360897545023, Int.negSucc 660042234774132, Int.ofNat 841529221478344, Int.negSucc 442119083345806, Int.negSucc 22930669510189, Int.ofNat 242529753454104, Int.negSucc 191483056918527, Int.ofNat 20259997111100,
    Int.ofNat 107730457896568, Int.negSucc 120568125081156, Int.ofNat 45480791750953, Int.ofNat 43007020852129, Int.negSucc 84299326182052, Int.ofNat 63409272282485, Int.negSucc 7435736093289, Int.negSucc 40845905911294,
    Int.ofNat 52722610028988, Int.negSucc 28343206126915, Int.negSucc 8455250578864, Int.ofNat 30536760999954, Int.negSucc 26370566534025, Int.ofNat 5253724548035, Int.ofNat 13607648339710, Int.negSucc 17319200941352,
    Int.ofNat 7216907724775, Int.ofNat 5040507901141, Int.negSucc 9692386909107, Int.ofNat 5341420310460, Int.ofNat 1831949491467, Int.negSucc 5088056519540, Int.ofNat 3217385304883, Int.ofNat 746808254930,
    Int.negSucc 2861564503567, Int.ofNat 1728647980007, Int.ofNat 511391529131, Int.negSucc 1724925938855, Int.ofNat 940056546855, Int.ofNat 657255154250, Int.negSucc 1131263623585, Int.ofNat 258793333672,
    Int.ofNat 747583701545, Int.negSucc 672329121508, Int.negSucc 476894334922, Int.ofNat 568031481130, Int.ofNat 377155658857, Int.negSucc 299213697645, Int.negSucc 465856680561, Int.negSucc 75789875629,
    Int.ofNat 440434288252, Int.ofNat 335858301266, Int.negSucc 294231847978, Int.negSucc 586761524424, Int.negSucc 357536321909, Int.ofNat 11252905242, Int.ofNat 276623380427, Int.ofNat 336688723450,
    Int.ofNat 254898098446, Int.ofNat 153108646309, Int.ofNat 74603854938, Int.ofNat 30471247450, Int.ofNat 11077658548, Int.ofNat 3296795018, Int.ofNat 941310454, Int.ofNat 207666844
],
  [
    Int.negSucc 43805245081014790, Int.ofNat 87042676140350262, Int.negSucc 85157693500963482, Int.ofNat 81477141305312411, Int.negSucc 75413474129681861, Int.ofNat 66550146085702577, Int.negSucc 54940638631692408, Int.ofNat 41317454765615997,
    Int.negSucc 27086965905402856, Int.ofNat 14045985304133790, Int.negSucc 3871439790184712, Int.negSucc 2427261617969285, Int.ofNat 4846150407042717, Int.negSucc 4336650812574575, Int.ofNat 2378356171220886, Int.negSucc 380409785160382,
    Int.negSucc 797363498416463, Int.ofNat 996220636378364, Int.negSucc 571300725224518, Int.ofNat 31096901437199, Int.ofNat 272885310075238, Int.negSucc 266456106061170, Int.ofNat 82512646155408, Int.ofNat 94294516681023,
    Int.negSucc 153217517131368, Int.ofNat 93893944200769, Int.ofNat 12059985229595, Int.negSucc 86647498380123, Int.ofNat 91860046550962, Int.negSucc 40623844045539, Int.negSucc 23783388893792, Int.ofNat 59436912176820,
    Int.negSucc 50491005871569, Int.ofNat 12251919727540, Int.ofNat 24533585416610, Int.negSucc 35925229130020, Int.ofNat 20379007618969, Int.ofNat 4797626059753, Int.negSucc 19542315063921, Int.ofNat 15825254422370,
    Int.negSucc 1729529270352, Int.negSucc 9325600623785, Int.ofNat 9662643381767, Int.negSucc 2232023465660, Int.negSucc 4471449311291, Int.ofNat 5246302283492, Int.negSucc 1271512529517, Int.negSucc 2423992548802,
    Int.ofNat 2618421296845, Int.negSucc 389829641726, Int.negSucc 1486702916977, Int.ofNat 1099755027570, Int.ofNat 213615456298, Int.negSucc 650840727289, Int.ofNat 281475275729, Int.ofNat 162683471678,
    Int.negSucc 168796674180, Int.negSucc 81796672890, Int.negSucc 233924872716, Int.ofNat 152853970238, Int.ofNat 508949278247, Int.negSucc 245802738394, Int.negSucc 665579012123, Int.ofNat 100779315922,
    Int.ofNat 576830254911, Int.ofNat 141446723739, Int.negSucc 392417082064, Int.negSucc 548490818128, Int.negSucc 309867831508, Int.ofNat 92996156897, Int.ofNat 315919238736, Int.ofNat 323356521102,
    Int.ofNat 236838710175, Int.ofNat 132206300827, Int.ofNat 61324791284, Int.ofNat 24613791916, Int.ofNat 8097778382, Int.ofNat 2514890843, Int.ofNat 604219662, Int.ofNat 149837101
],
  [
    Int.ofNat 29392906019694742, Int.negSucc 57721457505116843, Int.ofNat 54524235865567857, Int.negSucc 49217333547008651, Int.ofNat 41946434232320517, Int.negSucc 33095178251062224, Int.ofNat 23363506988124387, Int.negSucc 13744784636326998,
    Int.ofNat 5365375464242597, Int.ofNat 794071897740033, Int.negSucc 4201901400757088, Int.ofNat 4969256469810415, Int.negSucc 3820691874027391, Int.ofNat 1828077866634497, Int.negSucc 12999454513811, Int.negSucc 997480397392637,
    Int.ofNat 1107164070288326, Int.negSucc 635950618347266, Int.ofNat 49453253772733, Int.ofNat 306054884740759, Int.negSucc 332260299856640, Int.ofNat 142251666082963, Int.ofNat 73184621030593, Int.negSucc 176483482950058,
    Int.ofNat 139999541811540, Int.negSucc 25636155760360, Int.negSucc 78589778656848, Int.ofNat 114002109486392, Int.negSucc 75870949068622, Int.ofNat 2205257923415, Int.ofNat 56910411443428, Int.negSucc 69631967965660,
    Int.ofNat 38125914238671, Int.ofNat 9225453654290, Int.negSucc 39303393109815, Int.ofNat 36738523904449, Int.negSucc 10956460195944, Int.negSucc 15089945280177, Int.ofNat 23326873168033, Int.negSucc 12883258026767,
    Int.negSucc 3585332812641, Int.ofNat 12162154514021, Int.negSucc 8951376178092, Int.ofNat 38089640826, Int.ofNat 5889447655191, Int.negSucc 5055361582076, Int.ofNat 598162131493, Int.ofNat 2750308455103,
    Int.negSucc 2756522953876, Int.ofNat 385644202984, Int.ofNat 1353896666319, Int.negSucc 1454160907050, Int.ofNat 370376170315, Int.ofNat 868557157996, Int.negSucc 1017328155881, Int.ofNat 91737182681,
    Int.ofNat 791625962940, Int.negSucc 749725564920, Int.negSucc 450662476708, Int.ofNat 845410939286, Int.ofNat 252339338100, Int.negSucc 658863423492, Int.negSucc 343513342123, Int.ofNat 263173226455,
    Int.ofNat 433298465355, Int.ofNat 89371508054, Int.negSucc 468297784185, Int.negSucc 569980219852, Int.negSucc 193915209769, Int.ofNat 165296216172, Int.ofNat 330652161149, Int.ofNat 318332966220,
    Int.ofNat 209375488744, Int.ofNat 112263909416, Int.ofNat 50115335588, Int.ofNat 18373248960, Int.ofNat 6220628092, Int.ofNat 1635234438, Int.ofNat 438058282, Int.ofNat 82623410
],
  [
    Int.negSucc 12304466461529294, Int.ofNat 23797013415680529, Int.negSucc 21429427969798008, Int.ofNat 17719325614777021, Int.negSucc 13038440306835495, Int.ofNat 7917771660038944, Int.negSucc 3004664334096346, Int.negSucc 1036748248507116,
    Int.ofNat 3676529369719254, Int.negSucc 4674497742822879, Int.ofNat 4176279353078295, Int.negSucc 2686138057564243, Int.ofNat 904776530907386, Int.ofNat 516448311838474, Int.negSucc 1198072666200403, Int.ofNat 1129496649674724,
    Int.negSucc 598941432094689, Int.ofNat 2746599791195, Int.ofNat 357226620237418, Int.negSucc 387897116868418, Int.ofNat 188559476698086, Int.ofNat 55607261030930, Int.negSucc 195062207600635, Int.ofNat 182246730753031,
    Int.negSucc 66332848674666, Int.negSucc 61388307164983, Int.ofNat 127071477114091, Int.negSucc 108440411335936, Int.ofNat 33868751210989, Int.ofNat 43771580058801, Int.negSucc 80260709508333, Int.ofNat 62925318794579,
    Int.negSucc 12665212219047, Int.negSucc 33521690932767, Int.ofNat 48085079507327, Int.negSucc 28637892588763, Int.negSucc 4289966259987, Int.ofNat 25482976184975, Int.negSucc 23514984323384, Int.ofNat 5586046355586,
    Int.ofNat 10908940205477, Int.negSucc 14488224346656, Int.ofNat 6139251744545, Int.ofNat 4369683244519, Int.negSucc 8009001139758, Int.ofNat 4117264313987, Int.ofNat 1903863108864, Int.negSucc 4459409246852,
    Int.ofNat 2255421116382, Int.ofNat 1206561591675, Int.negSucc 2551666901803, Int.ofNat 996013614360, Int.ofNat 1093336432033, Int.negSucc 1339135657202, Int.ofNat 135258468255, Int.ofNat 823662841925,
    Int.negSucc 568186694817, Int.negSucc 436777975616, Int.ofNat 327119197863, Int.ofNat 303322323893, Int.ofNat 51103595155, Int.negSucc 379819464517, Int.negSucc 415922201882, Int.ofNat 311625302959,
    Int.ofNat 542535544611, Int.negSucc 114193962016, Int.negSucc 575422107979, Int.negSucc 467748885046, Int.negSucc 117105945341, Int.ofNat 228508978885, Int.ofNat 356082801988, Int.ofNat 291436993365,
    Int.ofNat 185504158714, Int.ofNat 93130960840, Int.ofNat 38443003996, Int.ofNat 14236701755, Int.ofNat 4117904981, Int.ofNat 1192480437, Int.ofNat 244132482, Int.ofNat 56739800
],
  [
    Int.ofNat 1848120412757526, Int.negSucc 3332490670203195, Int.ofNat 2304145969286934, Int.negSucc 793809358458099, Int.negSucc 917209356443918, Int.ofNat 2490347435291164, Int.negSucc 3594751762875403, Int.ofNat 3988795259270626,
    Int.negSucc 3597423411776476, Int.ofNat 2553587496050723, Int.negSucc 1175087400983175, Int.negSucc 130912044141295, Int.ofNat 1008322929946585, Int.negSucc 1280883781657392, Int.ofNat 1008177687783459, Int.negSucc 439026525311036,
    Int.negSucc 115570168152152, Int.ofNat 424716192703260, Int.negSucc 423450801727861, Int.ofNat 205971361862905, Int.ofNat 56337175560734, Int.negSucc 216948369146825, Int.ofNat 219590923008486, Int.negSucc 103112182596176,
    Int.negSucc 43064134817472, Int.ofNat 135728818317894, Int.negSucc 138493254165352, Int.ofNat 68467821884346, Int.ofNat 22966537390070, Int.negSucc 83062789825117, Int.ofNat 85449129878011, Int.negSucc 39811552218746,
    Int.negSucc 18086255257843, Int.ofNat 51929597938938, Int.negSucc 46225529520157, Int.ofNat 13291100054321, Int.ofNat 19305108109015, Int.negSucc 30415395245407, Int.ofNat 17814676288554, Int.ofNat 3278283088882,
    Int.negSucc 15616637309758, Int.ofNat 12773156128811, Int.negSucc 1355388136604, Int.negSucc 7276897360520, Int.ofNat 7344339270023, Int.negSucc 1519536255468, Int.negSucc 3421497867427, Int.ofNat 3721927572283,
    Int.negSucc 870186846651, Int.negSucc 1746759822669, Int.ofNat 1709107722808, Int.negSucc 248846587080, Int.negSucc 648129003985, Int.ofNat 750200525252, Int.negSucc 314629303923, Int.negSucc 265909155592,
    Int.ofNat 485414500361, Int.negSucc 451108922202, Int.negSucc 288959537603, Int.ofNat 803937819489, Int.ofNat 56260022268, Int.negSucc 844027213837, Int.negSucc 117306952386, Int.ofNat 566215424450,
    Int.ofNat 288358573900, Int.negSucc 234776872251, Int.negSucc 562263634558, Int.negSucc 444291898937, Int.ofNat 1923737756, Int.ofNat 296180789143, Int.ofNat 345634098475, Int.ofNat 273164095417,
    Int.ofNat 156969837201, Int.ofNat 73960541211, Int.ofNat 30104874099, Int.ofNat 9647512352, Int.ofNat 3023782108, Int.ofNat 674798911, Int.ofNat 168540331, Int.ofNat 25509568
],
  [
    Int.ofNat 1266911512928224, Int.negSucc 2594856241333216, Int.ofNat 2747625491674850, Int.negSucc 2907759876114424, Int.ofNat 2960033652791222, Int.negSucc 2791838631465741, Int.ofNat 2334602075193383, Int.negSucc 1598130709567845,
    Int.ofNat 686971505075614, Int.ofNat 217603984102217, Int.negSucc 908936247633313, Int.ofNat 1228991015519160, Int.negSucc 1132809259615683, Int.ofNat 713537988332989, Int.negSucc 168258918188674, Int.negSucc 283246739789876,
    Int.ofNat 489861317620582, Int.negSucc 425830114971797, Int.ofNat 184284656431318, Int.ofNat 82688455449042, Int.negSucc 244949776170091, Int.ofNat 249242457166710, Int.negSucc 129192583553006, Int.negSucc 30195341499879,
    Int.ofNat 142990425315646, Int.negSucc 163662626927553, Int.ofNat 100074229538686, Int.ofNat 538563540482, Int.negSucc 80766128133184, Int.ofNat 103446667438333, Int.negSucc 67031318376989, Int.ofNat 2217027671994,
    Int.ofNat 49500644096816, Int.negSucc 60996123351774, Int.ofNat 33727801641642, Int.ofNat 7192176015677, Int.negSucc 32986555769586, Int.ofNat 30609793896940, Int.negSucc 8807458283613, Int.negSucc 12689006145832,
    Int.ofNat 18891631232547, Int.negSucc 9888693270240, Int.negSucc 3399802645391, Int.ofNat 10010849864976, Int.negSucc 6819323607850, Int.negSucc 477472643981, Int.ofNat 4960275635777, Int.negSucc 4156441649742,
    Int.ofNat 101273338314, Int.ofNat 2678508507765, Int.negSucc 2353551671178, Int.ofNat 106544171771, Int.ofNat 1706982038467, Int.negSucc 1414022602696, Int.negSucc 241661315432, Int.ofNat 1256562033920,
    Int.negSucc 736566836070, Int.negSucc 737962139896, Int.ofNat 849516034046, Int.ofNat 383462052310, Int.negSucc 534547387200, Int.negSucc 392219130147, Int.ofNat 36276266745, Int.ofNat 417650017486,
    Int.ofNat 304888170437, Int.negSucc 374450260546, Int.negSucc 644544199652, Int.negSucc 293472642587, Int.ofNat 100034048316, Int.ofNat 325672449784, Int.ofNat 350377345982, Int.ofNat 237558468878,
    Int.ofNat 130232265482, Int.ofNat 58677274113, Int.ofNat 21011975356, Int.ofNat 7141708842, Int.ofNat 1746027729, Int.ofNat 468656454, Int.ofNat 76747771, Int.ofNat 16612795
],
  [
    Int.negSucc 674963686390954, Int.ofNat 1313230966481081, Int.negSucc 1197375013200808, Int.ofNat 989018917658014, Int.negSucc 678371700193881, Int.ofNat 273397640925715, Int.ofNat 187995650728785, Int.negSucc 635341404198829,
    Int.ofNat 976786422812563, Int.negSucc 1125801603599227, Int.ofNat 1034630542480870, Int.negSucc 722442024128942, Int.ofNat 280122919561190, Int.ofNat 154130227255383, Int.negSucc 445491499379860, Int.ofNat 515545925822034,
    Int.negSucc 374730581100590, Int.ofNat 113738873107295, Int.ofNat 140116537816668, Int.negSucc 281834523546540, Int.ofNat 271282085859102, Int.negSucc 141608353897693, Int.negSucc 27403429502898, Int.ofNat 152702937327046,
    Int.negSucc 185649961392846, Int.ofNat 127710755092349, Int.negSucc 21708804356894, Int.negSucc 74242702222742, Int.ofNat 115633440422562, Int.negSucc 91381495414747, Int.ofNat 25377120068720, Int.ofNat 40139669769725,
    Int.negSucc 69239844996422, Int.ofNat 52687401721649, Int.negSucc 9338512646348, Int.negSucc 28899932781341, Int.ofNat 39245147137862, Int.negSucc 21930809170814, Int.negSucc 5113736924623, Int.ofNat 20891412795111,
    Int.negSucc 17549091561286, Int.ofNat 2821239417646, Int.ofNat 9536974174223, Int.negSucc 10823520735586, Int.ofNat 3396633688090, Int.ofNat 4288540208017, Int.negSucc 6072464859546, Int.ofNat 2175914418801,
    Int.ofNat 2251957659772, Int.negSucc 3320738440578, Int.ofNat 948535213869, Int.ofNat 1514039400667, Int.negSucc 1540054877803, Int.ofNat 135773140847, Int.ofNat 792786369942, Int.negSucc 620391787089,
    Int.negSucc 192604061770, Int.ofNat 204122898589, Int.ofNat 25147424846, Int.ofNat 318879046498, Int.negSucc 164361022830, Int.negSucc 679818566759, Int.ofNat 150038633428, Int.ofNat 676335263584,
    Int.ofNat 15926889417, Int.negSucc 544510329148, Int.negSucc 526463935491, Int.negSucc 214086327526, Int.ofNat 191992172123, Int.ofNat 373481802336, Int.ofNat 317399200756, Int.ofNat 208341032085,
    Int.ofNat 105015983006, Int.ofNat 42478876134, Int.ofNat 15701713763, Int.ofNat 4230617323, Int.ofNat 1220807941, Int.ofNat 217145586, Int.ofNat 50265325, Int.ofNat 5434898
],
  [
    Int.negSucc 260886244947216, Int.ofNat 544175708715818, Int.negSucc 608328435114771, Int.ofNat 704491654931726, Int.negSucc 814020121426117, Int.ofNat 908674666752614, Int.negSucc 952618605061909, Int.ofNat 910231147554685,
    Int.negSucc 757974668614411, Int.ofNat 498355272440226, Int.negSucc 168153095481819, Int.negSucc 164127692384108, Int.ofNat 416399187279386, Int.negSucc 521331774972401, Int.ofNat 455186447872905, Int.negSucc 251825468482388,
    Int.negSucc 6805126685818, Int.ofNat 222203117054265, Int.negSucc 319716945036624, Int.ofNat 277447969961002, Int.negSucc 132080589654618, Int.negSucc 42984367653104, Int.ofNat 171456483723706, Int.negSucc 207576116035960,
    Int.ofNat 150402672726374, Int.negSucc 39151655850501, Int.negSucc 69052747534633, Int.ofNat 126288512702760, Int.negSucc 114005537074929, Int.ofNat 49655056717119, Int.ofNat 26387158229503, Int.negSucc 72751966801063,
    Int.ofNat 70164696785984, Int.negSucc 29563812136052, Int.negSucc 18239883062158, Int.ofNat 43187123903119, Int.negSucc 35464311446562, Int.ofNat 7620548802949, Int.ofNat 17250826096955, Int.negSucc 23431145244883,
    Int.ofNat 11833892229828, Int.ofNat 4383975498435, Int.negSucc 12288322594791, Int.ofNat 8682630206780, Int.ofNat 260449054166, Int.negSucc 5889933145757, Int.ofNat 4955377991653, Int.negSucc 604435475089,
    Int.negSucc 2806788097600, Int.ofNat 2638707198212, Int.negSucc 397767089664, Int.negSucc 1186280990791, Int.ofNat 1404456768723, Int.negSucc 522567263195, Int.negSucc 682041815413, Int.ofNat 1019006659197,
    Int.negSucc 432238375825, Int.negSucc 748809020434, Int.ofNat 967613817217, Int.ofNat 325470609682, Int.negSucc 955320821336, Int.negSucc 250728348161, Int.ofNat 533268117231, Int.ofNat 343842368218,
    Int.negSucc 108952866853, Int.negSucc 548772747875, Int.negSucc 540657468469, Int.negSucc 54781864229, Int.ofNat 290803390923, Int.ofNat 362737054154, Int.ofNat 299176281788, Int.ofNat 171568636178,
    Int.ofNat 79513154646, Int.ofNat 32095459804, Int.ofNat 9598632204, Int.ofNat 2980206718, Int.ofNat 578332189, Int.ofNat 143087970, Int.ofNat 16686636, Int.ofNat 3343895
]
]

private def c2_LHA_3_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 352990132232864, Int.negSucc 699544117652972, Int.ofNat 678143755537503, Int.negSucc 635742912830407, Int.ofNat 563768442104220, Int.negSucc 453645504869245, Int.ofNat 300855596256452, Int.negSucc 109980305821462,
    Int.negSucc 101353052266831, Int.ofNat 301274248975727, Int.negSucc 449056608361428, Int.ofNat 505639838770292, Int.negSucc 449492252587896, Int.ofNat 288460871828651, Int.negSucc 64802506465728, Int.negSucc 155996579188434,
    Int.ofNat 305606984822696, Int.negSucc 340064602633879, Int.ofNat 256275647064119, Int.negSucc 94607246581697, Int.negSucc 78868427662009, Int.ofNat 198832467992490, Int.negSucc 226673626119112, Int.ofNat 163628553879437,
    Int.negSucc 46505908073475, Int.negSucc 69766847525070, Int.ofNat 137015920472631, Int.negSucc 133128940592371, Int.ofNat 70332935054039, Int.ofNat 13239148405629, Int.negSucc 73902159723189, Int.ofNat 84905588726252,
    Int.negSucc 49278332593383, Int.negSucc 4920119706311, Int.ofNat 43590596774433, Int.negSucc 47555721404705, Int.ofNat 22077174854198, Int.ofNat 10075374726749, Int.negSucc 27118705406864, Int.ofNat 21604093940805,
    Int.negSucc 3289121135745, Int.negSucc 11698399481400, Int.ofNat 14059488166061, Int.negSucc 5490106440968, Int.negSucc 4419235352228, Int.ofNat 7786050154222, Int.negSucc 4274375856237, Int.negSucc 1620328207690,
    Int.ofNat 4376804806359, Int.negSucc 2659618093749, Int.negSucc 812637005042, Int.ofNat 2630256341194, Int.negSucc 1487807723326, Int.negSucc 776178421608, Int.ofNat 1624246696788, Int.negSucc 650071258109,
    Int.negSucc 945374806156, Int.ofNat 884605460742, Int.ofNat 393128783551, Int.negSucc 472792370645, Int.negSucc 323611336472, Int.negSucc 127399065022, Int.ofNat 342545615690, Int.ofNat 460783385197,
    Int.negSucc 305552701942, Int.negSucc 704820422771, Int.negSucc 345582708469, Int.ofNat 70247355090, Int.ofNat 330037311403, Int.ofNat 377496864372, Int.ofNat 253514576282, Int.ofNat 137260968670,
    Int.ofNat 60867572899, Int.ofNat 20381948076, Int.ofNat 6818036521, Int.ofNat 1450969811, Int.ofNat 383585633, Int.ofNat 48416820, Int.ofNat 10329251, Int.ofNat 599397
],
  [
    Int.ofNat 15840033597292, Int.negSucc 43192725203230, Int.ofNat 77143264803964, Int.negSucc 132279826140408, Int.ofNat 204955101047935, Int.negSucc 288679744688753, Int.ofNat 372166875050443, Int.negSucc 439851323856558,
    Int.ofNat 472676633641440, Int.negSucc 452777723851161, Int.ofNat 368985507233357, Int.negSucc 224095090275631, Int.ofNat 38684026888180, Int.ofNat 149765533232147, Int.negSucc 295666654516000, Int.ofNat 359478545989325,
    Int.negSucc 322959674129714, Int.ofNat 198515801755312, Int.negSucc 27441572881143, Int.negSucc 133495204359055, Int.ofNat 232393995708712, Int.negSucc 241392539405404, Int.ofNat 166130484101321, Int.negSucc 42805684362281,
    Int.negSucc 77472501886021, Int.ofNat 148727005483338, Int.negSucc 148714726922265, Int.ofNat 86803047170491, Int.ofNat 1768760910233, Int.negSucc 72801382714747, Int.ofNat 95623321041931, Int.negSucc 66592030064438,
    Int.ofNat 9718706002200, Int.ofNat 39462572247551, Int.negSucc 55444564529942, Int.ofNat 35649399027546, Int.negSucc 9873855046, Int.negSucc 26281958893783, Int.ofNat 28863181718645, Int.negSucc 11924158141827,
    Int.negSucc 7941820175764, Int.ofNat 16538407236592, Int.negSucc 10863747786762, Int.negSucc 973926219934, Int.ofNat 8333307210938, Int.negSucc 7011667002530, Int.ofNat 572973547189, Int.ofNat 4160144653557,
    Int.negSucc 3986491667913, Int.ofNat 411513726680, Int.ofNat 2325347543558, Int.negSucc 1856034069996, Int.negSucc 4697444656, Int.ofNat 991240745522, Int.negSucc 827070561146, Int.negSucc 19402268013,
    Int.ofNat 311156886762, Int.negSucc 301934775750, Int.ofNat 422032563303, Int.ofNat 96412110744, Int.negSucc 863429581560, Int.ofNat 6735436208, Int.ofNat 788908183612, Int.ofNat 77944729293,
    Int.negSucc 549623709139, Int.negSucc 549974214232, Int.negSucc 263288788117, Int.ofNat 185998474100, Int.ofNat 400797280121, Int.ofNat 333665980829, Int.ofNat 217180869290, Int.ofNat 106750616752,
    Int.ofNat 40461767601, Int.ofNat 14612142614, Int.ofNat 3430822628, Int.ofNat 969082595, Int.ofNat 132917165, Int.ofNat 30159441, Int.ofNat 1881618, Int.ofNat 347092
],
  [
    Int.negSucc 214268483087851, Int.ofNat 429627748760711, Int.negSucc 431746401105047, Int.ofNat 431853746034307, Int.negSucc 424746155157388, Int.ofNat 403811040485426, Int.negSucc 361623463899887, Int.ofNat 291881423779839,
    Int.negSucc 191658309463222, Int.ofNat 64279347846461, Int.ofNat 78420492747273, Int.negSucc 216016245718487, Int.ofNat 321994572098684, Int.negSucc 370732863737349, Int.ofNat 345337521515582, Int.negSucc 246647274348334,
    Int.ofNat 95599289183495, Int.ofNat 68849175254224, Int.negSucc 201931223412106, Int.ofNat 266199667982322, Int.negSucc 246153876825276, Int.ofNat 153318217539766, Int.negSucc 23458162563955, Int.negSucc 96351448256037,
    Int.ofNat 165192420859021, Int.negSucc 162897340634186, Int.ofNat 98702859218650, Int.negSucc 5537474355754, Int.negSucc 73414546147628, Int.ofNat 105447704511560, Int.negSucc 82812612659538, Int.ofNat 24965911117127,
    Int.ofNat 32774794632987, Int.negSucc 60560433131610, Int.ofNat 49037591689771, Int.negSucc 12975332146794, Int.negSucc 21285598707624, Int.ofNat 33685833745415, Int.negSucc 21929393621341, Int.negSucc 386216521710,
    Int.ofNat 15838325048053, Int.negSucc 15973614242591, Int.ofNat 5193724549942, Int.ofNat 5890003218760, Int.negSucc 9120040296683, Int.ofNat 4498074969891, Int.ofNat 1719341647667, Int.negSucc 4673609194911,
    Int.ofNat 3028006887543, Int.ofNat 480854109130, Int.negSucc 2281534252463, Int.ofNat 1807654592672, Int.negSucc 161708401119, Int.negSucc 1342900569308, Int.ofNat 1336381857494, Int.negSucc 148160165845,
    Int.negSucc 1189632223523, Int.ofNat 1028404025765, Int.ofNat 579000881035, Int.negSucc 1089615880639, Int.negSucc 321961701391, Int.ofNat 570586196413, Int.ofNat 334964226329, Int.negSucc 62336285671,
    Int.negSucc 538862798953, Int.negSucc 603249451852, Int.negSucc 62923376889, Int.ofNat 319101318720, Int.ofNat 380427155858, Int.ofNat 311871566837, Int.ofNat 172292487822, Int.ofNat 74958175114,
    Int.ofNat 29310379371, Int.ofNat 7646855596, Int.ofNat 2308385819, Int.ofNat 345588434, Int.ofNat 83333277, Int.ofNat 5607414, Int.ofNat 1096811, Int.ofNat 0
],
  [
    Int.ofNat 87146162257822, Int.negSucc 167902592084142, Int.ofNat 148039173393925, Int.negSucc 114379581524415, Int.ofNat 65781924564529, Int.negSucc 2657242040884, Int.negSucc 73723656639578, Int.ofNat 158471714538411,
    Int.negSucc 243954315421129, Int.ofNat 317943913488036, Int.negSucc 366451375919435, Int.ofNat 374766868231681, Int.negSucc 333193941325279, Int.ofNat 240177982687063, Int.negSucc 106990738234764, Int.negSucc 43068408430474,
    Int.ofNat 178004163862787, Int.negSucc 265744412021939, Int.ofNat 284109695201403, Int.negSucc 228931487133553, Int.ofNat 117812684718910, Int.ofNat 14715044689143, Int.negSucc 126857545610731, Int.ofNat 184439278152503,
    Int.negSucc 172502269898317, Int.ofNat 101656235986058, Int.negSucc 4150073744848, Int.negSucc 79142724136849, Int.ofNat 115733867546609, Int.negSucc 96087123395188, Int.ofNat 37067642043538, Int.ofNat 27513751929997,
    Int.negSucc 64956322450051, Int.ofNat 61017341059569, Int.negSucc 25795042700869, Int.negSucc 15167949216998, Int.ofNat 37061202178380, Int.negSucc 31633745720603, Int.ofNat 8532866270873, Int.ofNat 13563802541401,
    Int.negSucc 20513220594106, Int.ofNat 12093366482833, Int.ofNat 2050150793637, Int.negSucc 10627113342781, Int.ofNat 8886661212171, Int.negSucc 1358907272254, Int.negSucc 4975352493749, Int.ofNat 5636974498526,
    Int.negSucc 1612623604012, Int.negSucc 2563110919155, Int.ofNat 3422294109685, Int.negSucc 1007663335804, Int.negSucc 1652535109190, Int.ofNat 1948745575993, Int.negSucc 391010192802, Int.negSucc 1264675568234,
    Int.ofNat 1001600964626, Int.ofNat 438724730454, Int.negSucc 584981123784, Int.negSucc 221969145400, Int.negSucc 153858951781, Int.ofNat 249620771700, Int.ofNat 548426928097, Int.negSucc 283349807910,
    Int.negSucc 779980957932, Int.negSucc 348123608224, Int.ofNat 99003627658, Int.ofNat 353689734679, Int.ofNat 399654742440, Int.ofNat 253980700147, Int.ofNat 129222524688, Int.ofNat 54943898073,
    Int.ofNat 16064391596, Int.ofNat 5185639131, Int.ofNat 851721252, Int.ofNat 218115309, Int.ofNat 15884741, Int.ofNat 3290435, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 128163567439464, Int.negSucc 260986489000120, Int.ofNat 274504804061110, Int.negSucc 295445438092219, Int.ofNat 321216488030230, Int.negSucc 347829260617940, Int.ofNat 369828795553567, Int.negSucc 380345841038958,
    Int.ofNat 371868848631231, Int.negSucc 337325360458311, Int.ofNat 272222665269898, Int.negSucc 176645463096560, Int.ofNat 57505519835407, Int.ofNat 70951873112109, Int.negSucc 188249767377488, Int.ofNat 271659776766750,
    Int.negSucc 302084352590070, Int.ofNat 270326569183902, Int.negSucc 182120035101471, Int.ofNat 58378970291605, Int.ofNat 68430765663105, Int.negSucc 163902394778446, Int.ofNat 201826998606234, Int.negSucc 174108919226386,
    Int.ofNat 94323335116558, Int.ofNat 6238326914606, Int.negSucc 89260802669560, Int.ofNat 125364416285062, Int.negSucc 105230142339383, Int.ofNat 44678066678769, Int.ofNat 24035722147001, Int.negSucc 68074897442061,
    Int.ofNat 69948007129287, Int.negSucc 36567148628577, Int.negSucc 8363712584110, Int.ofNat 37896161717297, Int.negSucc 38759817929821, Int.ofNat 17013613051881, Int.ofNat 9288555896378, Int.negSucc 22517701960952,
    Int.ofNat 17638296649847, Int.negSucc 2610051869221, Int.negSucc 9853102568158, Int.ofNat 11672915238195, Int.negSucc 4566313303530, Int.negSucc 3758058874984, Int.ofNat 6541419546471, Int.negSucc 3451012658827,
    Int.negSucc 1444628032483, Int.ofNat 3623625030137, Int.negSucc 1844029930144, Int.negSucc 787766569852, Int.ofNat 1563351772661, Int.negSucc 927293057813, Int.negSucc 212776324771, Int.ofNat 657890595877,
    Int.negSucc 503124280787, Int.ofNat 284087136024, Int.ofNat 354119289086, Int.negSucc 948398077793, Int.negSucc 119706171084, Int.ofNat 919293530260, Int.ofNat 79538412791, Int.negSucc 638202009434,
    Int.negSucc 548138293335, Int.negSucc 243406920196, Int.ofNat 221898493176, Int.ofNat 442484603404, Int.ofNat 337855035246, Int.ofNat 206405125809, Int.ofNat 96024185978, Int.ofNat 31793338330,
    Int.ofNat 10985335399, Int.ofNat 1991104168, Int.ofNat 541239276, Int.ofNat 42825909, Int.ofNat 9383833, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 184470116394936, Int.ofNat 367282122795288, Int.negSucc 362067656331223, Int.ofNat 351569724448827, Int.negSucc 333768225291614, Int.ofNat 305505420436479, Int.negSucc 264113909617672, Int.ofNat 206865323776057,
    Int.negSucc 133247584824455, Int.ofNat 44586078411186, Int.ofNat 53457836240495, Int.negSucc 152067906949536, Int.ofNat 238046088095610, Int.negSucc 297323680994749, Int.ofNat 316319624724635, Int.negSucc 287464493987460,
    Int.ofNat 211422861056312, Int.negSucc 100297745835534, Int.negSucc 23998399819151, Int.ofNat 133744523695475, Int.negSucc 202339445751541, Int.ofNat 213224455425452, Int.negSucc 165013576732871, Int.ofNat 75050267702077,
    Int.ofNat 26604775917528, Int.negSucc 105350747395025, Int.ofNat 135886035395192, Int.negSucc 111753073179405, Int.ofNat 48247373763389, Int.ofNat 23420038817785, Int.negSucc 71654466131310, Int.ofNat 77936276219927,
    Int.negSucc 46353971416354, Int.negSucc 940991874064, Int.ofNat 36859745480059, Int.negSucc 44531577028664, Int.ofNat 25821404167499, Int.ofNat 2651072469270, Int.negSucc 21929080103690, Int.ofNat 22540011656570,
    Int.negSucc 8835929317463, Int.negSucc 6406852506165, Int.ofNat 12893967689098, Int.negSucc 8710812349284, Int.negSucc 360813313903, Int.ofNat 6046379823647, Int.negSucc 5649663733665, Int.ofNat 1347049693154,
    Int.ofNat 2692558651852, Int.negSucc 3270673564162, Int.ofNat 1235015402715, Int.ofNat 938120761829, Int.negSucc 1977203676127, Int.ofNat 1180155668281, Int.ofNat 462247548853, Int.negSucc 1565493614162,
    Int.ofNat 912380654571, Int.ofNat 895478975066, Int.negSucc 1272515255508, Int.negSucc 406098166431, Int.ofNat 750958759213, Int.ofNat 294971238005, Int.negSucc 148157028059, Int.negSucc 544646457394,
    Int.negSucc 618128295116, Int.negSucc 12817431660, Int.ofNat 392030259106, Int.ofNat 397167176925, Int.ofNat 303421866757, Int.ofNat 155906093490, Int.ofNat 59223702377, Int.ofNat 21936366868,
    Int.ofNat 4417497746, Int.ofNat 1274154716, Int.ofNat 110007135, Int.ofNat 25470406, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 52112276831711, Int.negSucc 99196842201134, Int.ofNat 83729845845995, Int.negSucc 57995277947306, Int.ofNat 21693555745151, Int.ofNat 24440431574371, Int.negSucc 79306046665036, Int.ofNat 139985003565315,
    Int.negSucc 202190930124021, Int.ofNat 259445328084373, Int.negSucc 303812780095471, Int.ofNat 326578823804854, Int.negSucc 319779938229010, Int.ofNat 278669947880273, Int.negSucc 203353772558747, Int.ofNat 101360081604442,
    Int.ofNat 13184815205210, Int.negSucc 120037817830250, Int.ofNat 198137110798988, Int.negSucc 229842290923113, Int.ofNat 207722950883952, Int.negSucc 137579693132633, Int.ofNat 39037493737663, Int.ofNat 59017120149724,
    Int.negSucc 127394327662049, Int.ofNat 146111952859877, Int.negSucc 112976348753029, Int.ofNat 44629134955791, Int.ofNat 29279991463330, Int.negSucc 78514504351741, Int.ofNat 85796400015244, Int.negSucc 54024952829721,
    Int.ofNat 3982880318850, Int.ofNat 36966792627197, Int.negSucc 50348152979727, Int.ofNat 34349929994364, Int.negSucc 3863056836388, Int.negSucc 20925487160379, Int.ofNat 27364256751796, Int.negSucc 15641666872775,
    Int.negSucc 2311478936929, Int.ofNat 13685999590770, Int.negSucc 13160697639649, Int.ofNat 3828704478533, Int.ofNat 5273876316454, Int.negSucc 8024606540726, Int.ofNat 4331173045550, Int.ofNat 1576005485560,
    Int.negSucc 4656403624128, Int.ofNat 3218735660635, Int.ofNat 486373908427, Int.negSucc 2819183341791, Int.ofNat 1955209416879, Int.ofNat 317298323837, Int.negSucc 1798802952051, Int.ofNat 1061701339244,
    Int.ofNat 724247533924, Int.negSucc 916549580795, Int.negSucc 205319251915, Int.ofNat 47780655391, Int.ofNat 166472043763, Int.ofNat 519945197504, Int.negSucc 308408444499, Int.negSucc 869705504033,
    Int.negSucc 294141922067, Int.ofNat 207375362663, Int.ofNat 395820488923, Int.ofNat 406060517358, Int.ofNat 233911758015, Int.ofNat 103677154762, Int.ofNat 41257150281, Int.ofNat 9304600457,
    Int.ofNat 2847136375, Int.ofNat 269502095, Int.ofNat 65871741, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 117019992800527, Int.negSucc 237411325501747, Int.ofNat 247357970967748, Int.negSucc 262794077035135, Int.ofNat 282181327700040, Int.negSucc 302897638924918, Int.ofNat 321680770138831, Int.negSucc 334204705545139,
    Int.ofNat 335743592665105, Int.negSucc 321354116719983, Int.ofNat 286975959329331, Int.negSucc 230429543868811, Int.ofNat 152636810582691, Int.negSucc 58820974117463, Int.negSucc 41472699976010, Int.ofNat 134540990372822,
    Int.negSucc 205262927627816, Int.ofNat 239579926995921, Int.negSucc 229297496775746, Int.ofNat 174787456306350, Int.negSucc 87352699975176, Int.negSucc 12342286173322, Int.ofNat 98940653385637, Int.negSucc 149122405986203,
    Int.ofNat 150352080000131, Int.negSucc 104951068878127, Int.ofNat 31708024671379, Int.ofNat 41429023743074, Int.negSucc 87427248704046, Int.ofNat 91259408057184, Int.negSucc 57227452518132, Int.ofNat 4924871653733,
    Int.ofNat 38741799223228, Int.negSucc 54907598558818, Int.ofNat 40560093936069, Int.negSucc 8643504628822, Int.negSucc 19976016533011, Int.ofNat 30618095969110, Int.negSucc 21039288165420, Int.ofNat 1475782098237,
    Int.ofNat 13579982864646, Int.negSucc 16066042102758, Int.ofNat 7389966949002, Int.ofNat 3792419911661, Int.negSucc 9161258860137, Int.ofNat 6372669419357, Int.ofNat 170098618585, Int.negSucc 4638109939863,
    Int.ofNat 4271592248132, Int.negSucc 445072102142, Int.negSucc 2481973394805, Int.ofNat 2098787858363, Int.negSucc 368909223901, Int.negSucc 971412112187, Int.ofNat 1051946649637, Int.negSucc 318062684340,
    Int.negSucc 179608053403, Int.ofNat 517279624459, Int.negSucc 826006415199, Int.negSucc 246636177951, Int.ofNat 1035897946528, Int.ofNat 40277977651, Int.negSucc 834217706556, Int.negSucc 514999046640,
    Int.negSucc 117738422820, Int.ofNat 300604504847, Int.ofNat 485362942692, Int.ofNat 321647895152, Int.ofNat 170171106096, Int.ofNat 72984188560, Int.ofNat 18609287663, Int.ofNat 6040820787,
    Int.ofNat 630280250, Int.ofNat 162483629, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 169170165714926, Int.ofNat 337325611124667, Int.negSucc 334397124306703, Int.ofNat 328133524372935, Int.negSucc 317425598332596, Int.ofNat 299842228564945, Int.negSucc 273606317106492, Int.ofNat 236247704390829,
    Int.negSucc 186736075931371, Int.ofNat 124541310335895, Int.negSucc 51685132471163, Int.negSucc 27959570709058, Int.ofNat 107472408469763, Int.negSucc 177920876954000, Int.ofNat 229124033691187, Int.negSucc 251423285402711,
    Int.ofNat 238664784410156, Int.negSucc 189650175397835, Int.ofNat 111342386546735, Int.negSucc 17189283529662, Int.negSucc 72890616063693, Int.ofNat 138916050861553, Int.negSucc 164719293145561, Int.ofNat 144869916928099,
    Int.negSucc 87006926075783, Int.ofNat 10572739056642, Int.ofNat 58169402150013, Int.negSucc 96956476105176, Int.ofNat 94361998149803, Int.negSucc 56513552006494, Int.ofNat 2952447376339, Int.ofNat 41516257688993,
    Int.negSucc 58484091212953, Int.ofNat 44951140680197, Int.negSucc 12737854688451, Int.negSucc 18369220887014, Int.ofNat 32306145020964, Int.negSucc 25336634935347, Int.ofNat 5965958089120, Int.ofNat 11761545710920,
    Int.negSucc 17498292293764, Int.ofNat 10840119634204, Int.ofNat 667332295840, Int.negSucc 8559099437422, Int.ofNat 8138457423774, Int.negSucc 2322784037261, Int.negSucc 3095702148715, Int.ofNat 4808145389318,
    Int.negSucc 2447595847820, Int.negSucc 973672987708, Int.ofNat 2329440059263, Int.negSucc 1818786061580, Int.ofNat 206752834760, Int.ofNat 1272659109103, Int.negSucc 1601560031762, Int.ofNat 428065202076,
    Int.ofNat 1269123334767, Int.negSucc 1374178026097, Int.negSucc 591133761667, Int.ofNat 1080909974537, Int.ofNat 262766601457, Int.negSucc 432168674245, Int.negSucc 558940267969, Int.negSucc 528859800024,
    Int.ofNat 101322249102, Int.ofNat 498694251003, Int.ofNat 399991714063, Int.ofNat 260960516036, Int.ofNat 121186693291, Int.ofNat 35338743544, Int.ofNat 12171681516, Int.ofNat 1408334700,
    Int.ofNat 382622739, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 74029426779787, Int.negSucc 144268382762824, Int.ofNat 133074236716025, Int.negSucc 114002526317286, Int.ofNat 87120577188502, Int.negSucc 52095525190459, Int.ofNat 9675824521543, Int.ofNat 39332969996092,
    Int.negSucc 92310428909814, Int.ofNat 146177915930011, Int.negSucc 195630877189805, Int.ofNat 235201976886136, Int.negSucc 257987703911301, Int.ofNat 258632798066499, Int.negSucc 232859116518723, Int.ofNat 180733553658092,
    Int.negSucc 106387851279394, Int.ofNat 19623096096989, Int.ofNat 65688078085538, Int.negSucc 133725823830629, Int.ofNat 170140054998465, Int.negSucc 167006875066426, Int.ofNat 125109894169297, Int.negSucc 56416467471641,
    Int.negSucc 19479769774294, Int.ofNat 79848031788658, Int.negSucc 107017007835661, Int.ofNat 94877503942202, Int.negSucc 51454683080525, Int.negSucc 3518140493128, Int.ofNat 47114754382359, Int.negSucc 63143055678071,
    Int.ofNat 48658053015444, Int.negSucc 15492714893826, Int.negSucc 17686942996916, Int.ofNat 34657608433650, Int.negSucc 29814014103058, Int.ofNat 10674532454264, Int.ofNat 9568761686744, Int.negSucc 19151587709385,
    Int.ofNat 14850251557444, Int.negSucc 3128329609908, Int.negSucc 7495690818180, Int.ofNat 10366511151980, Int.negSucc 5589342389361, Int.negSucc 1346631784785, Int.ofNat 5531697515036, Int.negSucc 4797221826259,
    Int.ofNat 708432986192, Int.ofNat 2829687885909, Int.negSucc 3356498198093, Int.ofNat 967866004005, Int.ofNat 1570156810448, Int.negSucc 2248445508568, Int.ofNat 701534912747, Int.ofNat 1366226361994,
    Int.negSucc 1339015233991, Int.negSucc 442292544908, Int.ofNat 561539645391, Int.ofNat 144570822138, Int.ofNat 250867209805, Int.negSucc 371867106068, Int.negSucc 903832945659, Int.negSucc 168812344689,
    Int.ofNat 398944128330, Int.ofNat 439272282801, Int.ofNat 371890027481, Int.ofNat 188295347469, Int.ofNat 63698675379, Int.ofNat 23288542654, Int.ofNat 3008977499, Int.ofNat 860901163,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 70025384839908, Int.negSucc 143054883477317, Int.ofNat 151928824867306, Int.negSucc 166093732591072, Int.ofNat 184587119245053, Int.negSucc 205904659702992, Int.ofNat 227921726334987, Int.negSucc 247940705470031,
    Int.ofNat 262546688899834, Int.negSucc 268136943897798, Int.ofNat 260850780059444, Int.negSucc 237795485951473, Int.ofNat 197084208508685, Int.negSucc 139561391198589, Int.ofNat 68571237962767, Int.ofNat 8769904007029,
    Int.negSucc 82884613621163, Int.ofNat 142282376950607, Int.negSucc 176286278849309, Int.ofNat 177647372087119, Int.negSucc 144997889831805, Int.ofNat 85118046529436, Int.negSucc 11586547279877, Int.negSucc 56834508322069,
    Int.ofNat 102399109566767, Int.negSucc 113258358373614, Int.ofNat 88340449395674, Int.negSucc 38883122316597, Int.negSucc 16314898321648, Int.ofNat 56114506880394, Int.negSucc 67667193381749, Int.ofNat 49840296545212,
    Int.negSucc 14444315024178, Int.negSucc 19845456080574, Int.ofNat 37926234731316, Int.negSucc 33554803281399, Int.ofNat 13493742068860, Int.ofNat 8727701065070, Int.negSucc 21064315066461, Int.ofNat 18342220486091,
    Int.negSucc 5862896811461, Int.negSucc 6893389895072, Int.ofNat 12158913745971, Int.negSucc 8239685432490, Int.negSucc 90756375297, Int.ofNat 6059992944711, Int.negSucc 6202110810083, Int.ofNat 1905561559696,
    Int.ofNat 2783866758409, Int.negSucc 4046791080782, Int.ofNat 1413955877057, Int.ofNat 1306311603186, Int.negSucc 1992309182981, Int.ofNat 934770932199, Int.ofNat 539896751078, Int.negSucc 899633310198,
    Int.ofNat 332830820566, Int.negSucc 292660314456, Int.negSucc 322454261926, Int.ofNat 959330914225, Int.negSucc 26608123007, Int.negSucc 1081215692787, Int.negSucc 426317980677, Int.ofNat 152930617784,
    Int.ofNat 405406149773, Int.ofNat 488317457432, Int.ofNat 272510665861, Int.ofNat 108918114236, Int.ofNat 42298737082, Int.ofNat 6151562016, Int.ofNat 1852241898, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 136177484873070, Int.ofNat 272336304407650, Int.negSucc 272177868820103, Int.ofNat 271065796760191, Int.negSucc 267981743603822, Int.ofNat 261347195638475, Int.negSucc 249443844899391, Int.ofNat 230423319852124,
    Int.negSucc 202571953126820, Int.ofNat 164899375233326, Int.negSucc 117094691848678, Int.ofNat 60742577640874, Int.ofNat 1398795559988, Int.negSucc 63868162500032, Int.ofNat 120466501433102, Int.negSucc 163051256936921,
    Int.ofNat 184999166193792, Int.negSucc 180699370563644, Int.ofNat 149461709709036, Int.negSucc 95006854351289, Int.ofNat 27071327063357, Int.ofNat 40525978922076, Int.negSucc 92997687004097, Int.ofNat 117576164014948,
    Int.negSucc 109484587728281, Int.ofNat 71949340260834, Int.negSucc 18569733123283, Int.negSucc 33008545325709, Int.ofNat 65517084818216, Int.negSucc 69356831390059, Int.ofNat 46814573552130, Int.negSucc 9783665541590,
    Int.negSucc 23950174323538, Int.ofNat 40513862747151, Int.negSucc 35263291403440, Int.ofNat 14323090297106, Int.ofNat 8788089426437, Int.negSucc 22019078531628, Int.ofNat 20337780487034, Int.negSucc 7756433900264,
    Int.negSucc 6047696528795, Int.ofNat 12548916833761, Int.negSucc 9827401778530, Int.ofNat 1495113320951, Int.ofNat 5495966164836, Int.negSucc 6574389395130, Int.ofNat 3076715311127, Int.ofNat 1513122641112,
    Int.negSucc 3778680278939, Int.ofNat 2269649269913, Int.ofNat 114591858473, Int.negSucc 1403630029937, Int.ofNat 1539874753441, Int.negSucc 762796822880, Int.negSucc 486859807610, Int.ofNat 1374926469478,
    Int.negSucc 1056803972825, Int.negSucc 859200111759, Int.ofNat 1372158779260, Int.ofNat 273151525219, Int.negSucc 925510481530, Int.negSucc 557906152989, Int.negSucc 234957277560, Int.ofNat 273194236443,
    Int.ofNat 582317219338, Int.ofNat 364771027694, Int.ofNat 176488667462, Int.ofNat 72881916813, Int.ofNat 12041821562, Int.ofNat 3813439201, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 81934137342595, Int.negSucc 161308116123292, Int.ofNat 154170782372202, Int.negSucc 141567314917958, Int.ofNat 123781881268595, Int.negSucc 99866103066463, Int.ofNat 70299889319104, Int.negSucc 34743645547132,
    Int.negSucc 5359021182287, Int.ofNat 48832309496688, Int.negSucc 92523065391639, Int.ofNat 133161066524422, Int.negSucc 165990750814898, Int.ofNat 186440291169236, Int.negSucc 190158569842095, Int.ofNat 174230236543051,
    Int.negSucc 138610411308351, Int.ofNat 86039938553590, Int.negSucc 23839053631156, Int.negSucc 38626173058894, Int.ofNat 89356550825183, Int.negSucc 118601007564529, Int.ofNat 119674322677320, Int.negSucc 93088085466543,
    Int.ofNat 46380898068710, Int.ofNat 7000292359562, Int.negSucc 51033790364166, Int.ofNat 73206592552141, Int.negSucc 68058685320957, Int.ofNat 40300916999310, Int.negSucc 2780844902058, Int.negSucc 29040898033986,
    Int.ofNat 42885199244296, Int.negSucc 35823066235038, Int.ofNat 14465045907578, Int.ofNat 9053356341273, Int.negSucc 22691567971772, Int.ofNat 21836798340581, Int.negSucc 9971903666152, Int.negSucc 4546019737256,
    Int.ofNat 12490488370942, Int.negSucc 11384042206918, Int.ofNat 3958132344510, Int.ofNat 4059668955732, Int.negSucc 7053626550661, Int.ofNat 4870689953246, Int.negSucc 398124310539, Int.negSucc 3346420811552,
    Int.ofNat 3746132554812, Int.negSucc 1548982304332, Int.negSucc 1168847503982, Int.ofNat 2479835818258, Int.negSucc 1754158793060, Int.negSucc 350871119034, Int.ofNat 2032415518209, Int.negSucc 1405627338675,
    Int.negSucc 1027924156047, Int.ofNat 1278953416479, Int.ofNat 282105388303, Int.negSucc 405744209264, Int.negSucc 471165672454, Int.negSucc 703873530459, Int.ofNat 44265097491, Int.ofNat 613603055591,
    Int.ofNat 446478843036, Int.ofNat 270582115053, Int.ofNat 119000111983, Int.ofNat 22584080681, Int.ofNat 7517922998, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 29876484228860, Int.negSucc 62196247041649, Int.ofNat 69186365966876, Int.negSucc 80700982072882, Int.ofNat 95951594464377, Int.negSucc 114400390234156, Int.ofNat 134531184029711, Int.negSucc 155021649825645,
    Int.ofNat 173395784403083, Int.negSucc 187496850637740, Int.ofNat 194162442790682, Int.negSucc 191079955631917, Int.ofNat 175687600472509, Int.negSucc 147247329815585, Int.ofNat 106053649807750, Int.negSucc 55085424965478,
    Int.negSucc 717341676436, Int.ofNat 54264639220106, Int.negSucc 97379992089220, Int.ofNat 122685867370067, Int.negSucc 124830740864334, Int.ofNat 103264608265356, Int.negSucc 62272901925697, Int.ofNat 11550987457646,
    Int.ofNat 36198539266695, Int.negSucc 68838847090203, Int.ofNat 77768544989745, Int.negSucc 62541567727422, Int.ofNat 29641167473146, Int.ofNat 7815196851450, Int.negSucc 36077092173695, Int.ofNat 45989213090588,
    Int.negSucc 35680446767692, Int.ofNat 12970513684186, Int.ofNat 10843231891533, Int.negSucc 24772148334714, Int.ofNat 23788777628110, Int.negSucc 11795281878267, Int.negSucc 3681850687318, Int.ofNat 13439557267552,
    Int.negSucc 13466704371712, Int.ofNat 6205248378072, Int.ofNat 3030236612989, Int.negSucc 8163324068363, Int.ofNat 6905306443864, Int.negSucc 1740662984589, Int.negSucc 3358960081140, Int.ofNat 5068382756100,
    Int.negSucc 2819547530627, Int.negSucc 1238016843340, Int.ofNat 3180890726332, Int.negSucc 2051603250244, Int.negSucc 293426168014, Int.ofNat 1866133425358, Int.negSucc 1356107985602, Int.negSucc 530182585040,
    Int.ofNat 721257864120, Int.negSucc 131588812661, Int.ofNat 356670568767, Int.negSucc 158244268492, Int.negSucc 1135732031139, Int.negSucc 237711472318, Int.ofNat 536460401119, Int.ofNat 489811345935,
    Int.ofNat 391585715177, Int.ofNat 183815849877, Int.ofNat 40602902526, Int.ofNat 14200521219, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 95908188878603, Int.ofNat 192281309719312, Int.negSucc 193319396914864, Int.ofNat 194688512008053, Int.negSucc 195410230631118, Int.ofNat 194712419856278, Int.negSucc 191062114826670, Int.ofNat 183386030793404,
    Int.negSucc 169939159252918, Int.ofNat 149938698856803, Int.negSucc 122245349411810, Int.ofNat 87400599987706, Int.negSucc 46078502094991, Int.ofNat 1206859160728, Int.ofNat 43882886953800, Int.negSucc 83943070609596,
    Int.ofNat 113896222150693, Int.negSucc 128699553405687, Int.ofNat 125041135014963, Int.negSucc 102702173595116, Int.ofNat 64402266069064, Int.negSucc 17610118122428, Int.negSucc 28876158640326, Int.ofNat 64095565178131,
    Int.negSucc 80623915963958, Int.ofNat 74594324603611, Int.negSucc 49044486841582, Int.ofNat 12935479060576, Int.ofNat 22169318082973, Int.negSucc 44201092342837, Int.ofNat 47565790521162, Int.negSucc 32769129229051,
    Int.ofNat 7987769673447, Int.ofNat 15150416835971, Int.negSucc 27628135227021, Int.ofNat 25047145036311, Int.negSucc 11566106303423, Int.negSucc 4567961158443, Int.ofNat 14982602634958, Int.negSucc 15117413948886,
    Int.ofNat 7053633107899, Int.ofNat 2965755431541, Int.negSucc 9029883720146, Int.ofNat 8179527094865, Int.negSucc 2270992827499, Int.negSucc 3454137558315, Int.ofNat 5410265459516, Int.negSucc 3379411411501,
    Int.negSucc 894934298209, Int.ofNat 3101384864158, Int.negSucc 2033299355273, Int.ofNat 137418114978, Int.ofNat 1036820029697, Int.negSucc 1241156238478, Int.ofNat 531728953931, Int.negSucc 12736217055,
    Int.negSucc 857648675478, Int.ofNat 1112688026659, Int.ofNat 263501801856, Int.negSucc 1382412583739, Int.negSucc 485182122632, Int.ofNat 313364401556, Int.ofNat 462485283413, Int.ofNat 533053295755,
    Int.ofNat 267935944556, Int.ofNat 70012639522, Int.ofNat 25714457342, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 68158763486754, Int.negSucc 134801109703296, Int.ofNat 130531759322198, Int.negSucc 122954905340189, Int.ofNat 112082134432817, Int.negSucc 97290565011785, Int.ofNat 78544101717871, Int.negSucc 55591200335082,
    Int.ofNat 28781775628361, Int.ofNat 1136569530675, Int.negSucc 32913036757664, Int.ofNat 64263485623138, Int.negSucc 92856428486078, Int.ofNat 115037790575348, Int.negSucc 128203427448060, Int.ofNat 128872174137043,
    Int.negSucc 116280257533390, Int.ofNat 89874495111519, Int.negSucc 53090068179181, Int.ofNat 10280665548700, Int.ofNat 31094785675046, Int.negSucc 63715631742233, Int.ofNat 81042638466689, Int.negSucc 79249648086832,
    Int.ofNat 59679085543992, Int.negSucc 27308161662151, Int.negSucc 7989716960461, Int.ofNat 36424093966367, Int.negSucc 49711220212703, Int.ofNat 44889795083360, Int.negSucc 25753356062029, Int.ofNat 386361110014,
    Int.ofNat 20472892737701, Int.negSucc 29341389368221, Int.ofNat 24325723824158, Int.negSucc 9552829185835, Int.negSucc 6442849294775, Int.ofNat 15865073005662, Int.negSucc 15556737240475, Int.ofNat 7049809320374,
    Int.ofNat 3090363036714, Int.negSucc 8958385378546, Int.ofNat 8543692839503, Int.negSucc 2908780841804, Int.negSucc 2934080062439, Int.ofNat 5029841822381, Int.negSucc 3775176668792, Int.ofNat 282566148967,
    Int.ofNat 2357366596787, Int.negSucc 2385944419484, Int.ofNat 1147666300292, Int.ofNat 186093822003, Int.negSucc 1406056518909, Int.ofNat 1662926141254, Int.negSucc 565773190563, Int.negSucc 1548538378605,
    Int.ofNat 1590998835526, Int.ofNat 571513875110, Int.negSucc 1319010676085, Int.negSucc 587087193200, Int.negSucc 67140862814, Int.ofNat 337803979224, Int.ofNat 678864220533, Int.ofNat 367140265939,
    Int.ofNat 115840747234, Int.ofNat 44661952227, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r2_e0_p5 : List (List Int) := [
  [
    Int.ofNat 10180749989066, Int.negSucc 22156242504816, Int.ofNat 26792539333665, Int.negSucc 34839512416854, Int.ofNat 45323780280556, Int.negSucc 58525610132742, Int.ofNat 73074666108799, Int.negSucc 88750659747379,
    Int.ofNat 103619788643816, Int.negSucc 116819335902729, Int.ofNat 125946828690730, Int.negSucc 129721233850463, Int.ofNat 125949175821113, Int.negSucc 113794304589743, Int.ofNat 92627674278597, Int.negSucc 63405989787325,
    Int.ofNat 28465573977874, Int.ofNat 8629964240918, Int.negSucc 42684907201832, Int.ofNat 68848081024716, Int.negSucc 82095552427714, Int.ofNat 80161188428889, Int.negSucc 63021261381041, Int.ofNat 34495803423379,
    Int.negSucc 1349730752507, Int.negSucc 28468889730450, Int.ofNat 47018118956644, Int.negSucc 50250528851033, Int.ofNat 38113666581444, Int.negSucc 15827964842335, Int.negSucc 7996436381295, Int.ofNat 25242212449063,
    Int.negSucc 29918282792058, Int.ofNat 22199433892650, Int.negSucc 7059999197647, Int.negSucc 8356398529259, Int.ofNat 16469886132074, Int.negSucc 15532458937180, Int.ofNat 7306428644486, Int.ofNat 2875209346662,
    Int.negSucc 8784697322552, Int.ofNat 8935317711912, Int.negSucc 4188727255882, Int.negSucc 1936224342151, Int.ofNat 5002469006070, Int.negSucc 4656582534943, Int.ofNat 1758522057941, Int.ofNat 1661923059192,
    Int.negSucc 3299993436846, Int.ofNat 2402220216400, Int.negSucc 135779730436, Int.negSucc 1875857300880, Int.ofNat 2304566566979, Int.negSucc 756383608515, Int.negSucc 1795773248547, Int.ofNat 1639508826607,
    Int.ofNat 530517266795, Int.negSucc 904762254150, Int.negSucc 451554286345, Int.negSucc 574358009460, Int.ofNat 108549964924, Int.ofNat 801847267351, Int.ofNat 470112763257, Int.ofNat 183990019088,
    Int.ofNat 74436587045, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 61493254012801, Int.ofNat 123449885347744, Int.negSucc 124509327224071, Int.ofNat 126138163426748, Int.negSucc 127623144946877, Int.ofNat 128615680135233, Int.negSucc 128034541965171, Int.ofNat 125314294853462,
    Int.negSucc 119172230702185, Int.ofNat 109117467762927, Int.negSucc 94120715294554, Int.ofNat 74316896430943, Int.negSucc 49681799079394, Int.ofNat 21626067879780, Int.ofNat 8168033958824, Int.negSucc 36835950390035,
    Int.ofNat 61123035151185, Int.negSucc 77804583294383, Int.ofNat 83768044301424, Int.negSucc 77943905271158, Int.ofNat 60191509497603, Int.negSucc 33864826912788, Int.ofNat 3252586374649, Int.ofNat 24990015611717,
    Int.negSucc 44919096966175, Int.ofNat 52221746388148, Int.negSucc 45253149299463, Int.ofNat 27369373323591, Int.negSucc 3761934182520, Int.negSucc 17280414615305, Int.ofNat 29567096772434, Int.negSucc 29953956324600,
    Int.ofNat 19178681484898, Int.negSucc 3554127374710, Int.negSucc 10972525216030, Int.ofNat 18008414951137, Int.negSucc 15821569326045, Int.ofNat 7315260002570, Int.ofNat 3165078318327, Int.negSucc 9690156388388,
    Int.ofNat 9932519577574, Int.negSucc 5277671921369, Int.negSucc 1436707715723, Int.ofNat 5827521210707, Int.negSucc 5886337911131, Int.ofNat 2566431334237, Int.ofNat 1586615727778, Int.negSucc 4213289410966,
    Int.ofNat 3282192023849, Int.ofNat 22692691456, Int.negSucc 2303127825184, Int.ofNat 2258442395987, Int.negSucc 711917488528, Int.negSucc 1391340186056, Int.ofNat 1320913050533, Int.ofNat 23493816286,
    Int.negSucc 221330118710, Int.negSucc 57444530397, Int.negSucc 1129476425185, Int.negSucc 199627747031, Int.ofNat 865298397984, Int.ofNat 557063210132, Int.ofNat 280634026437, Int.ofNat 119098539272,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 47172357648656, Int.negSucc 93555109025875, Int.ofNat 90963702254276, Int.negSucc 86619896993485, Int.ofNat 80103532369431, Int.negSucc 71430680773137, Int.ofNat 60080790324308, Int.negSucc 46302318948636,
    Int.ofNat 29705656491724, Int.negSucc 11142655362741, Int.negSucc 9325294362872, Int.ofNat 29909538898246, Int.negSucc 49880833417303, Int.ofNat 66552374063291, Int.negSucc 78762393559572, Int.ofNat 83754677296484,
    Int.negSucc 80892742136767, Int.ofNat 69027961370438, Int.negSucc 49395517930020, Int.ofNat 24060566288265, Int.ofNat 3434347740443, Int.negSucc 28143779274070, Int.ofNat 46175762111652, Int.negSucc 53136077918729,
    Int.ofNat 48586354241440, Int.negSucc 33106160154397, Int.ofNat 11462951510487, Int.ofNat 10484095209476, Int.negSucc 26864587202113, Int.ofNat 32601737427407, Int.negSucc 27668617129954, Int.ofNat 13928805622508,
    Int.ofNat 2317317591846, Int.negSucc 14947756017738, Int.ofNat 19824994349339, Int.negSucc 15517480516561, Int.ofNat 5599193281435, Int.ofNat 4910985391527, Int.negSucc 11318766528801, Int.ofNat 10812062752190,
    Int.negSucc 5085139516923, Int.negSucc 2020144860346, Int.ofNat 6801863095506, Int.negSucc 6682475557244, Int.ofNat 2430641756340, Int.ofNat 1970163994471, Int.negSucc 4436456276177, Int.ofNat 3475482877385,
    Int.ofNat 83156915943, Int.negSucc 2275378100855, Int.ofNat 1856143683366, Int.negSucc 771650193712, Int.negSucc 497868510394, Int.ofNat 891573847758, Int.negSucc 851666284678, Int.ofNat 539315122445,
    Int.ofNat 510239386921, Int.negSucc 1616907979247, Int.negSucc 521880426138, Int.ofNat 828430143909, Int.ofNat 600327804067, Int.ofNat 411195340214, Int.ofNat 183005072540, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5115964584495, Int.negSucc 11447576920576, Int.ofNat 14192130131763, Int.negSucc 19261456650146, Int.ofNat 25656344417839, Int.negSucc 33966006958784, Int.ofNat 43036691683107, Int.negSucc 53082375128385,
    Int.ofNat 62740957771415, Int.negSucc 71700353937325, Int.ofNat 78473557753359, Int.negSucc 82253106384509, Int.ofNat 81815607663223, Int.negSucc 76252438818543, Int.ofNat 65359409528041, Int.negSucc 48890280215508,
    Int.ofNat 28481719953708, Int.negSucc 5250756488626, Int.negSucc 17253059837301, Int.ofNat 36771126921981, Int.negSucc 49419576912837, Int.ofNat 53503183316070, Int.negSucc 47784216242591, Int.ofNat 33351815560252,
    Int.negSucc 13582028004976, Int.negSucc 7527719618402, Int.ofNat 24159174226089, Int.negSucc 32936938142996, Int.ofNat 31397287380149, Int.negSucc 20931222012600, Int.ofNat 5576686321677, Int.ofNat 9548437003117,
    Int.negSucc 18860012415724, Int.ofNat 19859178673102, Int.negSucc 13210355834060, Int.ofNat 2150319500711, Int.ofNat 7568507860846, Int.negSucc 12263491517090, Int.ofNat 10567370093461, Int.negSucc 3813071027746,
    Int.negSucc 3149176944513, Int.ofNat 7052717982658, Int.negSucc 6624262226243, Int.ofNat 2063360207185, Int.ofNat 2176850830984, Int.negSucc 3979583413885, Int.ofNat 3293330630533, Int.negSucc 448840312051,
    Int.negSucc 1722786203263, Int.ofNat 1696732580913, Int.negSucc 1213245475219, Int.ofNat 417488016946, Int.ofNat 658350867720, Int.negSucc 1792129391985, Int.ofNat 1144328955280, Int.ofNat 1066818740612,
    Int.negSucc 1914536653837, Int.negSucc 761211160046, Int.ofNat 655715415130, Int.ofNat 567854384779, Int.ofNat 578962920970, Int.ofNat 270150345178, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 38303836462428, Int.ofNat 76969660839901, Int.negSucc 77471262488108, Int.ofNat 78499210852971, Int.negSucc 79236544131736, Int.ofNat 79911577485230, Int.negSucc 79466670766955, Int.ofNat 78038239711722,
    Int.negSucc 74413139553339, Int.ofNat 68782434578301, Int.negSucc 60037681708345, Int.ofNat 48686186695727, Int.negSucc 34179438937476, Int.ofNat 17644982009229, Int.ofNat 419760235097, Int.negSucc 18188501740418,
    Int.ofNat 34020053749143, Int.negSucc 45934342984012, Int.ofNat 51920012414130, Int.negSucc 51144058475115, Int.ofNat 42837049815089, Int.negSucc 28637796231006, Int.ofNat 10333272652217, Int.ofNat 8229537775183,
    Int.negSucc 23478753033227, Int.ofNat 32185441300068, Int.negSucc 32211108367498, Int.ofNat 24384773030212, Int.negSucc 10771135883619, Int.negSucc 4060271506824, Int.ofNat 15505619743824, Int.negSucc 20599117410107,
    Int.ofNat 17535186687134, Int.negSucc 9076224591296, Int.negSucc 1541542916070, Int.ofNat 9798105185061, Int.negSucc 12142011198558, Int.ofNat 9309023019710, Int.negSucc 2569409006085, Int.negSucc 3986801125987,
    Int.ofNat 6795912113759, Int.negSucc 6192891966484, Int.ofNat 2211148541891, Int.ofNat 1919566832608, Int.negSucc 3612803751839, Int.ofNat 3351158561414, Int.negSucc 1424241381536, Int.negSucc 1042264089827,
    Int.ofNat 2142716542693, Int.negSucc 2008351674021, Int.ofNat 873583000968, Int.ofNat 791573580331, Int.negSucc 2426424949195, Int.ofNat 1422123942498, Int.ofNat 1386975404953, Int.negSucc 1935863515799,
    Int.negSucc 811526627922, Int.ofNat 328510908281, Int.ofNat 429785440818, Int.ofNat 783548481511, Int.ofNat 383236536183, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 27489989386317, Int.negSucc 54505436696241, Int.ofNat 52950495847238, Int.negSucc 50360789145974, Int.ofNat 46487767291222, Int.negSucc 41384487905865, Int.ofNat 34719542285853, Int.negSucc 26710350885647,
    Int.ofNat 17051461194045, Int.negSucc 6329354737662, Int.negSucc 5568730650920, Int.ofNat 17514520445593, Int.negSucc 29287967910089, Int.ofNat 39255233319224, Int.negSucc 46915323367109, Int.ofNat 50596248555398,
    Int.negSucc 49912504646741, Int.ofNat 44101982495355, Int.negSucc 33541817617792, Int.ofNat 19358539362762, Int.negSucc 3045870510650, Int.negSucc 12383029449801, Int.ofNat 24997936150219, Int.negSucc 31711593606058,
    Int.ofNat 31861211816202, Int.negSucc 25132340926366, Int.ofNat 13286416789597, Int.ofNat 154958637937, Int.negSucc 12402839891560, Int.ofNat 19109709638154, Int.negSucc 19734296785022, Int.ofNat 13914720212444,
    Int.negSucc 4340965042703, Int.negSucc 4835602926501, Int.ofNat 11261262451809, Int.negSucc 11859803273077, Int.ofNat 7882246780049, Int.negSucc 1615061241730, Int.negSucc 4587103903042, Int.ofNat 7020266563202,
    Int.negSucc 6103002309830, Int.ofNat 2633564050583, Int.ofNat 1669014693784, Int.negSucc 4037079969047, Int.ofNat 3916159878056, Int.negSucc 2129967797614, Int.negSucc 793075764734, Int.ofNat 3001591752414,
    Int.negSucc 2810676658850, Int.ofNat 700924545920, Int.ofNat 1214682502363, Int.negSucc 2516192842467, Int.ofNat 1347884905028, Int.ofNat 1300227977693, Int.negSucc 1669009290914, Int.negSucc 592638022276,
    Int.negSucc 144206473708, Int.ofNat 167223110144, Int.ofNat 1019522715036, Int.ofNat 522595276614, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4888953526733, Int.negSucc 10463045172537, Int.ofNat 11982590733550, Int.negSucc 14798998068785, Int.ofNat 18342438552917, Int.negSucc 22916700679968, Int.ofNat 27926608408493, Int.negSucc 33395197107817,
    Int.ofNat 38717132282807, Int.negSucc 43520135458445, Int.ofNat 47272566643843, Int.negSucc 49188756022955, Int.ofNat 49032552524804, Int.negSucc 45792904482556, Int.ofNat 39897843103760, Int.negSucc 30545545028599,
    Int.ofNat 19176315084812, Int.negSucc 5713562795869, Int.negSucc 7469904817418, Int.ofNat 19544643566720, Int.negSucc 28153801031158, Int.ofNat 32122354077556, Int.negSucc 30804270146122, Int.ofNat 23805711122413,
    Int.negSucc 13390764736245, Int.ofNat 592788584132, Int.ofNat 10499612313385, Int.negSucc 18328864140589, Int.ofNat 20485478206566, Int.negSucc 16768324713412, Int.ofNat 9145273269729, Int.ofNat 691523209888,
    Int.negSucc 8453562972842, Int.ofNat 12509559790422, Int.negSucc 11646015188974, Int.ofNat 6343803471766, Int.ofNat 50572113680, Int.negSucc 5716927178511, Int.ofNat 7993081852574, Int.negSucc 6282254577421,
    Int.ofNat 2333481936031, Int.ofNat 2137675345490, Int.negSucc 5082459248184, Int.ofNat 4599977470378, Int.negSucc 1959258157444, Int.negSucc 1221049446977, Int.ofNat 3686829476729, Int.negSucc 3203982332749,
    Int.ofNat 160347464549, Int.ofNat 1652635526720, Int.negSucc 2106157255189, Int.ofNat 1063038139070, Int.ofNat 781522230815, Int.negSucc 1194779045764, Int.negSucc 86080732286, Int.negSucc 719945986042,
    Int.negSucc 218969087930, Int.ofNat 1275654912444, Int.ofNat 685180473782, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23447106293968, Int.ofNat 47250153562614, Int.negSucc 47216004330351, Int.ofNat 47788350124314, Int.negSucc 47734907433641, Int.ofNat 47974606854492, Int.negSucc 47144954092814, Int.ofNat 46117236512926,
    Int.negSucc 43467344638119, Int.ofNat 40063990164660, Int.negSucc 34608444849985, Int.ofNat 28032453800798, Int.negSucc 19483593635827, Int.ofNat 10005813434242, Int.ofNat 437348387634, Int.negSucc 10765894369375,
    Int.ofNat 20015950161113, Int.negSucc 27416568641675, Int.ofNat 31316110791959, Int.negSucc 31873396854419, Int.ofNat 27671148648421, Int.negSucc 20316730011936, Int.ofNat 9710977050058, Int.ofNat 1426097549647,
    Int.negSucc 11623453205479, Int.ofNat 18682581396050, Int.negSucc 20834938400231, Int.ofNat 18387425549798, Int.negSucc 11253939800074, Int.ofNat 2315220246683, Int.ofNat 6360493611202, Int.negSucc 12209427076546,
    Int.ofNat 13223831528882, Int.negSucc 10165243199117, Int.ofNat 3752341718061, Int.ofNat 3053438830712, Int.negSucc 7534939065072, Int.ofNat 8671605920599, Int.negSucc 5850014875693, Int.ofNat 784932169092,
    Int.ofNat 3427472763439, Int.negSucc 5857502956491, Int.ofNat 4729762079239, Int.negSucc 1004354807450, Int.negSucc 2048188661172, Int.ofNat 3734679111296, Int.negSucc 3021738480175, Int.negSucc 251989875164,
    Int.ofNat 1818185800738, Int.negSucc 1519448751438, Int.ofNat 809137912348, Int.negSucc 11542860823, Int.negSucc 671502498061, Int.ofNat 643155798272, Int.negSucc 1325007786854, Int.negSucc 702272438546,
    Int.ofNat 1535149058716, Int.ofNat 863923206074, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 14397767902101, Int.negSucc 28453873463494, Int.ofNat 27506868226356, Int.negSucc 25852869701198, Int.ofNat 23476039664106, Int.negSucc 20354714668211, Int.ofNat 16343418845770, Int.negSucc 11637237625034,
    Int.ofNat 5963681803093, Int.ofNat 111156981128, Int.negSucc 6947886243930, Int.ofNat 13492603614825, Int.negSucc 20143939939182, Int.ofNat 25390614877742, Int.negSucc 29662742875668, Int.ofNat 31303539514467,
    Int.negSucc 30864212510389, Int.ofNat 27177212734114, Int.negSucc 21067192554678, Int.ofNat 12580079125577, Int.negSucc 2834971118889, Int.negSucc 6675342831488, Int.ofNat 14910270316518, Int.negSucc 19786106503782,
    Int.ofNat 21082638218967, Int.negSucc 17905506622873, Int.ofNat 11327050071190, Int.negSucc 2885334830203, Int.negSucc 5707764039438, Int.ofNat 11584219215424, Int.negSucc 13999180958713, Int.ofNat 11896076599940,
    Int.negSucc 6332969786908, Int.negSucc 290856320154, Int.ofNat 6364014459253, Int.negSucc 9010668602621, Int.ofNat 7882734099137, Int.negSucc 4157937601912, Int.negSucc 1375588043806, Int.ofNat 4841218545764,
    Int.negSucc 5695494124663, Int.ofNat 4013926105461, Int.ofNat 41429241929, Int.negSucc 2730365980903, Int.ofNat 3221622582212, Int.negSucc 2478061861984, Int.negSucc 184335877608, Int.ofNat 1616081740271,
    Int.negSucc 1182894628060, Int.ofNat 803069823448, Int.negSucc 783660659068, Int.negSucc 287203270601, Int.ofNat 1451366601581, Int.negSucc 1866204738072, Int.negSucc 1230324230416, Int.ofNat 1777098477200,
    Int.ofNat 1047736654174, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6107660232440, Int.negSucc 12706149611902, Int.ofNat 13362831272180, Int.negSucc 14951159010448, Int.ofNat 16625843006315, Int.negSucc 19059492441365, Int.ofNat 21391125370514, Int.negSucc 24131734423447,
    Int.ofNat 26438856301814, Int.negSucc 28584796058253, Int.ofNat 29836029269133, Int.negSucc 30181949038440, Int.ofNat 29174323413272, Int.negSucc 26566783680568, Int.ofNat 22443273526569, Int.negSucc 16498734280526,
    Int.ofNat 9548913458625, Int.negSucc 1491969651144, Int.negSucc 6212915059921, Int.ofNat 13286461889399, Int.negSucc 18243131320949, Int.ofNat 20545201983316, Int.negSucc 19742533963016, Int.ofNat 15498881935202,
    Int.negSucc 9182370698228, Int.ofNat 1110791075072, Int.ofNat 6122671877088, Int.negSucc 11647953975908, Int.ofNat 13856684742091, Int.negSucc 12106823410625, Int.ofNat 7743189005401, Int.negSucc 1112112994608,
    Int.negSucc 4619488367142, Int.ofNat 8285587964918, Int.negSucc 8940377002776, Int.ofNat 5699406514533, Int.negSucc 1583225906929, Int.negSucc 3053634258509, Int.ofNat 5575803932972, Int.negSucc 4823437532601,
    Int.ofNat 2804215190340, Int.ofNat 583674417436, Int.negSucc 2947114443636, Int.ofNat 2699098867434, Int.negSucc 1993649807888, Int.ofNat 287796943960, Int.ofNat 1223910855322, Int.negSucc 1376157391804,
    Int.ofNat 1116830138495, Int.negSucc 1217918525418, Int.negSucc 194552896576, Int.ofNat 2150598095769, Int.negSucc 2250095591665, Int.negSucc 1731910850030, Int.ofNat 1979090501176, Int.ofNat 1222359429870,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 14071535441951, Int.ofNat 28310593917188, Int.negSucc 28073613925867, Int.ofNat 28120520860604, Int.negSucc 27635557024706, Int.ofNat 27285572577260, Int.negSucc 26174440296692, Int.ofNat 24974434105516,
    Int.negSucc 22752336043165, Int.ofNat 20206048776906, Int.negSucc 16485326085612, Int.ofNat 12316114047714, Int.negSucc 7138123884058, Int.ofNat 1660424888701, Int.ofNat 4139183980263, Int.negSucc 9709425656319,
    Int.ofNat 14377878741631, Int.negSucc 18019826727528, Int.ofNat 19398294265313, Int.negSucc 19137485174525, Int.ofNat 15975917486164, Int.negSucc 11391740761936, Int.ofNat 4885513374888, Int.ofNat 1711085399988,
    Int.negSucc 7650792146774, Int.ofNat 11935863130919, Int.negSucc 13014759371265, Int.ofNat 11819095808485, Int.negSucc 7349618281294, Int.ofNat 2027939354099, Int.ofNat 3431217576191, Int.negSucc 7518074370783,
    Int.ofNat 8294700131987, Int.negSucc 7204904823951, Int.ofNat 3199667009643, Int.ofNat 893003081181, Int.negSucc 3890470215083, Int.ofNat 5481095854946, Int.negSucc 3999560135730, Int.ofNat 1690228685103,
    Int.ofNat 714584768626, Int.negSucc 2864594767710, Int.ofNat 2689484203870, Int.negSucc 1849114567865, Int.ofNat 696474579281, Int.ofNat 986553317548, Int.negSucc 2055484506198, Int.ofNat 1627774850260,
    Int.negSucc 1112780981888, Int.negSucc 453667651774, Int.ofNat 2563690062636, Int.negSucc 2404851158644, Int.negSucc 2130396386758, Int.ofNat 2120556920385, Int.ofNat 1372036094752, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5505483442065, Int.negSucc 10847793382433, Int.ofNat 10216224916422, Int.negSucc 9269394506331, Int.ofNat 7791847911490, Int.negSucc 6049678364797, Int.ofNat 3686371646496, Int.negSucc 1197920206524,
    Int.negSucc 1961952130648, Int.ofNat 4951624397803, Int.negSucc 8531532312963, Int.ofNat 11444125183028, Int.negSucc 14657510136165, Int.ofNat 16552045271443, Int.negSucc 18258368086085, Int.ofNat 18063840861492,
    Int.negSucc 17162287319726, Int.ofNat 14262329976238, Int.negSucc 10435950038286, Int.ofNat 5425521122870, Int.ofNat 118604551495, Int.negSucc 5099444681199, Int.ofNat 9646803521736, Int.negSucc 11757603224871,
    Int.ofNat 12502530625482, Int.negSucc 10287390072074, Int.ofNat 6680831477575, Int.negSucc 1902206351316, Int.negSucc 3121986446056, Int.ofNat 6289967946240, Int.negSucc 8323896196178, Int.ofNat 7161041087841,
    Int.negSucc 4651492881483, Int.ofNat 1040565445988, Int.ofNat 2719752609871, Int.negSucc 4445800765282, Int.ofNat 5019055472733, Int.negSucc 3555644840711, Int.ofNat 876492266517, Int.ofNat 1081017212056,
    Int.negSucc 2924729265241, Int.ofNat 3185513553207, Int.negSucc 1944458362910, Int.ofNat 518377958160, Int.ofNat 1187783872983, Int.negSucc 2863640491692, Int.ofNat 2069678832858, Int.negSucc 474275920257,
    Int.negSucc 1006577299703, Int.ofNat 2580729920974, Int.negSucc 2298334838947, Int.negSucc 2360468884490, Int.ofNat 2186193985755, Int.ofNat 1481798982333, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5479409524834, Int.negSucc 11470953689457, Int.ofNat 11454573322261, Int.negSucc 12428849010027, Int.ofNat 12826631439094, Int.negSucc 14102250720716, Int.ofNat 14704586613116, Int.negSucc 15963626966932,
    Int.ofNat 16414152179690, Int.negSucc 17167558519181, Int.ofNat 16982559406618, Int.negSucc 16631590985607, Int.ofNat 15317299315872, Int.negSucc 13355060066701, Int.ofNat 10661589448381, Int.negSucc 7025851254491,
    Int.ofNat 3283565862332, Int.ofNat 1271161838932, Int.negSucc 4949744327319, Int.ofNat 8783475407283, Int.negSucc 10773655666022, Int.ofNat 11968931854961, Int.negSucc 11057722397890, Int.ofNat 8716215726728,
    Int.negSucc 5274643772106, Int.ofNat 711534290416, Int.ofNat 2977386977486, Int.negSucc 6524971024266, Int.ofNat 7708567092853, Int.negSucc 7480519243784, Int.ofNat 5416340472570, Int.negSucc 1943627885550,
    Int.negSucc 1139527403094, Int.ofNat 4090061408784, Int.negSucc 5180861298139, Int.ofNat 4528125356918, Int.negSucc 2962066761631, Int.ofNat 16655279447, Int.ofNat 2156434041820, Int.negSucc 3359621427194,
    Int.ofNat 3599715738006, Int.negSucc 1862917824257, Int.negSucc 430612856617, Int.ofNat 1848330170748, Int.negSucc 3323987124478, Int.ofNat 2160491702646, Int.ofNat 482808664469, Int.negSucc 1694805476648,
    Int.ofNat 2195410230152, Int.negSucc 1946689789167, Int.negSucc 2383534589408, Int.ofNat 2168671956207, Int.ofNat 1539908746346, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7707130984630, Int.ofNat 15471632286116, Int.negSucc 15236216424263, Int.ofNat 15113385346157, Int.negSucc 14596461449759, Int.ofNat 14189707127870, Int.negSucc 13203494119276, Int.ofNat 12338824604666,
    Int.negSucc 10669833110109, Int.ofNat 9174851017381, Int.negSucc 6696285951115, Int.ofNat 4522950582746, Int.negSucc 1358588075873, Int.negSucc 1262894424923, Int.ofNat 4579072627907, Int.negSucc 7035147656513,
    Int.ofNat 9536159915121, Int.negSucc 10913868941959, Int.ofNat 11484987246247, Int.negSucc 10965943220107, Int.ofNat 8997222779851, Int.negSucc 6490859597001, Int.ofNat 2621771931791, Int.ofNat 771593507253,
    Int.negSucc 4487678519379, Int.ofNat 6787845661749, Int.negSucc 7937299318878, Int.ofNat 7575625293763, Int.negSucc 5360005418655, Int.ofNat 2640374875810, Int.ofNat 924610876323, Int.negSucc 3698593515955,
    Int.ofNat 5212789356947, Int.negSucc 5576474176735, Int.ofNat 3714959702582, Int.negSucc 1436315795932, Int.negSucc 1314906810646, Int.ofNat 3642643904305, Int.negSucc 3887648300865, Int.ofNat 3218889204096,
    Int.negSucc 1196107534291, Int.negSucc 1830648034112, Int.ofNat 2683718792410, Int.negSucc 3103176650265, Int.ofNat 1741055547150, Int.ofNat 1425863896720, Int.negSucc 2313451771090, Int.ofNat 1506923052459,
    Int.negSucc 1410593022200, Int.negSucc 2197104113038, Int.ofNat 2069974457728, Int.ofNat 1539908746346, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1637254097488, Int.negSucc 2892452025961, Int.ofNat 2808016609505, Int.negSucc 1971051335297, Int.ofNat 1409413042187, Int.negSucc 142446269138, Int.negSucc 885188422776, Int.ofNat 2500419420491,
    Int.negSucc 3909852200609, Int.ofNat 5671472101125, Int.negSucc 7239514881025, Int.ofNat 8772076399678, Int.negSucc 10092668873588, Int.ofNat 10859300765219, Int.negSucc 11383853057267, Int.ofNat 10833371304916,
    Int.negSucc 10058836475605, Int.ofNat 7937822887044, Int.negSucc 5742016002635, Int.ofNat 2471847147142, Int.ofNat 553365829585, Int.negSucc 3723546044500, Int.ofNat 6252943059774, Int.negSucc 7681385981405,
    Int.ofNat 8242184668210, Int.negSucc 6980739641158, Int.ofNat 5036991969321, Int.negSucc 1911541317651, Int.negSucc 1311859711865, Int.ofNat 3840305629902, Int.negSucc 5829594396113, Int.ofNat 5600276921302,
    Int.negSucc 4556540943745, Int.ofNat 2010409213843, Int.ofNat 1056573194979, Int.negSucc 3008624479645, Int.ofNat 4599085795688, Int.negSucc 3881214533021, Int.ofNat 1787078139466, Int.ofNat 116623706417,
    Int.negSucc 3037484170779, Int.ofNat 3249923356138, Int.negSucc 2188382810199, Int.ofNat 854398665106, Int.ofNat 2042932739173, Int.negSucc 2680052906848, Int.ofNat 686744448110, Int.negSucc 780322485752,
    Int.negSucc 1835231690588, Int.ofNat 1901031145224, Int.ofNat 1481798982333, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8289655836625, Int.negSucc 16764534906201, Int.ofNat 16673812567545, Int.negSucc 16949149557261, Int.ofNat 16836341402973, Int.negSucc 17074396428501, Int.ofNat 16708292813153, Int.negSucc 16663853952204,
    Int.ofNat 15725583546692, Int.negSucc 15069512708472, Int.ofNat 13230662966807, Int.negSucc 11644981835411, Int.ofNat 8725289997310, Int.negSucc 6081349336089, Int.ofNat 2276906724727, Int.ofNat 1132561907879,
    Int.negSucc 5045958405202, Int.ofNat 8345677946284, Int.negSucc 11038555268280, Int.ofNat 12897578799757, Int.negSucc 12974018179126, Int.ofNat 12204009943387, Int.negSucc 9162538955240, Int.ofNat 5673070762855,
    Int.negSucc 827631067488, Int.negSucc 3693704447308, Int.ofNat 7349164864931, Int.negSucc 9964563756752, Int.ofNat 9659601319300, Int.negSucc 8251634014865, Int.ofNat 4174927030959, Int.ofNat 226379679383,
    Int.negSucc 4211865108770, Int.ofNat 7451920910547, Int.negSucc 7257989075588, Int.ofNat 5804687371311, Int.negSucc 2088392535686, Int.negSucc 2406741459079, Int.ofNat 4485402298159, Int.negSucc 6057806617419,
    Int.ofNat 3967360988904, Int.negSucc 393670955721, Int.negSucc 1812118394354, Int.ofNat 4244871704643, Int.negSucc 3399658578428, Int.ofNat 69693825566, Int.ofNat 405985591829, Int.negSucc 2407637713594,
    Int.ofNat 1679737171412, Int.ofNat 1372036094752, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r2_e0_M : List (List Int) := c2_LHA_3_r2_e0_p0 ++ c2_LHA_3_r2_e0_p1 ++ c2_LHA_3_r2_e0_p2 ++ c2_LHA_3_r2_e0_p3 ++ c2_LHA_3_r2_e0_p4 ++ c2_LHA_3_r2_e0_p5 ++ c2_LHA_3_r2_e0_p6
private def c2_LHA_3_r2_e0 : List (List Int) × Nat := (c2_LHA_3_r2_e0_M, 48903113858284365)
private def c2_LHA_3_r2 : List (List (List Int) × Nat) := [c2_LHA_3_r2_e0]

private def c2_LHA_3_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 133385821964920542, Int.ofNat 242609036270372838, Int.negSucc 178706149734526727, Int.ofNat 96902540008189139, Int.negSucc 22623513857407486, Int.negSucc 25538201051061828, Int.ofNat 41957134977953567, Int.negSucc 33495767953635053,
    Int.ofNat 13732588458653112, Int.ofNat 4355733292267999, Int.negSucc 13484099594178335, Int.ofNat 13116666064080741, Int.negSucc 7160078066704442, Int.ofNat 455225678534385, Int.ofNat 3833006393363433, Int.negSucc 4985012253269837,
    Int.ofNat 3992387971319531, Int.negSucc 2308805634666446, Int.ofNat 945267552552233, Int.negSucc 221281847485520, Int.negSucc 10509387620172, Int.ofNat 21786910784646, Int.ofNat 3947703593714, Int.negSucc 8378873658213,
    Int.ofNat 330421765971, Int.ofNat 3756069460537, Int.negSucc 1731983764335, Int.negSucc 617715519411, Int.ofNat 218933335994, Int.ofNat 1243338997218, Int.negSucc 1079599961538, Int.negSucc 721584973900,
    Int.ofNat 2226080095674, Int.negSucc 1792777591593, Int.negSucc 140676838335, Int.ofNat 1808157124265, Int.negSucc 1883534079546, Int.ofNat 487272876362, Int.ofNat 990844533596, Int.negSucc 1430206897178,
    Int.ofNat 677098572159, Int.ofNat 405971286269, Int.negSucc 874327736913, Int.ofNat 576126332487, Int.ofNat 116863733357, Int.negSucc 489661148795, Int.ofNat 381867451691, Int.negSucc 19457549130,
    Int.negSucc 291758195119, Int.ofNat 255690936427, Int.negSucc 27116900731, Int.negSucc 175907390847, Int.ofNat 221221691221, Int.ofNat 22557651083, Int.negSucc 190728597850, Int.ofNat 111822625137,
    Int.ofNat 85426719817, Int.negSucc 190305841544, Int.negSucc 18411374458, Int.ofNat 220963835121, Int.ofNat 34140465918, Int.negSucc 183311849125, Int.negSucc 65027853570, Int.ofNat 135719053161,
    Int.ofNat 117457825404, Int.negSucc 54838259304, Int.negSucc 135089034660, Int.negSucc 26581582700, Int.ofNat 123401488586, Int.ofNat 152143304643, Int.ofNat 71544271448, Int.negSucc 27268485332,
    Int.negSucc 85596042943, Int.negSucc 89942369968, Int.negSucc 66350466232, Int.negSucc 39471874028, Int.negSucc 19325378146, Int.negSucc 8355180147, Int.negSucc 3075458519, Int.negSucc 1035321271
],
  [
    Int.ofNat 194163098871638634, Int.negSucc 348585918866899403, Int.ofNat 244187686476506649, Int.negSucc 112657493734145926, Int.negSucc 2853627656746553, Int.ofNat 71790322525846201, Int.negSucc 86581218950971156, Int.ofNat 61183916373383853,
    Int.negSucc 20377494658903278, Int.negSucc 13319317235464918, Int.ofNat 28351461090143945, Int.negSucc 25407659274641388, Int.ofNat 12744304690010199, Int.ofNat 366652099404691, Int.negSucc 8260170653028676, Int.ofNat 9993221731132936,
    Int.negSucc 7736248670615174, Int.ofNat 4347950606140607, Int.negSucc 1714801593515662, Int.ofNat 365487634192735, Int.ofNat 40244139474739, Int.negSucc 43109817468045, Int.negSucc 9755131492138, Int.ofNat 16536589221091,
    Int.negSucc 164256368271, Int.negSucc 7186993887088, Int.ofNat 2689851093426, Int.ofNat 1856059260010, Int.negSucc 589919488782, Int.negSucc 2525901944397, Int.ofNat 2419251334593, Int.ofNat 1125953521691,
    Int.negSucc 3961584282474, Int.ofNat 3193814427932, Int.ofNat 370787162524, Int.negSucc 3309947967578, Int.ofNat 3130864111360, Int.negSucc 509473933530, Int.negSucc 2092135190490, Int.ofNat 2427391585418,
    Int.negSucc 733181033749, Int.negSucc 1148182113210, Int.ofNat 1642358606452, Int.negSucc 536394049608, Int.negSucc 674838745390, Int.ofNat 987689106850, Int.negSucc 280874822159, Int.negSucc 515676412138,
    Int.ofNat 512022070528, Int.negSucc 24753851748, Int.negSucc 375256443304, Int.ofNat 234348562104, Int.ofNat 227524228777, Int.negSucc 181467392917, Int.negSucc 80675814936, Int.ofNat 167024985817,
    Int.ofNat 4572223730, Int.negSucc 237066027410, Int.negSucc 10819720556, Int.ofNat 333732615740, Int.ofNat 111636484622, Int.negSucc 324655651153, Int.negSucc 180369863485, Int.ofNat 277221066475,
    Int.ofNat 262257254337, Int.negSucc 132053504699, Int.negSucc 273046087628, Int.negSucc 37555196779, Int.ofNat 239528192205, Int.ofNat 303493332405, Int.ofNat 146578218997, Int.negSucc 59733548885,
    Int.negSucc 169998361171, Int.negSucc 179554653005, Int.negSucc 133203762062, Int.negSucc 77865020484, Int.negSucc 38923266980, Int.negSucc 16368042337, Int.negSucc 6203459555, Int.negSucc 2017090514
],
  [
    Int.negSucc 19355392403533598, Int.ofNat 20810061616575721, Int.ofNat 24222621925883722, Int.negSucc 74944219990536681, Int.ofNat 108197250944806575, Int.negSucc 110399698153957920, Int.ofNat 83031323539277427, Int.negSucc 40012029961164867,
    Int.negSucc 623506796381732, Int.ofNat 25588276318286813, Int.negSucc 31138054150554512, Int.ofNat 22245845232232822, Int.negSucc 7914197506810146, Int.negSucc 4012250151101498, Int.ofNat 9818413867231506, Int.negSucc 9921419119278687,
    Int.ofNat 6944591224689598, Int.negSucc 3550720975701503, Int.ofNat 1216092131867934, Int.negSucc 157213939901270, Int.negSucc 86185396233440, Int.ofNat 37435120409220, Int.ofNat 16060151835791, Int.negSucc 15609211929329,
    Int.negSucc 2327366986966, Int.ofNat 7905459960436, Int.negSucc 2431903057360, Int.negSucc 1622889385678, Int.negSucc 8063022370, Int.ofNat 2783761037257, Int.negSucc 1784747960597, Int.negSucc 2068106442915,
    Int.ofNat 4648351036595, Int.negSucc 3179547402641, Int.negSucc 875747624399, Int.ofNat 3873624773676, Int.negSucc 3538103810095, Int.ofNat 536849649213, Int.ofNat 2237180924691, Int.negSucc 2774634301116,
    Int.ofNat 1083609550215, Int.ofNat 1003501887138, Int.negSucc 1727625330142, Int.ofNat 998374115109, Int.ofNat 351448859339, Int.negSucc 973590732927, Int.ofNat 677927550397, Int.ofNat 23490116187,
    Int.negSucc 574525803787, Int.ofNat 464364737825, Int.negSucc 26605771817, Int.negSucc 337915092278, Int.ofNat 418817190253, Int.ofNat 49030405765, Int.negSucc 371856180712, Int.ofNat 216703167403,
    Int.ofNat 167211920114, Int.negSucc 377508309404, Int.negSucc 31321750073, Int.ofNat 444297309727, Int.ofNat 59810512414, Int.negSucc 372946256565, Int.negSucc 120931648580, Int.ofNat 279696564699,
    Int.ofNat 228080736474, Int.negSucc 118376718052, Int.negSucc 268170747158, Int.negSucc 45578575652, Int.ofNat 251577201932, Int.ofNat 303095514908, Int.ofNat 137836683144, Int.negSucc 59028133079,
    Int.negSucc 172779508649, Int.negSucc 179403944802, Int.negSucc 131316631476, Int.negSucc 77683603870, Int.negSucc 37851275128, Int.negSucc 16282570999, Int.negSucc 5970632603, Int.negSucc 1999193647
],
  [
    Int.negSucc 156073447915839621, Int.ofNat 304622312256123308, Int.negSucc 281078657329099130, Int.ofNat 240066435291691888, Int.negSucc 182889514938934030, Int.ofNat 116014062134362975, Int.negSucc 50504438437944921, Int.negSucc 1647659716575310,
    Int.ofNat 32311303909579058, Int.negSucc 40367642753939995, Int.ofNat 31518586726525590, Int.negSucc 15086393294055173, Int.negSucc 226177782422119, Int.ofNat 9381494693892265, Int.negSucc 11678822226714140, Int.ofNat 9369851815363567,
    Int.negSucc 5501558050744987, Int.ofNat 2270148707893630, Int.negSucc 474774114312422, Int.negSucc 125484888471987, Int.ofNat 134608119514407, Int.negSucc 22364609440938, Int.negSucc 25153194186667, Int.ofNat 12989681813635,
    Int.ofNat 5763288136860, Int.negSucc 7592859254895, Int.ofNat 558361697563, Int.ofNat 2512833166308, Int.ofNat 328151322320, Int.negSucc 3006779980828, Int.ofNat 1559612624096, Int.ofNat 2373447984276,
    Int.negSucc 4261972717694, Int.ofNat 2285615860023, Int.ofNat 1587519831692, Int.negSucc 3795460451497, Int.ofNat 2623835168657, Int.ofNat 396488499830, Int.negSucc 2609059991436, Int.ofNat 2252875832603,
    Int.negSucc 179233225526, Int.negSucc 1545441541006, Int.ofNat 1620962193336, Int.negSucc 237463812104, Int.negSucc 927012286744, Int.ofNat 1003722788259, Int.negSucc 130040457275, Int.negSucc 658025457703,
    Int.ofNat 530586147929, Int.ofNat 55809407687, Int.negSucc 451021262755, Int.ofNat 246650223398, Int.ofNat 273474199701, Int.negSucc 230137592984, Int.negSucc 80961676500, Int.ofNat 203370783280,
    Int.negSucc 23619014436, Int.negSucc 250618541630, Int.ofNat 26186467796, Int.ofNat 335996820110, Int.ofNat 79244725729, Int.negSucc 327222051576, Int.negSucc 157914430693, Int.ofNat 285582245483,
    Int.ofNat 250432483543, Int.negSucc 146257219886, Int.negSucc 271744403316, Int.negSucc 21867490299, Int.ofNat 250136647911, Int.ofNat 299739186837, Int.ofNat 136310493835, Int.negSucc 68367014291,
    Int.negSucc 173426597230, Int.negSucc 178331494282, Int.negSucc 130464265445, Int.negSucc 75386550417, Int.negSucc 37299023164, Int.negSucc 15553728675, Int.negSucc 5834383322, Int.negSucc 1883745831
],
  [
    Int.ofNat 235654560002743983, Int.negSucc 445191808763175629, Int.ofNat 372500070999070460, Int.negSucc 268757749489846744, Int.ofNat 155316895528809831, Int.negSucc 53748562042789238, Int.negSucc 19755326842242155, Int.ofNat 58192137422285262,
    Int.negSucc 64472258598614951, Int.ofNat 48893777827163373, Int.negSucc 24526923111587627, Int.ofNat 2492288216006017, Int.ofNat 11024073012993460, Int.negSucc 15186936315060336, Int.ofNat 12811655406467543, Int.negSucc 7842366932753671,
    Int.ofNat 3333143461925501, Int.negSucc 627116921401079, Int.negSucc 367770200094317, Int.ofNat 393508656826922, Int.negSucc 150192867451374, Int.negSucc 8871978414793, Int.ofNat 35475161470309, Int.negSucc 7484982327466,
    Int.negSucc 10705557008112, Int.ofNat 7474355655140, Int.ofNat 887833274606, Int.negSucc 2223996679605, Int.negSucc 1557269625102, Int.ofNat 3373230807098, Int.negSucc 369474437424, Int.negSucc 3859253885176,
    Int.ofNat 4903027926292, Int.negSucc 1729716363927, Int.negSucc 2600454795618, Int.ofNat 4401505976514, Int.negSucc 2657990959591, Int.negSucc 778742403216, Int.ofNat 2862370604079, Int.negSucc 2380484299861,
    Int.ofNat 244283409337, Int.ofNat 1507823431887, Int.negSucc 1581781699322, Int.ofNat 510773558283, Int.ofNat 671640163271, Int.negSucc 911527391915, Int.ofNat 404269008671, Int.ofNat 195414758914,
    Int.negSucc 524418754454, Int.ofNat 314852302659, Int.ofNat 48380716288, Int.negSucc 284659796474, Int.ofNat 343632493031, Int.ofNat 56032362894, Int.negSucc 336353536432, Int.ofNat 194328983559,
    Int.ofNat 152364430129, Int.negSucc 363943720470, Int.negSucc 13702644182, Int.ofNat 447174890005, Int.ofNat 34366953757, Int.negSucc 388894262482, Int.negSucc 93324823155, Int.ofNat 302802053025,
    Int.ofNat 206695645640, Int.negSucc 143941603344, Int.negSucc 260830657822, Int.negSucc 22351772370, Int.ofNat 265014346214, Int.ofNat 298602629533, Int.ofNat 121896573270, Int.negSucc 72219520576,
    Int.negSucc 177132296642, Int.negSucc 177705018534, Int.negSucc 127116937331, Int.negSucc 73947056264, Int.negSucc 35518514737, Int.negSucc 15048323598, Int.negSucc 5455563853, Int.negSucc 1797188496
],
  [
    Int.negSucc 185229097795262461, Int.ofNat 338715414608947346, Int.negSucc 252826835183395076, Int.ofNat 137367433934010968, Int.negSucc 23273861792779859, Int.negSucc 62755265747462050, Int.ofNat 106345554214157316, Int.negSucc 108130851969570585,
    Int.ofNat 80668585205519924, Int.negSucc 41657450588479923, Int.ofNat 6762960773956992, Int.ofNat 15054932049899814, Int.negSucc 22452810525512133, Int.ofNat 19481767248526979, Int.negSucc 12050666540630468, Int.ofNat 4954930870787091,
    Int.negSucc 522807547866947, Int.negSucc 1150573019185262, Int.ofNat 1126413812005871, Int.negSucc 554804794101846, Int.ofNat 108332459825017, Int.ofNat 52933799726230, Int.negSucc 41038950960013, Int.negSucc 2485444646708,
    Int.ofNat 15542795148672, Int.negSucc 5259471008200, Int.negSucc 3849081435608, Int.ofNat 2644091006567, Int.ofNat 2482604751454, Int.negSucc 3306529111292, Int.negSucc 702393150115, Int.ofNat 4639412882506,
    Int.negSucc 4189398877462, Int.ofNat 53408199771, Int.ofNat 3856166975828, Int.negSucc 4272343087077, Int.ofNat 1257129429376, Int.ofNat 2175216160319, Int.negSucc 3347300587078, Int.ofNat 1647680127710,
    Int.ofNat 956215513139, Int.negSucc 2184639541989, Int.ofNat 1418706802749, Int.ofNat 393652101763, Int.negSucc 1352411125910, Int.ofNat 947372511379, Int.ofNat 191687959715, Int.negSucc 900634900541,
    Int.ofNat 522663628795, Int.ofNat 223705159839, Int.negSucc 578325328146, Int.ofNat 250752766980, Int.ofNat 363079765462, Int.negSucc 314664114259, Int.negSucc 87603212339, Int.ofNat 272259060887,
    Int.negSucc 74831206058, Int.negSucc 277002857005, Int.ofNat 98719495971, Int.ofNat 338991519589, Int.ofNat 12908559290, Int.negSucc 329516294796, Int.negSucc 109971414640, Int.ofNat 299251299577,
    Int.ofNat 223420742930, Int.negSucc 172722877533, Int.negSucc 266103756076, Int.ofNat 9726409740, Int.ofNat 269758111921, Int.ofNat 290561910286, Int.ofNat 115245987240, Int.negSucc 84958986396,
    Int.negSucc 179453759929, Int.negSucc 175427660823, Int.negSucc 124870990684, Int.negSucc 70532130055, Int.negSucc 34182318992, Int.negSucc 14018573036, Int.negSucc 5149507955, Int.negSucc 1639465069
],
  [
    Int.ofNat 47402098321841682, Int.negSucc 69923895692473111, Int.ofNat 4855395738550598, Int.ofNat 75864023178803980, Int.negSucc 143225916554260737, Int.ofNat 175520731624729207, Int.negSucc 166010555983915679, Int.ofNat 123502099772288718,
    Int.negSucc 66461373706908530, Int.ofNat 14228281203003787, Int.ofNat 20335685540661606, Int.negSucc 33889186166410016, Int.ofNat 31044317222630467, Int.negSucc 20073700324332569, Int.ofNat 8531548997561062, Int.negSucc 712004779980195,
    Int.negSucc 2582311622563560, Int.ofNat 2722580521747075, Int.negSucc 1600264455013474, Int.ofNat 535683503764344, Int.negSucc 1952724899818, Int.negSucc 100323929388874, Int.ofNat 36435714699306, Int.ofNat 16727027664044,
    Int.negSucc 19308653362471, Int.ofNat 1878123862143, Int.ofNat 6000134680254, Int.negSucc 1219891244929, Int.negSucc 4387152991630, Int.ofNat 3136890218720, Int.ofNat 2758471266319, Int.negSucc 6289880953500,
    Int.ofNat 4170222350664, Int.ofNat 1283186658567, Int.negSucc 5091479607395, Int.ofNat 4427907647219, Int.negSucc 648379377388, Int.negSucc 2856537507158, Int.ofNat 3390862729048, Int.negSucc 1314600517606,
    Int.negSucc 1174390199901, Int.ofNat 2081088564862, Int.negSucc 1082416779170, Int.negSucc 349794494751, Int.ofNat 1075571266234, Int.negSucc 667121980591, Int.negSucc 86311973951, Int.ofNat 420998472499,
    Int.negSucc 368488881288, Int.ofNat 47210931538, Int.ofNat 142959768588, Int.negSucc 160641048059, Int.ofNat 208441834782, Int.ofNat 51048394448, Int.negSucc 256815168873, Int.ofNat 153491359360,
    Int.ofNat 114819664261, Int.negSucc 328031282476, Int.ofNat 19442294728, Int.ofNat 437897871438, Int.negSucc 7951118866, Int.negSucc 404966497529, Int.negSucc 46950185776, Int.ofNat 335171321975,
    Int.ofNat 168518698256, Int.negSucc 184240959612, Int.negSucc 244358195721, Int.ofNat 17587256247, Int.ofNat 284332238218, Int.ofNat 288121557288, Int.ofNat 94881196573, Int.negSucc 93166775129,
    Int.negSucc 183039419228, Int.negSucc 174067171262, Int.negSucc 119998765181, Int.negSucc 67882445986, Int.negSucc 31848672328, Int.negSucc 13149898473, Int.negSucc 4678541103, Int.negSucc 1498844836
],
  [
    Int.ofNat 92183425349250861, Int.negSucc 195668663169165149, Int.ofNat 222379594776721847, Int.negSucc 246706769563712585, Int.ofNat 249545490389186838, Int.negSucc 220227521810947673, Int.ofNat 161661988713244579, Int.negSucc 88564185761788257,
    Int.ofNat 20279809756234519, Int.ofNat 27669925703095131, Int.negSucc 49096921981530008, Int.ofNat 47627073393761804, Int.negSucc 32938409594394908, Int.ofNat 15446931131956199, Int.negSucc 2240237038902053, Int.negSucc 4287803839974269,
    Int.ofNat 5368902633634707, Int.negSucc 3707846014548601, Int.ofNat 1640841054394724, Int.negSucc 322460867245996, Int.negSucc 140962565564549, Int.ofNat 128730199940966, Int.negSucc 14832244103616, Int.negSucc 33822828203337,
    Int.ofNat 19352623500561, Int.ofNat 4320521183274, Int.negSucc 8579531213965, Int.negSucc 114987352365, Int.ofNat 5551594895629, Int.negSucc 1784692722936, Int.negSucc 4970459861537, Int.ofNat 6938886230863,
    Int.negSucc 2373235347036, Int.negSucc 3948878164944, Int.ofNat 6485722427992, Int.negSucc 3707157574231, Int.negSucc 1452506572023, Int.ofNat 4519415985321, Int.negSucc 3647281796352, Int.ofNat 203778240282,
    Int.ofNat 2585902744841, Int.negSucc 2697080794389, Int.ofNat 759746291115, Int.ofNat 1347742122314, Int.negSucc 1756487928018, Int.ofNat 659482959192, Int.ofNat 687156192859, Int.negSucc 1140076819978,
    Int.ofNat 405918077604, Int.ofNat 474533974252, Int.negSucc 699839849018, Int.ofNat 209557446756, Int.ofNat 483273473184, Int.negSucc 405142993678, Int.negSucc 110386145546, Int.ofNat 361324537033,
    Int.negSucc 136709764555, Int.negSucc 312449308658, Int.ofNat 200496653333, Int.ofNat 339200781514, Int.negSucc 87674732091, Int.negSucc 325977065718, Int.negSucc 32216453406, Int.ofNat 311990773777,
    Int.ofNat 175288585946, Int.negSucc 207011771325, Int.negSucc 250112662721, Int.ofNat 57015448430, Int.ofNat 294809074468, Int.ofNat 272866087020, Int.ofNat 82674193742, Int.negSucc 108015158593,
    Int.negSucc 186437991102, Int.negSucc 170029677201, Int.negSucc 116274633105, Int.negSucc 63532669176, Int.negSucc 29836607971, Int.negSucc 11938788256, Int.negSucc 4246097277, Int.negSucc 1323981866
]
]

private def c2_LHA_3_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 160246493964898688, Int.ofNat 318818130185736547, Int.negSucc 310033662621563339, Int.ofNat 285578427821748613, Int.negSucc 238515887673291076, Int.ofNat 169594745577052273, Int.negSucc 89124735627824129, Int.ofNat 13462359240071430,
    Int.ofNat 41865376601457182, Int.negSucc 68546712606822995, Int.ofNat 68102552763975044, Int.negSucc 49842122282369723, Int.ofNat 25832940551175108, Int.negSucc 5806438106331341, Int.negSucc 5640980650858915, Int.ofNat 8884317549425896,
    Int.negSucc 7110734984562609, Int.ofNat 3814308999688683, Int.negSucc 1217547470263038, Int.negSucc 26285176202343, Int.ofNat 268816869076228, Int.negSucc 118930578666320, Int.negSucc 22278693970263, Int.ofNat 47836459069565,
    Int.negSucc 13497553544219, Int.negSucc 11578400229435, Int.ofNat 8770040465515, Int.ofNat 3802615651682, Int.negSucc 7155205123174, Int.negSucc 55577782310, Int.ofNat 7781697170051, Int.negSucc 7691401026447,
    Int.ofNat 815409535672, Int.ofNat 6029810975099, Int.negSucc 7201700657530, Int.ofNat 2682998395799, Int.ofNat 2877655588026, Int.negSucc 5129439798712, Int.ofNat 2985175069571, Int.ofNat 822614489943,
    Int.negSucc 2959788103228, Int.ofNat 2248422877601, Int.ofNat 57595352357, Int.negSucc 1521092271722, Int.ofNat 1318450097112, Int.negSucc 73904944714, Int.negSucc 776473162919, Int.ofNat 582551254517,
    Int.negSucc 21577733242, Int.negSucc 331961151519, Int.ofNat 201292847101, Int.ofNat 72560486057, Int.ofNat 14033582619, Int.ofNat 8026104656, Int.negSucc 110996030661, Int.ofNat 94381978007,
    Int.ofNat 37451723210, Int.negSucc 253624050201, Int.ofNat 73576283763, Int.ofNat 396293047624, Int.negSucc 66296904529, Int.negSucc 404429154559, Int.ofNat 17301817723, Int.ofNat 365882399124,
    Int.ofNat 111196452603, Int.negSucc 234068903653, Int.negSucc 213055973358, Int.ofNat 74818009605, Int.ofNat 304567696464, Int.ofNat 267493695713, Int.ofNat 56688823971, Int.negSucc 120004976985,
    Int.negSucc 188563773187, Int.negSucc 167458166745, Int.negSucc 109907289104, Int.negSucc 59785177995, Int.negSucc 27162623021, Int.negSucc 10806634659, Int.negSucc 3746391276, Int.negSucc 1152436427
],
  [
    Int.ofNat 135580126126479250, Int.negSucc 262200296803947726, Int.ofNat 234575673315247780, Int.negSucc 187536058136910452, Int.ofNat 123591048086797781, Int.negSucc 50857664092560944, Int.negSucc 17759075099158821, Int.ofNat 68706688530639238,
    Int.negSucc 93131562781224879, Int.ofNat 90430941183596756, Int.negSucc 68055369298435498, Int.ofNat 37809515364958892, Int.negSucc 10790340921813566, Int.negSucc 6441581507994958, Int.ofNat 12918606257391662, Int.negSucc 11722322900587873,
    Int.ofNat 7262930370941198, Int.negSucc 2995438130533959, Int.ofNat 466288697466311, Int.ofNat 380900303999521, Int.negSucc 318065270493297, Int.ofNat 58618842615896, Int.ofNat 67772399600370, Int.negSucc 52578369632359,
    Int.ofNat 796788791837, Int.ofNat 19089661986871, Int.negSucc 7048818087064, Int.negSucc 7305659198630, Int.ofNat 6721719415410, Int.ofNat 3866388798647, Int.negSucc 10539716947751, Int.ofNat 6820624315990,
    Int.ofNat 2799212519177, Int.negSucc 9271267484162, Int.ofNat 7752679076085, Int.negSucc 731253116814, Int.negSucc 5560555492806, Int.ofNat 6462562168441, Int.negSucc 2513313554567, Int.negSucc 2346399877731,
    Int.ofNat 4256978680190, Int.negSucc 2469305049129, Int.negSucc 610187241453, Int.ofNat 2431837280401, Int.negSucc 1797204691525, Int.negSucc 26899512573, Int.ofNat 1271029275697, Int.negSucc 1192977896132,
    Int.ofNat 89362202705, Int.ofNat 759242540236, Int.negSucc 717156216067, Int.ofNat 82499962695, Int.ofNat 595585339285, Int.negSucc 450558896941, Int.negSucc 156649579232, Int.ofNat 441853701491,
    Int.negSucc 187461418646, Int.negSucc 345657250542, Int.ofNat 314623947428, Int.ofNat 330163452662, Int.negSucc 215955061478, Int.negSucc 308725258321, Int.ofNat 77089785354, Int.ofNat 314455600598,
    Int.ofNat 99586191043, Int.negSucc 241348124601, Int.negSucc 215291467843, Int.ofNat 118115194349, Int.ofNat 319120454552, Int.ofNat 242715410382, Int.ofNat 38398344516, Int.negSucc 135007188899,
    Int.negSucc 192013162414, Int.negSucc 161174455626, Int.negSucc 104635853142, Int.negSucc 54785535228, Int.negSucc 24649365494, Int.negSucc 9551024149, Int.negSucc 3247777585, Int.negSucc 985344531
],
  [
    Int.negSucc 51107525716529053, Int.ofNat 92719251601050177, Int.negSucc 65247506098860664, Int.ofNat 23333773846081762, Int.ofNat 26163095811753152, Int.negSucc 73327745649593933, Int.ofNat 107415798496768591, Int.negSucc 120493385226026265,
    Int.ofNat 110674127089080858, Int.negSucc 83038598313378082, Int.ofNat 47532787489359958, Int.negSucc 14864291682965014, Int.negSucc 7503559746178719, Int.ofNat 17372230178067055, Int.negSucc 17226404256840379, Int.ofNat 11862500663344134,
    Int.negSucc 5768588481095434, Int.ofNat 1530483225400401, Int.ofNat 339184059670798, Int.negSucc 594856310827924, Int.ofNat 252352952450772, Int.ofNat 37881148164046, Int.negSucc 102365285780222, Int.ofNat 40144690711500,
    Int.ofNat 17590627043642, Int.negSucc 23250857461866, Int.ofNat 1228323466029, Int.ofNat 11964719198093, Int.negSucc 5299860859568, Int.negSucc 8053419565240, Int.ofNat 12554007338412, Int.negSucc 4843291330006,
    Int.negSucc 6384239392750, Int.ofNat 11152651634215, Int.negSucc 6645938022730, Int.negSucc 2080816117904, Int.ofNat 7464901328003, Int.negSucc 6228665556070, Int.ofNat 629489974072, Int.ofNat 4041720303803,
    Int.negSucc 4412073863587, Int.ofNat 1348696521918, Int.ofNat 1966215009927, Int.negSucc 2675982576028, Int.ofNat 1030597391511, Int.ofNat 968430345985, Int.negSucc 1513946037952, Int.ofNat 496465038710,
    Int.ofNat 568324340019, Int.negSucc 749426658836, Int.ofNat 139893727903, Int.ofNat 431316023102, Int.negSucc 209476923215, Int.negSucc 105002453931, Int.ofNat 111723275205, Int.ofNat 27144011420,
    Int.negSucc 95924331943, Int.negSucc 127894606833, Int.ofNat 154408070993, Int.ofNat 298806606864, Int.negSucc 137915617227, Int.negSucc 364047527135, Int.ofNat 95479280010, Int.ofNat 377421167559,
    Int.ofNat 34434841703, Int.negSucc 283094759156, Int.negSucc 160652295777, Int.ofNat 147561322086, Int.ofNat 318414139366, Int.ofNat 231812876587, Int.ofNat 8254434602, Int.negSucc 149645105122,
    Int.negSucc 191236449036, Int.negSucc 156801491315, Int.negSucc 96983905212, Int.negSucc 50144611422, Int.negSucc 21886774523, Int.negSucc 8286223424, Int.negSucc 2780144509, Int.negSucc 809240198
],
  [
    Int.negSucc 36137897243973016, Int.ofNat 77864948955224737, Int.negSucc 93173656191632075, Int.ofNat 113921802235140399, Int.negSucc 133550325922655597, Int.ofNat 144660575943588663, Int.negSucc 141350811616277239, Int.ofNat 121642677719437858,
    Int.negSucc 88715728610999784, Int.ofNat 50040028252972416, Int.negSucc 14591007385276330, Int.negSucc 10557369105168545, Int.ofNat 22595573166183758, Int.negSucc 23257150729596158, Int.ofNat 17157390163180595, Int.negSucc 9314468251733399,
    Int.ofNat 3180964263914665, Int.ofNat 42056147320761, Int.negSucc 888666578147733, Int.ofNat 568946495304200, Int.negSucc 82508335975707, Int.negSucc 137011896585498, Int.ofNat 108555412775598, Int.negSucc 10812246726718,
    Int.negSucc 35458340835740, Int.ofNat 21052111443905, Int.ofNat 7270159442249, Int.negSucc 14047234136217, Int.ofNat 194120065431, Int.ofNat 13874611935801, Int.negSucc 13347183958569, Int.ofNat 694795964471,
    Int.ofNat 11474493891513, Int.negSucc 13280500642506, Int.ofNat 4924915549093, Int.ofNat 5424371577087, Int.negSucc 9816574053278, Int.ofNat 6188501726141, Int.ofNat 960859648542, Int.negSucc 5598707341237,
    Int.ofNat 4944101866252, Int.negSucc 808021370629, Int.negSucc 2639338600003, Int.ofNat 3126543086960, Int.negSucc 1045291808689, Int.negSucc 1145770491858, Int.ofNat 1692844640981, Int.negSucc 820686625565,
    Int.negSucc 460686645183, Int.ofNat 948853270340, Int.negSucc 504272519248, Int.negSucc 145689784534, Int.ofNat 623634804265, Int.negSucc 384411039588, Int.negSucc 220240886833, Int.ofNat 463080424551,
    Int.negSucc 197040942368, Int.negSucc 352608810386, Int.ofNat 407934901169, Int.ofNat 301205950344, Int.negSucc 351044768145, Int.negSucc 268587170266, Int.ofNat 210873653921, Int.ofNat 295114965879,
    Int.negSucc 6653838611, Int.negSucc 264091188843, Int.negSucc 152347820496, Int.ofNat 187834958969, Int.ofNat 333561788530, Int.ofNat 196402988455, Int.negSucc 16278960300, Int.negSucc 162235959009,
    Int.negSucc 193341297425, Int.negSucc 148053097408, Int.negSucc 90203331061, Int.negSucc 44879963950, Int.negSucc 19105235616, Int.negSucc 7118375210, Int.negSucc 2281046756, Int.negSucc 669173708
],
  [
    Int.ofNat 82332081101892038, Int.negSucc 165412426594577836, Int.ofNat 166608293190155297, Int.negSucc 165398959718221726, Int.ofNat 158032372081281009, Int.negSucc 141312286517407691, Int.ofNat 114223279200936901, Int.negSucc 79008523929947761,
    Int.ofNat 40990953995886807, Int.negSucc 6956063348176702, Int.negSucc 17291575286196603, Int.ofNat 29040032923314510, Int.negSucc 29411864062829605, Int.ofNat 22436738120284185, Int.negSucc 13056286441068824, Int.ofNat 5148194760523883,
    Int.negSucc 480988883621629, Int.negSucc 1146165007622124, Int.ofNat 982729799159639, Int.negSucc 314880452601862, Int.negSucc 122047160654250, Int.ofNat 190669070267190, Int.negSucc 73386131626702, Int.negSucc 29819772538544,
    Int.ofNat 46004605191520, Int.negSucc 10594056073404, Int.negSucc 17100344717970, Int.ofNat 13385326304117, Int.ofNat 6759842204490, Int.negSucc 18124085271573, Int.ofNat 11052586431269, Int.ofNat 5392727783464,
    Int.negSucc 15801398034015, Int.ofNat 12708847587141, Int.negSucc 719431646736, Int.negSucc 9662164271001, Int.ofNat 10938667578617, Int.negSucc 4121888837109, Int.negSucc 4134499967714, Int.ofNat 7356202948682,
    Int.negSucc 4267921609390, Int.negSucc 1132018515933, Int.ofNat 4257096406800, Int.negSucc 3121665058633, Int.negSucc 141043824226, Int.ofNat 2308562359289, Int.negSucc 1943297954756, Int.negSucc 26931381479,
    Int.ofNat 1327153468595, Int.negSucc 1028402817466, Int.negSucc 123146619336, Int.ofNat 863242084492, Int.negSucc 385440260386, Int.negSucc 307673075575, Int.ofNat 385670430174, Int.negSucc 22999604926,
    Int.negSucc 286052279357, Int.ofNat 45946457376, Int.ofNat 262581394011, Int.ofNat 128803613831, Int.negSucc 216212654783, Int.negSucc 259208973552, Int.ofNat 178431603152, Int.ofNat 346607360131,
    Int.negSucc 57061334847, Int.negSucc 314261110606, Int.negSucc 82701723352, Int.ofNat 229222351863, Int.ofNat 316635751629, Int.ofNat 176827815487, Int.negSucc 47593820651, Int.negSucc 177629940621,
    Int.negSucc 188439052032, Int.negSucc 141348486646, Int.negSucc 81713866205, Int.negSucc 39662831746, Int.negSucc 16511633915, Int.negSucc 5863678384, Int.negSucc 1891961657, Int.negSucc 512046253
],
  [
    Int.negSucc 77354166626545198, Int.ofNat 152291712936818158, Int.negSucc 144657654384755014, Int.ofNat 130903311890910232, Int.negSucc 110290980018417178, Int.ofNat 83140503935264456, Int.negSucc 51529970421200377, Int.ofNat 19347902478662687,
    Int.ofNat 8549381094490436, Int.negSucc 27867580979990051, Int.ofNat 36430883185077846, Int.negSucc 34979689037050628, Int.ofNat 26767156759195448, Int.negSucc 16149298744670326, Int.ofNat 6892683854676444, Int.negSucc 1019188398636198,
    Int.negSucc 1372974895768920, Int.ofNat 1444118171845199, Int.negSucc 639123279020030, Int.negSucc 42635576388193, Int.ofNat 267519771049350, Int.negSucc 168693587028110, Int.ofNat 6650874172681, Int.ofNat 64019261850434,
    Int.negSucc 40181573327240, Int.negSucc 7327863786294, Int.ofNat 24088770514963, Int.negSucc 6600358419138, Int.negSucc 16522864775905, Int.ofNat 21200196080345, Int.negSucc 6048416051352, Int.negSucc 12795578618284,
    Int.ofNat 19496546013341, Int.negSucc 10880036607236, Int.negSucc 4053780002191, Int.ofNat 13124016698924, Int.negSucc 11077426911361, Int.ofNat 1698567140041, Int.ofNat 6549668078262, Int.negSucc 7936319708287,
    Int.ofNat 3238949128706, Int.ofNat 2526128534245, Int.negSucc 4609261913047, Int.ofNat 2613263823280, Int.ofNat 759754421703, Int.negSucc 2398078931833, Int.ofNat 1532836123719, Int.ofNat 149104595516,
    Int.negSucc 1122093476024, Int.ofNat 834160859914, Int.ofNat 31686891524, Int.negSucc 423316710600, Int.ofNat 460961417756, Int.negSucc 151821888392, Int.negSucc 268712675879, Int.ofNat 358671390366,
    Int.negSucc 136566451016, Int.negSucc 295186783557, Int.ofNat 431059692654, Int.ofNat 237071327657, Int.negSucc 451782644624, Int.negSucc 197203435753, Int.ofNat 345867035607, Int.ofNat 242806819031,
    Int.negSucc 136772531854, Int.negSucc 260467373846, Int.negSucc 54774961251, Int.ofNat 256181142103, Int.ofNat 326583578060, Int.ofNat 132063528859, Int.negSucc 77492709390, Int.negSucc 184978044343,
    Int.negSucc 187618034461, Int.negSucc 130371758524, Int.negSucc 73667358605, Int.negSucc 34580277304, Int.negSucc 13730311999, Int.negSucc 4887704303, Int.negSucc 1450470215, Int.negSucc 409051001
],
  [
    Int.ofNat 40440235890691956, Int.negSucc 77744245569392497, Int.ofNat 68447551881881356, Int.negSucc 53447699730287388, Int.ofNat 33841549634520972, Int.negSucc 11641391973633477, Int.negSucc 10223400649200883, Int.ofNat 28365586162844603,
    Int.negSucc 39829118462310500, Int.ofNat 43088568903153123, Int.negSucc 38674711237795252, Int.ofNat 29042775900167812, Int.negSucc 17667679217508740, Int.ofNat 7764942533520087, Int.negSucc 1245325283485069, Int.negSucc 1639815050861047,
    Int.ofNat 1900971184632798, Int.negSucc 996766553024302, Int.ofNat 84829701696123, Int.ofNat 325146679249402, Int.negSucc 282263637549270, Int.ofNat 73927273235023, Int.ofNat 66363980314239, Int.negSucc 76058070680848,
    Int.ofNat 17920467774783, Int.ofNat 26011133748253, Int.negSucc 23382098817879, Int.negSucc 5398617484262, Int.ofNat 24998406890834, Int.negSucc 18764756704450, Int.negSucc 3488044881793, Int.ofNat 20890703649691,
    Int.negSucc 20470484343495, Int.ofNat 5344658280434, Int.ofNat 10905605547098, Int.negSucc 16507294114252, Int.ofNat 9449151990824, Int.ofNat 2556545393451, Int.negSucc 9950398035142, Int.ofNat 8467720357984,
    Int.negSucc 1235172889728, Int.negSucc 4858845406331, Int.ofNat 5734966912149, Int.negSucc 1985439605529, Int.negSucc 2183051349492, Int.ofNat 3360834096873, Int.negSucc 1566547301963, Int.negSucc 1022127894891,
    Int.ofNat 1958864505805, Int.negSucc 909636444215, Int.negSucc 595037871423, Int.ofNat 1202135938316, Int.negSucc 397365705604, Int.negSucc 572964485539, Int.ofNat 624481368845, Int.negSucc 19297891772,
    Int.negSucc 496448337666, Int.ofNat 233818051924, Int.ofNat 383646986630, Int.negSucc 105816462781, Int.negSucc 287941197453, Int.negSucc 76360210351, Int.ofNat 250278918845, Int.ofNat 250544455194,
    Int.negSucc 150620639703, Int.negSucc 304563053067, Int.ofNat 19898103924, Int.ofNat 306125896717, Int.ofNat 289584749076, Int.ofNat 101115197989, Int.negSucc 105488890733, Int.negSucc 198423800303,
    Int.negSucc 178001426174, Int.negSucc 121094393939, Int.negSucc 65011690810, Int.negSucc 29211275624, Int.negSucc 11524890309, Int.negSucc 3773126177, Int.negSucc 1163959998, Int.negSucc 286500816
],
  [
    Int.negSucc 441254990487876, Int.negSucc 1262120160880957, Int.ofNat 7396774441359687, Int.negSucc 16611261868474688, Int.ofNat 27385072648857695, Int.negSucc 37698818426355000, Int.ofNat 45348951856929072, Int.negSucc 48473857472466034,
    Int.ofNat 46151821002787111, Int.negSucc 38812865069677918, Int.ofNat 28210799963725837, Int.negSucc 16878726269021301, Int.ofNat 7256070497945227, Int.negSucc 874300530511842, Int.negSucc 2026137275286416, Int.ofNat 2302590880510308,
    Int.negSucc 1304597069440351, Int.ofNat 210254844125999, Int.ofNat 369202013182644, Int.negSucc 399856576020949, Int.ofNat 163686887049636, Int.ofNat 47999995977037, Int.negSucc 108427691049876, Int.ofNat 54229644423569,
    Int.ofNat 16022254039319, Int.negSucc 37864828519293, Int.ofNat 12585285996339, Int.ofNat 21012028411474, Int.negSucc 30007337830428, Int.ofNat 11440750551334, Int.ofNat 14721635559330, Int.negSucc 26622491489325,
    Int.ofNat 17596751810126, Int.ofNat 2182256825909, Int.negSucc 16847365615037, Int.ofNat 16936844649200, Int.negSucc 5453128048318, Int.negSucc 7127653861168, Int.ofNat 11656328837481, Int.negSucc 6714510199985,
    Int.negSucc 1652527279814, Int.ofNat 6505969193598, Int.negSucc 5036020264100, Int.ofNat 213269116512, Int.ofNat 3257625412303, Int.negSucc 3038694199703, Int.ofNat 391341393788, Int.ofNat 1591578171048,
    Int.negSucc 1547386868799, Int.ofNat 216146093850, Int.ofNat 835315241448, Int.negSucc 603065921247, Int.ofNat 23491315063, Int.ofNat 237462295027, Int.negSucc 240284387669, Int.ofNat 78093479043,
    Int.ofNat 1516054941, Int.negSucc 131954104623, Int.ofNat 332279955449, Int.ofNat 121387492259, Int.negSucc 459544991528, Int.negSucc 90788298834, Int.ofNat 438272833472, Int.ofNat 151486101940,
    Int.negSucc 267680460411, Int.negSucc 215676939052, Int.ofNat 75354248413, Int.ofNat 307958226339, Int.ofNat 286508524145, Int.ofNat 51616435537, Int.negSucc 138134551491, Int.negSucc 198116465399,
    Int.negSucc 172844319690, Int.negSucc 108677164372, Int.negSucc 56210823873, Int.negSucc 24744545868, Int.negSucc 9008067214, Int.negSucc 3046151886, Int.negSucc 818943412, Int.negSucc 220821982
]
]

private def c2_LHA_3_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 22979610768718808, Int.ofNat 46650179592140395, Int.negSucc 48472462650799980, Int.ofNat 50711788063858572, Int.negSucc 52314229055149941, Int.ofNat 52113473116137562, Int.negSucc 49153974421257248, Int.ofNat 43040428223016694,
    Int.negSucc 34184726612029597, Int.ofNat 23806181581031861, Int.negSucc 13619536839273562, Int.ofNat 5288699024068932, Int.ofNat 131655214552389, Int.negSucc 2511957467515212, Int.ofNat 2571239702149195, Int.negSucc 1465161171402933,
    Int.ofNat 262734226412275, Int.ofNat 423623012564965, Int.negSucc 511101740661718, Int.ofNat 258133182654883, Int.ofNat 16561890139487, Int.negSucc 134274605835200, Int.ofNat 97345495729441, Int.negSucc 7075694192495,
    Int.negSucc 44392189154588, Int.ofNat 32871104305560, Int.ofNat 8648422041882, Int.negSucc 34956760130244, Int.ofNat 26807870815903, Int.ofNat 2902954382904, Int.negSucc 27374459427366, Int.ofNat 29079879327525,
    Int.negSucc 10483896913923, Int.negSucc 12057535462556, Int.ofNat 22287368337641, Int.negSucc 15652296212072, Int.ofNat 13684723178, Int.ofNat 11965392336154, Int.negSucc 12860859501786, Int.ofNat 4690942362852,
    Int.ofNat 4613361402823, Int.negSucc 7949029244321, Int.ofNat 4653893695989, Int.ofNat 1106743320334, Int.negSucc 4283873588461, Int.ofNat 3160427327446, Int.negSucc 53186223357, Int.negSucc 2149480166176,
    Int.ofNat 1956146974071, Int.negSucc 191162436111, Int.negSucc 1111753246719, Int.ofNat 1177582312365, Int.negSucc 145046642329, Int.negSucc 791237334541, Int.ofNat 682122796621, Int.ofNat 66674944952,
    Int.negSucc 635785380599, Int.ofNat 364154875164, Int.ofNat 476189083472, Int.negSucc 352841873905, Int.negSucc 330376873481, Int.ofNat 167420500466, Int.ofNat 288940073633, Int.ofNat 79850141121,
    Int.negSucc 224259684011, Int.negSucc 230810426194, Int.ofNat 136997969918, Int.ofNat 357100973655, Int.ofNat 230150865692, Int.ofNat 8660167722, Int.negSucc 157557525672, Int.negSucc 206384241950,
    Int.negSucc 158937486790, Int.negSucc 97104022437, Int.negSucc 48179003459, Int.negSucc 19706040218, Int.negSucc 7327789745, Int.negSucc 2163794505, Int.negSucc 634827723, Int.negSucc 137993653
],
  [
    Int.ofNat 26395853295708387, Int.negSucc 52471662336877903, Int.ofNat 51396469030489410, Int.negSucc 49262034318946391, Int.ofNat 45691564858133222, Int.negSucc 40409955978291029, Int.ofNat 33430807324217234, Int.negSucc 25189073704226322,
    Int.ofNat 16541391743167640, Int.negSucc 8593374237557239, Int.ofNat 2383699539286430, Int.ofNat 1457537188360547, Int.negSucc 2922363935599070, Int.ofNat 2596601583131355, Int.negSucc 1394701061762192, Int.ofNat 185068320673345,
    Int.ofNat 509679052409793, Int.negSucc 605547914612443, Int.ofNat 334306400511115, Int.negSucc 12155186912830, Int.negSucc 155185660457101, Int.ofNat 140188408458500, Int.negSucc 37154816638832, Int.negSucc 43763228229120,
    Int.ofNat 52908784021477, Int.negSucc 10581885567068, Int.negSucc 32091300185650, Int.ofNat 39918833856849, Int.negSucc 13616185445441, Int.negSucc 20395718697365, Int.ofNat 35678794621213, Int.negSucc 24250661030395,
    Int.negSucc 1642009838762, Int.ofNat 21853961639335, Int.negSucc 23951090264866, Int.ofNat 9820895446682, Int.ofNat 7665609390847, Int.negSucc 15977983382876, Int.ofNat 11464641928083, Int.negSucc 98302211617,
    Int.negSucc 8245881717661, Int.ofNat 8457620036558, Int.negSucc 2387081987940, Int.negSucc 3712192980654, Int.ofNat 5117200871587, Int.negSucc 2131760564775, Int.negSucc 1675163471796, Int.ofNat 2868217009994,
    Int.negSucc 1252266163517, Int.negSucc 885929428744, Int.ofNat 1588024466999, Int.negSucc 479130387349, Int.negSucc 646184266857, Int.ofNat 651377042593, Int.negSucc 69160161229, Int.negSucc 353683590703,
    Int.ofNat 178647609344, Int.ofNat 150590835229, Int.ofNat 90735058989, Int.negSucc 51878122480, Int.negSucc 319209327351, Int.ofNat 44084066592, Int.ofNat 430307573877, Int.ofNat 26819431975,
    Int.negSucc 356877544514, Int.negSucc 121062396074, Int.ofNat 220760232615, Int.ofNat 324740747736, Int.ofNat 206055954998, Int.negSucc 37610356109, Int.negSucc 188237567660, Int.negSucc 197330616623,
    Int.negSucc 148715009823, Int.negSucc 84506396722, Int.negSucc 39383749647, Int.negSucc 16178991590, Int.negSucc 5284171819, Int.negSucc 1688885017, Int.negSucc 399444494, Int.negSucc 102480259
],
  [
    Int.negSucc 17843190674028396, Int.ofNat 35046828971009293, Int.negSucc 33123441540659773, Int.ofNat 29924303458443347, Int.negSucc 25530049785430124, Int.ofNat 20166647447654109, Int.negSucc 14255795299153459, Int.ofNat 8402678266137282,
    Int.negSucc 3298186006126252, Int.negSucc 453377370924514, Int.ofNat 2522980316373467, Int.negSucc 2978588227908346, Int.ofNat 2267865625772720, Int.negSucc 1052728885541802, Int.negSucc 39171817272171, Int.ofNat 629112049703492,
    Int.negSucc 670249987664476, Int.ofNat 370940639521872, Int.negSucc 20721591882311, Int.negSucc 176720976737961, Int.ofNat 178237832112860, Int.negSucc 67591148193894, Int.negSucc 37706732578722, Int.ofNat 68964114922156,
    Int.negSucc 31425963078922, Int.negSucc 23787532557914, Int.ofNat 49155584496697, Int.negSucc 31458239763246, Int.negSucc 8074932579034, Int.ofNat 37310964581628, Int.negSucc 37556121416758, Int.ofNat 13210757172533,
    Int.ofNat 15405551803836, Int.negSucc 29001799939509, Int.ofNat 21434722319514, Int.negSucc 1822194449957, Int.negSucc 14497121902339, Int.ofNat 17444490028018, Int.negSucc 8018711763885, Int.negSucc 4301576191009,
    Int.ofNat 10316891499659, Int.negSucc 7313695220638, Int.ofNat 23525756972, Int.ofNat 5055707329239, Int.negSucc 4796788966097, Int.ofNat 946777076865, Int.ofNat 2238340032260, Int.negSucc 2622881781495,
    Int.ofNat 865195644908, Int.ofNat 1015132026021, Int.negSucc 1307391392825, Int.ofNat 549427991339, Int.ofNat 348029690270, Int.negSucc 775077072946, Int.ofNat 414287325608, Int.ofNat 220123236735,
    Int.negSucc 571146602503, Int.ofNat 346472936272, Int.ofNat 469468592435, Int.negSucc 509703179647, Int.negSucc 311858287344, Int.ofNat 406008109281, Int.ofNat 270706642692, Int.negSucc 142583641226,
    Int.negSucc 249465434511, Int.negSucc 82096587675, Int.ofNat 246790888539, Int.ofNat 357223175237, Int.ofNat 137825023689, Int.negSucc 89256653360, Int.negSucc 194606378565, Int.negSucc 197441828412,
    Int.negSucc 132094029283, Int.negSucc 71557804701, Int.negSucc 32697117879, Int.negSucc 11917453076, Int.negSucc 4157532456, Int.negSucc 1075353293, Int.negSucc 298656148, Int.negSucc 54976687
],
  [
    Int.ofNat 7494225410001152, Int.negSucc 14496256350041284, Int.ofNat 13060479694424813, Int.negSucc 10809224182976390, Int.ofNat 7966832899785977, Int.negSucc 4855387370487410, Int.ofNat 1869078524816041, Int.ofNat 586380148470723,
    Int.negSucc 2186882067419306, Int.ofNat 2786083032776392, Int.negSucc 2475259963161421, Int.ofNat 1566261284012171, Int.negSucc 490544528377961, Int.negSucc 354250493954584, Int.ofNat 742170855540062, Int.negSucc 677231794479881,
    Int.ofNat 345468481610081, Int.ofNat 8021346047255, Int.negSucc 206700807476238, Int.ofNat 209454555659847, Int.negSucc 91313389016545, Int.negSucc 31945202899365, Int.ofNat 82048494042196, Int.negSucc 51961635993288,
    Int.negSucc 11364934534543, Int.ofNat 52918673561315, Int.negSucc 47126613645028, Int.ofNat 7095202801128, Int.ofNat 33465976581110, Int.negSucc 46921760166789, Int.ofNat 28541022673894, Int.ofNat 4816490796585,
    Int.negSucc 29542853006932, Int.ofNat 31453042873264, Int.negSucc 13572460563826, Int.negSucc 9061716193254, Int.ofNat 20878775566603, Int.negSucc 16487505041594, Int.ofNat 2435642626462, Int.ofNat 9740577462128,
    Int.negSucc 11957799454299, Int.ofNat 5338550563228, Int.ofNat 3202848812320, Int.negSucc 6998772198533, Int.ofNat 4430508155109, Int.ofNat 637214607464, Int.negSucc 3701991403774, Int.ofNat 2930482743882,
    Int.ofNat 27350151542, Int.negSucc 2007213760850, Int.ofNat 1736870773171, Int.ofNat 64821204992, Int.negSucc 1275365932963, Int.ofNat 833165474610, Int.ofNat 251042638509, Int.negSucc 775464978940,
    Int.ofNat 300955886714, Int.ofNat 490467298651, Int.negSucc 238869441797, Int.negSucc 257801916690, Int.negSucc 22162754908, Int.ofNat 183545705160, Int.ofNat 275968788472, Int.negSucc 107544108868,
    Int.negSucc 350685157003, Int.ofNat 17471066516, Int.ofNat 345511644241, Int.ofNat 290206309229, Int.ofNat 88370996929, Int.negSucc 122662998873, Int.negSucc 217060750399, Int.negSucc 180637881404,
    Int.negSucc 117267023316, Int.negSucc 60219169533, Int.negSucc 24779078969, Int.negSucc 9462973821, Int.negSucc 2693355411, Int.negSucc 810127697, Int.negSucc 161646432, Int.negSucc 39288454
],
  [
    Int.negSucc 1151245455156691, Int.ofNat 2081977198372162, Int.negSucc 1458597390756774, Int.ofNat 543067971182453, Int.ofNat 493828189507757, Int.negSucc 1446473406688587, Int.ofNat 2113912549143837, Int.negSucc 2349897567023256,
    Int.ofNat 2110226786468546, Int.negSucc 1478138022630043, Int.ofNat 649437864420363, Int.ofNat 126993036026983, Int.negSucc 636506009707043, Int.ofNat 777713279743931, Int.negSucc 595210171098422, Int.ofNat 247253739838799,
    Int.ofNat 76219885476184, Int.negSucc 242711153692508, Int.ofNat 226864322540301, Int.negSucc 98853952094229, Int.negSucc 34273843624451, Int.ofNat 94836751802920, Int.negSucc 69586824573641, Int.ofNat 575762249880,
    Int.ofNat 54548929807550, Int.negSucc 61101982623264, Int.ofNat 23926611890906, Int.ofNat 25029577004895, Int.negSucc 51987908373280, Int.ofNat 43158409899823, Int.negSucc 9582966359010, Int.negSucc 24286364617881,
    Int.ofNat 37528819054158, Int.negSucc 25815919124084, Int.ofNat 813684147651, Int.ofNat 19294227785325, Int.negSucc 22737569768129, Int.ofNat 10961317458382, Int.ofNat 5086038178551, Int.negSucc 13529265765651,
    Int.ofNat 10547645199256, Int.negSucc 1067168486168, Int.negSucc 6434657707272, Int.ofNat 7007585071853, Int.negSucc 2226734389855, Int.negSucc 2778926944387, Int.ofNat 3943019315025, Int.negSucc 1594862908547,
    Int.negSucc 1183330990294, Int.ofNat 2080425190599, Int.negSucc 785763084453, Int.negSucc 623985869828, Int.ofNat 839717112138, Int.negSucc 359609821375, Int.negSucc 188400729804, Int.ofNat 355466228357,
    Int.negSucc 202980050516, Int.ofNat 127542994669, Int.ofNat 290101053955, Int.negSucc 455447575579, Int.negSucc 202337453973, Int.ofNat 526648678555, Int.ofNat 180725169400, Int.negSucc 347521754699,
    Int.negSucc 200523706115, Int.ofNat 123374465377, Int.ofNat 317844640910, Int.ofNat 287351156300, Int.ofNat 22457875166, Int.negSucc 174638340813, Int.negSucc 208620990491, Int.negSucc 171055908991,
    Int.negSucc 100369756893, Int.negSucc 47358643112, Int.negSucc 19882735963, Int.negSucc 6274971865, Int.negSucc 2046077564, Int.negSucc 444564161, Int.negSucc 116413350, Int.negSucc 16994811
],
  [
    Int.negSucc 724933467673467, Int.ofNat 1486879072889767, Int.negSucc 1579621837386091, Int.ofNat 1677109598303206, Int.negSucc 1709871652774459, Int.ofNat 1610172044435058, Int.negSucc 1337311327778192, Int.ofNat 898285742143064,
    Int.negSucc 357594566294168, Int.negSucc 174419591781403, Int.ofNat 573378564195842, Int.negSucc 746587573611638, Int.ofNat 671819866656328, Int.negSucc 411147311447589, Int.ofNat 87258227404661, Int.ofNat 168585745873283,
    Int.negSucc 273170531197392, Int.ofNat 223113490720030, Int.negSucc 85020110421599, Int.negSucc 47724466730481, Int.ofNat 107313743109482, Int.negSucc 81090184080735, Int.ofNat 7575105296003, Int.ofNat 56661896140888,
    Int.negSucc 72647622019065, Int.ofNat 38761967617134, Int.ofNat 15946215826455, Int.negSucc 54708847355067, Int.ofNat 56250386567178, Int.negSucc 25119046451543, Int.negSucc 15600523968222, Int.ofNat 40501926503828,
    Int.negSucc 37686829858819, Int.ofNat 13614108449938, Int.ofNat 13461737075691, Int.negSucc 26591112196642, Int.ofNat 20545464650840, Int.negSucc 3184889932560, Int.negSucc 11779548438020, Int.ofNat 15266005241412,
    Int.negSucc 7626864186672, Int.negSucc 2950334518508, Int.ofNat 8410985014820, Int.negSucc 6381713712404, Int.ofNat 313431082660, Int.ofNat 3989137200774, Int.negSucc 3968753921145, Int.ofNat 1040225393998,
    Int.ofNat 1832179140847, Int.negSucc 2274133512939, Int.ofNat 825322407122, Int.ofNat 844408074355, Int.negSucc 1394320780395, Int.ofNat 528733687298, Int.ofNat 595605673190, Int.negSucc 900039375422,
    Int.ofNat 254224925605, Int.ofNat 720587543424, Int.negSucc 502806176617, Int.negSucc 421218339445, Int.ofNat 344454387223, Int.ofNat 282752396079, Int.negSucc 14649669701, Int.negSucc 208732938322,
    Int.negSucc 209953545110, Int.ofNat 172265824385, Int.ofNat 401014632450, Int.ofNat 198411854550, Int.negSucc 48224016095, Int.negSucc 187287508967, Int.negSucc 216879235863, Int.negSucc 149706012191,
    Int.negSucc 82808248524, Int.negSucc 38459284029, Int.negSucc 13588479547, Int.negSucc 4810617026, Int.negSucc 1144418302, Int.negSucc 322816696, Int.negSucc 50888427, Int.negSucc 11674029
],
  [
    Int.ofNat 371546321079333, Int.negSucc 721789197844805, Int.ofNat 654402262299712, Int.negSucc 533069114603145, Int.ofNat 352054650905939, Int.negSucc 116446825010375, Int.negSucc 150790547725693, Int.ofNat 407302448135544,
    Int.negSucc 598571465014999, Int.ofNat 674188974357171, Int.negSucc 608221211515064, Int.ofNat 415548715988060, Int.negSucc 153589538222075, Int.negSucc 94292605068668, Int.ofNat 250802171527098, Int.negSucc 276714574802875,
    Int.ofNat 188001236379506, Int.negSucc 45947206524950, Int.negSucc 73991276377889, Int.ofNat 119889260851547, Int.negSucc 85597096133465, Int.ofNat 7543796320902, Int.ofNat 61231426143821, Int.negSucc 82235625001204,
    Int.ofNat 50595134787392, Int.ofNat 7744339008324, Int.negSucc 55294613598014, Int.ofNat 66252733504659, Int.negSucc 39221481042164, Int.negSucc 5369342901893, Int.ofNat 39965603255832, Int.negSucc 46770987639411,
    Int.ofNat 26279248005937, Int.ofNat 4983042854865, Int.negSucc 27027044754983, Int.ofNat 28491286138810, Int.negSucc 12498381252424, Int.negSucc 7273777028165, Int.ofNat 17738034837000, Int.negSucc 14051370803320,
    Int.ofNat 2117219271426, Int.ofNat 7957544088466, Int.negSucc 9787318306517, Int.ofNat 4106906969989, Int.ofNat 2849774313988, Int.negSucc 5619355086386, Int.ofNat 3288502635262, Int.ofNat 938370432034,
    Int.negSucc 3052439606033, Int.ofNat 2049445801240, Int.ofNat 470267377042, Int.negSucc 1755494825272, Int.ofNat 921716351979, Int.ofNat 402258625975, Int.negSucc 863455661429, Int.ofNat 338451833196,
    Int.ofNat 403094674423, Int.negSucc 230404324909, Int.negSucc 70040663945, Int.negSucc 134685377336, Int.ofNat 165154062, Int.ofNat 417243636681, Int.ofNat 29054666466, Int.negSucc 429514098162,
    Int.negSucc 70489677992, Int.ofNat 326891992120, Int.ofNat 318262407112, Int.ofNat 147868016694, Int.negSucc 94817500669, Int.negSucc 227418371043, Int.negSucc 196018803116, Int.negSucc 131476015390,
    Int.negSucc 68194141808, Int.negSucc 27309099640, Int.negSucc 10521167442, Int.negSucc 2758450568, Int.negSucc 838312651, Int.negSucc 143287144, Int.negSucc 35261658, Int.negSucc 3624677
],
  [
    Int.ofNat 165925843237820, Int.negSucc 344331308432382, Int.ofNat 379964720970894, Int.negSucc 433083772519240, Int.ofNat 492792281645049, Int.negSucc 542701150963594, Int.ofNat 562142975177382, Int.negSucc 531003682726246,
    Int.ofNat 436739113265382, Int.negSucc 282577873179869, Int.ofNat 91829082221846, Int.ofNat 94434431422597, Int.negSucc 229225366580620, Int.ofNat 276995230226371, Int.negSucc 230257269325812, Int.ofNat 115687615152579,
    Int.ofNat 14935890857236, Int.negSucc 106757478677190, Int.ofNat 126806577421547, Int.negSucc 78060141979236, Int.negSucc 3926005941998, Int.ofNat 72025783596903, Int.negSucc 91874285693094, Int.ofNat 59078098718091,
    Int.ofNat 2620364740429, Int.negSucc 56627852252613, Int.ofNat 75024240314286, Int.negSucc 52385134832644, Int.ofNat 5787111404625, Int.ofNat 36659903872446, Int.negSucc 53143039244914, Int.ofNat 38582927313761,
    Int.negSucc 6043935676517, Int.negSucc 23338592765707, Int.ofNat 33554971348890, Int.negSucc 22192918776932, Int.ofNat 459831480723, Int.ofNat 16372834507489, Int.negSucc 18822775447761, Int.ofNat 8705416100074,
    Int.ofNat 4350517923973, Int.negSucc 10829861245895, Int.ofNat 8020973290187, Int.negSucc 487964642436, Int.negSucc 5133236917388, Int.ofNat 5150610927511, Int.negSucc 1317510050335, Int.negSucc 2127540080838,
    Int.ofNat 2852695159773, Int.negSucc 1000600533043, Int.negSucc 933564107650, Int.ofNat 1309063356725, Int.negSucc 643342296438, Int.negSucc 256916406026, Int.ofNat 714308429105, Int.negSucc 477515111661,
    Int.negSucc 6691821824, Int.ofNat 621995655512, Int.negSucc 498433111530, Int.negSucc 427405197163, Int.ofNat 588181479735, Int.ofNat 285311169868, Int.negSucc 335642627887, Int.negSucc 225083411220,
    Int.ofNat 50907978808, Int.ofNat 294296936237, Int.ofNat 346132762739, Int.ofNat 61990354605, Int.negSucc 171324731264, Int.negSucc 217126817167, Int.negSucc 187219935872, Int.negSucc 110111441610,
    Int.negSucc 50806452145, Int.negSucc 21373570104, Int.negSucc 6225206599, Int.negSucc 2039313189, Int.negSucc 379752092, Int.negSucc 100187605, Int.negSucc 11077424, Int.negSucc 2391244
]
]

private def c2_LHA_3_r3_e0_p3 : List (List Int) := [
  [
    Int.negSucc 202798997495535, Int.ofNat 401636034325338, Int.negSucc 388652991062146, Int.ofNat 363311461856129, Int.negSucc 321046533817651, Int.ofNat 257359865090621, Int.negSucc 170332521721155, Int.ofNat 63293023152934,
    Int.ofNat 52949415396348, Int.negSucc 159928902193940, Int.ofNat 235013258929720, Int.negSucc 258022528328580, Int.ofNat 220354980773147, Int.negSucc 131092051446624, Int.ofNat 18157373529758, Int.ofNat 80571303004078,
    Int.negSucc 130890655554999, Int.ofNat 118221039909808, Int.negSucc 54078970017851, Int.negSucc 27738443667708, Int.ofNat 87783025852207, Int.negSucc 99255968794988, Int.ofNat 60857531457660, Int.ofNat 4239889461573,
    Int.negSucc 61646334434469, Int.ofNat 83694490785232, Int.negSucc 63199503374220, Int.ofNat 14886231717088, Int.ofNat 33849555705552, Int.negSucc 58575701685574, Int.ofNat 50065385969312, Int.negSucc 17659568275353,
    Int.negSucc 17841203724096, Int.ofNat 36812762877493, Int.negSucc 31791770654845, Int.ofNat 10116480625322, Int.ofNat 12434800593236, Int.negSucc 22177929262964, Int.ofNat 16193169450525, Int.negSucc 1641501814685,
    Int.negSucc 10026648928613, Int.ofNat 11888183978105, Int.negSucc 5412969939146, Int.negSucc 2957123494192, Int.ofNat 6729949370739, Int.negSucc 4541034600766, Int.negSucc 166293155406, Int.ofNat 3402415438262,
    Int.negSucc 3023390377034, Int.ofNat 431150050454, Int.ofNat 1739717495770, Int.negSucc 1897684383274, Int.ofNat 319378409756, Int.ofNat 1095361646309, Int.negSucc 1105016039262, Int.ofNat 84901224537,
    Int.ofNat 921909262782, Int.negSucc 513174420483, Int.negSucc 473991704294, Int.ofNat 338502706966, Int.ofNat 234699763269, Int.ofNat 61158652687, Int.negSucc 134329510473, Int.negSucc 299087699437,
    Int.ofNat 111612176759, Int.ofNat 439463781831, Int.ofNat 231706982230, Int.negSucc 30541198577, Int.negSucc 186125995280, Int.negSucc 233908226061, Int.negSucc 160204410506, Int.negSucc 87151691647,
    Int.negSucc 40234630591, Int.negSucc 13147110075, Int.negSucc 4646794492, Int.negSucc 948009621, Int.negSucc 268012468, Int.negSucc 31990744, Int.negSucc 7380039, Int.negSucc 400091
],
  [
    Int.negSucc 4122369796681, Int.ofNat 14355316516074, Int.negSucc 32314286487806, Int.ofNat 61324906336085, Int.negSucc 99199594859730, Int.ofNat 142205270960151, Int.negSucc 184036175363907, Int.ofNat 216314808809734,
    Int.negSucc 229179307602415, Int.ofNat 214159492857520, Int.negSucc 167212383434110, Int.ofNat 92582509596638, Int.negSucc 4036594264846, Int.negSucc 76793172740206, Int.ofNat 126874409360392, Int.negSucc 130395009527166,
    Int.ofNat 86793492691013, Int.negSucc 13193534356446, Int.negSucc 60752711276430, Int.ofNat 104853513211252, Int.negSucc 101608516203016, Int.ofNat 54635095646709, Int.ofNat 13160853951256, Int.negSucc 70167604343195,
    Int.ofNat 91563255284624, Int.negSucc 70415762464277, Int.ofNat 20357334188019, Int.ofNat 32426168472770, Int.negSucc 62910978327183, Int.ofNat 59139795149373, Int.negSucc 27735826926247, Int.negSucc 11866700560958,
    Int.ofNat 38061979712043, Int.negSucc 39337652749237, Int.ofNat 19431396409009, Int.ofNat 6969635425196, Int.negSucc 23332063557990, Int.ofNat 22351091310006, Int.negSucc 8206134239079, Int.negSucc 7439914562927,
    Int.ofNat 14206037204224, Int.negSucc 9977769603988, Int.ofNat 227316314927, Int.ofNat 6905841593383, Int.negSucc 7094073681537, Int.ofNat 2106511062371, Int.ofNat 2973523322769, Int.negSucc 4159306702349,
    Int.ofNat 1792625834030, Int.ofNat 1347899155226, Int.negSucc 2351179331745, Int.ofNat 880201987204, Int.ofNat 735430183458, Int.negSucc 1058350469068, Int.ofNat 398189509378, Int.ofNat 408965079372,
    Int.negSucc 360553807463, Int.ofNat 102733601079, Int.negSucc 125428460363, Int.negSucc 195121964568, Int.ofNat 499416182490, Int.ofNat 156972183183, Int.negSucc 498626831384, Int.negSucc 122927976164,
    Int.ofNat 335839790866, Int.ofNat 327837690883, Int.ofNat 177220470862, Int.negSucc 85419673493, Int.negSucc 245086140565, Int.negSucc 206313119860, Int.negSucc 136987876732, Int.negSucc 69923918312,
    Int.negSucc 25955578466, Int.negSucc 9912500704, Int.negSucc 2230239502, Int.negSucc 675493472, Int.negSucc 87404449, Int.negSucc 21527467, Int.negSucc 1250245, Int.negSucc 253373
],
  [
    Int.ofNat 96399052962958, Int.negSucc 193123719513462, Int.ofNat 193498100660783, Int.negSucc 192453717348068, Int.ofNat 187446031341893, Int.negSucc 175412319810969, Int.ofNat 153065065407196, Int.negSucc 118059309025700,
    Int.ofNat 70100024047184, Int.negSucc 12376442715390, Int.negSucc 47660772002290, Int.ofNat 98868495388257, Int.negSucc 128531022582038, Int.ofNat 126784130570590, Int.negSucc 90787919734647, Int.ofNat 28640027526937,
    Int.ofNat 41825636565631, Int.negSucc 97080112399119, Int.ofNat 117488936151088, Int.negSucc 94832363230824, Int.ofNat 37936439382946, Int.ofNat 30740302628375, Int.negSucc 83471492724718, Int.ofNat 99610528138015,
    Int.negSucc 74714070007996, Int.ofNat 21999327631857, Int.ofNat 33440489128813, Int.negSucc 67437951831307, Int.ofNat 67009424913447, Int.negSucc 36658419428334, Int.negSucc 5511753683806, Int.ofNat 37593008297661,
    Int.negSucc 45115279749525, Int.ofNat 28410059064474, Int.negSucc 315989810983, Int.negSucc 21750039874979, Int.ofNat 26702985231241, Int.negSucc 15190871308472, Int.negSucc 2376848636730, Int.ofNat 13982306663847,
    Int.negSucc 13752204654699, Int.ofNat 4759699010247, Int.ofNat 4702873209181, Int.negSucc 8282766841192, Int.ofNat 5026864560852, Int.ofNat 795152909055, Int.negSucc 4027150680360, Int.ofNat 3382765659674,
    Int.negSucc 403982543429, Int.negSucc 1880358887522, Int.ofNat 1842866352976, Int.negSucc 535802456557, Int.negSucc 704823015961, Int.ofNat 1113223447963, Int.negSucc 512793146225, Int.negSucc 312634317239,
    Int.ofNat 887954136436, Int.negSucc 449920492684, Int.negSucc 642783782625, Int.ofNat 657844295867, Int.ofNat 369723970400, Int.negSucc 375039928773, Int.negSucc 222362568944, Int.ofNat 32928150980,
    Int.ofNat 275220855521, Int.ofNat 384970384195, Int.ofNat 74031304059, Int.negSucc 190446549283, Int.negSucc 227374457120, Int.negSucc 195348715984, Int.negSucc 111557619193, Int.negSucc 47816050256,
    Int.negSucc 19774362131, Int.negSucc 4945452855, Int.negSucc 1604714312, Int.negSucc 226153366, Int.negSucc 59418659, Int.negSucc 3708606, Int.negSucc 800661, Int.ofNat 0
],
  [
    Int.negSucc 26547142098393, Int.ofNat 50345802729622, Int.negSucc 41785271137791, Int.ofNat 27538994694874, Int.negSucc 7380538899454, Int.negSucc 17895346605672, Int.ofNat 47092937439780, Int.negSucc 77117329075124,
    Int.ofNat 103883809687403, Int.negSucc 121430223653975, Int.ofNat 124038220551633, Int.negSucc 106788316446643, Int.ofNat 68908223576898, Int.negSucc 14597980612398, Int.negSucc 45347073451320, Int.ofNat 96111200619469,
    Int.negSucc 122273322798759, Int.ofNat 113978217575346, Int.negSucc 71552930269327, Int.ofNat 7291815354477, Int.ofNat 57499068098710, Int.negSucc 100292094024481, Int.ofNat 105864027633753, Int.negSucc 73446588873885,
    Int.ofNat 17070232167641, Int.ofNat 39728640304111, Int.negSucc 74228819969487, Int.ofNat 74303010014509, Int.negSucc 43493189852266, Int.negSucc 1186734987293, Int.ofNat 37862401112002, Int.negSucc 50672433406729,
    Int.ofNat 36984728180762, Int.negSucc 7830499570528, Int.negSucc 19189906645995, Int.ofNat 30355849837844, Int.negSucc 22426567847907, Int.ofNat 3955027658719, Int.ofNat 12276822382445, Int.negSucc 17146864011866,
    Int.ofNat 10183619739493, Int.ofNat 1121393436592, Int.negSucc 8625191339397, Int.ofNat 8348564163173, Int.negSucc 2438263860006, Int.negSucc 3292700523214, Int.ofNat 5084074715406, Int.negSucc 2661273945731,
    Int.negSucc 1033686628584, Int.ofNat 2867848832476, Int.negSucc 1952762356881, Int.negSucc 377934539442, Int.ofNat 1721140079782, Int.negSucc 1131098491384, Int.negSucc 254822022508, Int.ofNat 1163052203470,
    Int.negSucc 524032292118, Int.negSucc 586606563285, Int.ofNat 435796647541, Int.ofNat 203061544160, Int.ofNat 40431733372, Int.negSucc 61572987736, Int.negSucc 341278703092, Int.ofNat 76198259045,
    Int.ofNat 489786054385, Int.ofNat 240192910526, Int.negSucc 50777092617, Int.negSucc 198250356013, Int.negSucc 248452402457, Int.negSucc 161953601588, Int.negSucc 81967199304, Int.negSucc 36824023098,
    Int.negSucc 10335567031, Int.negSucc 3593765784, Int.negSucc 554626981, Int.negSucc 155336075, Int.negSucc 10456250, Int.negSucc 2401983, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 51987269073369, Int.ofNat 105038028296535, Int.negSucc 107951200108282, Int.ofNat 112009117526869, Int.negSucc 115904679115334, Int.ofNat 117834935581087, Int.negSucc 115462420648655, Int.ofNat 106232598706753,
    Int.negSucc 87799267048893, Int.ofNat 58802563014056, Int.negSucc 19801690548381, Int.negSucc 25887604003576, Int.ofNat 71792516485981, Int.negSucc 108916503526860, Int.ofNat 127594598677134, Int.negSucc 120439254234454,
    Int.ofNat 85722013093724, Int.negSucc 29442836068528, Int.negSucc 34545596688067, Int.ofNat 88236889104975, Int.negSucc 114822785725325, Int.ofNat 105620852503832, Int.negSucc 63746039954591, Int.ofNat 4311655923788,
    Int.ofNat 50971719956068, Int.negSucc 82245454393305, Int.ofNat 79263195798320, Int.negSucc 46358458636081, Int.negSucc 416383203474, Int.ofNat 39700079055511, Int.negSucc 55420443808532, Int.ofNat 43667676829958,
    Int.negSucc 13725515199994, Int.negSucc 16821564619861, Int.ofNat 32870469418963, Int.negSucc 28426315361853, Int.ofNat 9818494886358, Int.ofNat 9818680984722, Int.negSucc 19215687296899, Int.ofNat 14894549075558,
    Int.negSucc 2706136759547, Int.negSucc 7931409484284, Int.ofNat 10610122150608, Int.negSucc 5508425382731, Int.negSucc 1879113839376, Int.ofNat 5844922252001, Int.negSucc 4347044183105, Int.ofNat 167326217768,
    Int.ofNat 2906440838142, Int.negSucc 2779143217469, Int.ofNat 299088905320, Int.ofNat 1490511207406, Int.negSucc 1303281816926, Int.ofNat 232647090642, Int.ofNat 669658669473, Int.negSucc 567070631930,
    Int.ofNat 115314766533, Int.ofNat 39538309117, Int.negSucc 345304981524, Int.ofNat 501058689322, Int.ofNat 274843877698, Int.negSucc 574364523501, Int.negSucc 152988166531, Int.ofNat 400617770071,
    Int.ofNat 330538749375, Int.ofNat 162376596821, Int.negSucc 101938326401, Int.negSucc 272691280269, Int.negSucc 210864739988, Int.negSucc 130186398945, Int.negSucc 63836227465, Int.negSucc 20348802792,
    Int.negSucc 7585871624, Int.negSucc 1290112201, Int.negSucc 384941439, Int.negSucc 28055138, Int.negSucc 6850101, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 35365406900080, Int.negSucc 69104802431268, Int.ofNat 64256319019392, Int.negSucc 55633124515968, Int.ofNat 42884133997303, Int.negSucc 25315425926969, Int.ofNat 2913871235389, Int.ofNat 24132782168320,
    Int.negSucc 54167685983810, Int.ofNat 84717926281556, Int.negSucc 111353386514347, Int.ofNat 129136154095502, Int.negSucc 132322761698191, Int.ofNat 117073627393494, Int.negSucc 81995381755364, Int.ofNat 30897984717373,
    Int.ofNat 27795211152188, Int.negSucc 81249086867404, Int.ofNat 115974134363662, Int.negSucc 121708306692455, Int.ofNat 95605957942675, Int.negSucc 44757664125538, Int.negSucc 15678859995727, Int.ofNat 66120820526873,
    Int.negSucc 90598901153415, Int.ofNat 81840520083674, Int.negSucc 45449353968615, Int.negSucc 2760979773469, Int.ofNat 42967054800703, Int.negSucc 59609798728921, Int.ofNat 48718830455183, Int.negSucc 18478281505627,
    Int.negSucc 14414340190753, Int.ofNat 34090307400295, Int.negSucc 33073209608299, Int.ofNat 15527540961996, Int.ofNat 6199131313460, Int.negSucc 19424879697320, Int.ofNat 18551213442588, Int.negSucc 7178242401362,
    Int.negSucc 5536900770045, Int.ofNat 11303780476082, Int.negSucc 8385464618060, Int.ofNat 892182489704, Int.ofNat 5071673621158, Int.negSucc 5586673799659, Int.ofNat 2181507479496, Int.ofNat 1645426574310,
    Int.negSucc 3129327122417, Int.ofNat 1735833672882, Int.ofNat 379607303803, Int.negSucc 1442430313051, Int.ofNat 1241515762735, Int.negSucc 140328559610, Int.negSucc 762160799103, Int.ofNat 997935060067,
    Int.negSucc 249597719453, Int.negSucc 872599053904, Int.ofNat 723067188157, Int.ofNat 490437475266, Int.negSucc 499151023946, Int.negSucc 228340206627, Int.ofNat 103162038527, Int.ofNat 274063628139,
    Int.ofNat 393137956066, Int.ofNat 53610128369, Int.negSucc 238693725273, Int.negSucc 239862700398, Int.negSucc 190309808215, Int.negSucc 102587771596, Int.negSucc 37707743473, Int.negSucc 15084471146,
    Int.negSucc 2847825354, Int.negSucc 904840456, Int.negSucc 71712999, Int.negSucc 18593131, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 37739318513772, Int.negSucc 77116082927304, Int.ofNat 82192083073546, Int.negSucc 90121924546639, Int.ofNat 100537659271373, Int.negSucc 112178365949035, Int.ofNat 123747170097680, Int.negSucc 132952022448466,
    Int.ofNat 137370148584104, Int.negSucc 133971859188398, Int.ofNat 120181149011827, Int.negSucc 94179135053678, Int.ofNat 56052161078663, Int.negSucc 8551371729219, Int.negSucc 42641632260868, Int.ofNat 88984493432610,
    Int.negSucc 121065824423682, Int.ofNat 130381070270450, Int.negSucc 112985106602551, Int.ofNat 70998621855299, Int.negSucc 14035361130460, Int.negSucc 43221787030457, Int.ofNat 84660767307215, Int.negSucc 98308871613615,
    Int.ofNat 80913728616394, Int.negSucc 39623083641476, Int.negSucc 9866120597520, Int.ofNat 49266406338233, Int.negSucc 64801058248964, Int.ofNat 52862578428099, Int.negSucc 21574517931416, Int.negSucc 13308154004936,
    Int.ofNat 35918807797538, Int.negSucc 37580992736578, Int.ofNat 21159323464126, Int.ofNat 2281048236063, Int.negSucc 19250474231174, Int.ofNat 22026684149569, Int.negSucc 12215142637795, Int.negSucc 2173702326498,
    Int.ofNat 11468378880182, Int.negSucc 11428867861975, Int.ofNat 4491172361426, Int.ofNat 3494578975551, Int.negSucc 6839626378339, Int.ofNat 4731359894434, Int.negSucc 60391766872, Int.negSucc 3362373078521,
    Int.ofNat 3401196711260, Int.negSucc 935504984395, Int.negSucc 1634625757492, Int.ofNat 2213698045079, Int.negSucc 725566702752, Int.negSucc 887196496271, Int.ofNat 1409507262380, Int.negSucc 394506088342,
    Int.negSucc 868719484898, Int.ofNat 619271396767, Int.ofNat 287289066491, Int.negSucc 123987193717, Int.negSucc 28902651699, Int.negSucc 300746047562, Int.ofNat 70258784905, Int.ofNat 548061992337,
    Int.ofNat 223341274711, Int.negSucc 122299566962, Int.negSucc 225400747449, Int.negSucc 253310214320, Int.negSucc 151862045116, Int.negSucc 65670608932, Int.negSucc 28228338872, Int.negSucc 5967831486,
    Int.negSucc 2018424876, Int.negSucc 174811698, Int.negSucc 48085685, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 70088486085379, Int.ofNat 139880282357092, Int.negSucc 138874018447926, Int.ofNat 136595144728926, Int.negSucc 132271735134971, Int.ofNat 124763371259531, Int.negSucc 112867973646656, Int.ofNat 95321507743762,
    Int.negSucc 71240964587716, Int.ofNat 40374726084499, Int.negSucc 3607743377875, Int.negSucc 36676054043097, Int.ofNat 76476753325958, Int.negSucc 110240808644636, Int.ofNat 131861836688734, Int.negSucc 135659986658738,
    Int.ofNat 118531541019548, Int.negSucc 81101693066598, Int.ofNat 29207307835309, Int.ofNat 26958022128126, Int.negSucc 74492200831429, Int.ofNat 101399502994115, Int.negSucc 100590305976186, Int.ofNat 72483984941203,
    Int.negSucc 26398784200128, Int.negSucc 22781370846435, Int.ofNat 58554277556880, Int.negSucc 69768201105333, Int.ofNat 54484387133091, Int.negSucc 21011178509460, Int.negSucc 15114102860994, Int.ofNat 38967366087699,
    Int.negSucc 41575460416882, Int.ofNat 25152997394981, Int.negSucc 304245715829, Int.negSucc 19553485000066, Int.ofNat 25086070843710, Int.negSucc 16390894240267, Int.ofNat 832086244767, Int.ofNat 11421341541811,
    Int.negSucc 13946753685558, Int.ofNat 7580429345827, Int.ofNat 1807344893613, Int.negSucc 7516749548453, Int.ofNat 6780645987011, Int.negSucc 1601297642338, Int.negSucc 3157469103920, Int.ofNat 4294399784825,
    Int.negSucc 2003993210579, Int.negSucc 1288627674418, Int.ofNat 2486000012768, Int.negSucc 1139847198822, Int.negSucc 483677845390, Int.ofNat 1169785766692, Int.negSucc 628957836515, Int.negSucc 197779718710,
    Int.ofNat 360367725678, Int.negSucc 345825430918, Int.ofNat 351231873103, Int.ofNat 369312965037, Int.negSucc 622159487251, Int.negSucc 175093595943, Int.ofNat 531211161450, Int.ofNat 330823895954,
    Int.ofNat 79180644294, Int.negSucc 147902781147, Int.negSucc 301270232612, Int.negSucc 204998252168, Int.negSucc 107245947594, Int.negSucc 49632507895, Int.negSucc 11874510445, Int.negSucc 4274103844,
    Int.negSucc 406754425, Int.negSucc 118611358, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 25827255438437, Int.negSucc 49716713251020, Int.ofNat 44175515009840, Int.negSucc 34585268541026, Int.ofNat 21130140481124, Int.negSucc 3457926817741, Int.negSucc 17900263518288, Int.ofNat 42592204260715,
    Int.negSucc 69040607631295, Int.ofNat 95458240021872, Int.negSucc 118728090542266, Int.ofNat 135538822581370, Int.negSucc 141986271515482, Int.ofNat 134932499752169, Int.negSucc 112561251187695, Int.ofNat 75484395866355,
    Int.negSucc 27654271588178, Int.negSucc 24121302652878, Int.ofNat 70216157825349, Int.negSucc 101290952157122, Int.ofNat 109549574144879, Int.negSucc 92852841766286, Int.ofNat 54898484623821, Int.negSucc 6173576254029,
    Int.negSucc 39394868920743, Int.ofNat 68434101249462, Int.negSucc 72553727464290, Int.ofNat 52445861542204, Int.negSucc 16871472235852, Int.negSucc 19307835260392, Int.ofNat 42270488269797, Int.negSucc 44284672425640,
    Int.ofNat 27268299230399, Int.negSucc 1593566829301, Int.negSucc 19686353617605, Int.ofNat 27093674105027, Int.negSucc 19420015266834, Int.ofNat 3530458396349, Int.ofNat 10456098697408, Int.negSucc 15288690211955,
    Int.ofNat 10095507025687, Int.negSucc 344732207582, Int.negSucc 6899964919978, Int.ofNat 7962870816859, Int.negSucc 3431300843208, Int.negSucc 1952280244604, Int.ofNat 4277368761186, Int.negSucc 3090127258126,
    Int.ofNat 20077300127, Int.ofNat 2040812108890, Int.negSucc 1819261204979, Int.ofNat 564703580386, Int.ofNat 691594466860, Int.negSucc 1116779024972, Int.ofNat 730488120108, Int.ofNat 175569459873,
    Int.negSucc 1038290567932, Int.ofNat 675513575675, Int.ofNat 682054201314, Int.negSucc 686220028554, Int.negSucc 281677800276, Int.ofNat 298196561754, Int.ofNat 300351482914, Int.ofNat 332165465083,
    Int.negSucc 5822333625, Int.negSucc 308293529810, Int.negSucc 248072177172, Int.negSucc 163676162725, Int.negSucc 81789841427, Int.negSucc 22433648433, Int.negSucc 8592293678, Int.negSucc 904174865,
    Int.negSucc 279310619, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 46868593660277, Int.negSucc 95237339246403, Int.ofNat 99534322908168, Int.negSucc 106417797963020, Int.ofNat 115198051851918, Int.negSucc 125135165337996, Int.ofNat 134845863321984, Int.negSucc 142911445245566,
    Int.ofNat 147191757920215, Int.negSucc 145798739766524, Int.ofNat 136415078239771, Int.negSucc 117756290860066, Int.ofNat 88935911635955, Int.negSucc 51218666918314, Int.ofNat 7184114997351, Int.ofNat 37974874688084,
    Int.negSucc 78019964526611, Int.ofNat 105753454863741, Int.negSucc 115372122025830, Int.ofNat 103827463432252, Int.negSucc 72492032662905, Int.ofNat 27867266847199, Int.ofNat 19760623085257, Int.negSucc 58170224057030,
    Int.ofNat 77413675169761, Int.negSucc 72664574906447, Int.ofNat 46733545265711, Int.negSucc 9413667056534, Int.negSucc 25772388758932, Int.ofNat 46460269553646, Int.negSucc 46455085346822, Int.ofNat 28366046928507,
    Int.negSucc 1850719852941, Int.negSucc 20269795268432, Int.ofNat 28938033688886, Int.negSucc 22351863372984, Int.ofNat 6291489779581, Int.ofNat 9086202400838, Int.negSucc 16225071685481, Int.ofNat 12862874989408,
    Int.negSucc 3125800624443, Int.negSucc 5655599402023, Int.ofNat 8942185341166, Int.negSucc 5853298428475, Int.negSucc 30780180957, Int.ofNat 4109956812635, Int.negSucc 4466491123964, Int.ofNat 1769253083266,
    Int.ofNat 1415254853350, Int.negSucc 2754707501747, Int.ofNat 1785672116801, Int.ofNat 386949254614, Int.negSucc 1635453188299, Int.ofNat 1341351141119, Int.ofNat 80071221272, Int.negSucc 1289490354916,
    Int.ofNat 745238531126, Int.ofNat 589113123644, Int.negSucc 448413555872, Int.negSucc 102435502889, Int.negSucc 100158494496, Int.ofNat 108063562057, Int.ofNat 563997472582, Int.ofNat 171091034946,
    Int.negSucc 246295546502, Int.negSucc 260489912826, Int.negSucc 232242606175, Int.negSucc 125855503314, Int.negSucc 40230279227, Int.negSucc 16396103319, Int.negSucc 1921630650, Int.negSucc 628448892,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 75460310298627, Int.ofNat 150654646453255, Int.negSucc 149763231523850, Int.ofNat 147814398716682, Int.negSucc 144200370837602, Int.ofNat 138057222979874, Int.negSucc 128420676057793, Int.ofNat 114312264226709,
    Int.negSucc 94888443278816, Int.ofNat 69774030386763, Int.negSucc 39156779943514, Int.ofNat 4319488971116, Int.ofNat 32511504034048, Int.negSucc 67734677016548, Int.ofNat 97094270086353, Int.negSucc 115805287895778,
    Int.ofNat 119940675950240, Int.negSucc 107211159004048, Int.ofNat 78254318614142, Int.negSucc 37252027974674, Int.negSucc 8503857112438, Int.ofNat 49365419156094, Int.negSucc 76280510795069, Int.ofNat 82615841917753,
    Int.negSucc 67372741885296, Int.ofNat 35475344045966, Int.ofNat 2916829287342, Int.negSucc 35280963053123, Int.ofNat 51790633794229, Int.negSucc 47807245679123, Int.ofNat 27295286709710, Int.ofNat 235374687441,
    Int.negSucc 22775015121337, Int.ofNat 31442055595749, Int.negSucc 24854687333806, Int.ofNat 8128452362445, Int.ofNat 8775525501208, Int.negSucc 17606193837204, Int.ofNat 15539921394865, Int.negSucc 5596970473605,
    Int.negSucc 4884581814755, Int.ofNat 10048659772344, Int.negSucc 8063045204237, Int.ofNat 1705181525431, Int.ofNat 4093329763222, Int.negSucc 5704543906822, Int.ofNat 3089495472148, Int.ofNat 881898761217,
    Int.negSucc 3289911170322, Int.ofNat 2600253023954, Int.ofNat 102205997641, Int.negSucc 1716636687685, Int.ofNat 1464979490058, Int.negSucc 165070188529, Int.negSucc 893092934624, Int.ofNat 681526445275,
    Int.negSucc 5825911577, Int.negSucc 35801875578, Int.ofNat 348485922819, Int.negSucc 520149865076, Int.negSucc 175780751235, Int.ofNat 681010070304, Int.ofNat 319113076320, Int.negSucc 96059625679,
    Int.negSucc 219845846985, Int.negSucc 303890170113, Int.negSucc 179816344472, Int.negSucc 68443217187, Int.negSucc 29685840046, Int.negSucc 3907472837, Int.negSucc 1352117315, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 35591922954265, Int.negSucc 69591742577883, Int.ofNat 64881394585964, Int.negSucc 56837648481185, Int.ofNat 45414336473762, Int.negSucc 30446458268520, Int.ofNat 12047190294328, Int.ofNat 9468033989518,
    Int.negSucc 33364357565858, Int.ofNat 58302632864295, Int.negSucc 82511290813081, Int.ofNat 103377279831332, Int.negSucc 118286184199594, Int.ofNat 124089995957733, Int.negSucc 118776981231576, Int.ofNat 100804135814837,
    Int.negSucc 71258094763053, Int.ofNat 32708514347944, Int.ofNat 9197376086511, Int.negSucc 47810055003707, Int.ofNat 75605616537171, Int.negSucc 86736608120462, Int.ofNat 78692577037001, Int.negSucc 53191399683327,
    Int.ofNat 17319187605402, Int.ofNat 19429015661560, Int.negSucc 46138615227110, Int.ofNat 55735130462959, Int.negSucc 46236420517022, Int.ofNat 22574044152700, Int.ofNat 5269335840775, Int.negSucc 26641770129171,
    Int.ofNat 33689059545316, Int.negSucc 25655369635845, Int.ofNat 8147476448873, Int.ofNat 9538159630392, Int.negSucc 18978898550280, Int.ofNat 17147824618067, Int.negSucc 7067411736617, Int.negSucc 4410407271597,
    Int.ofNat 10729435168060, Int.negSucc 9343397912006, Int.ofNat 3001739256654, Int.ofNat 3621558936281, Int.negSucc 6203506751329, Int.ofNat 3927177133435, Int.ofNat 104490296411, Int.negSucc 2948801898043,
    Int.ofNat 2962236250370, Int.negSucc 649302430910, Int.negSucc 1146957559895, Int.ofNat 1456937806439, Int.negSucc 777190368447, Int.negSucc 131787011505, Int.ofNat 693355133598, Int.negSucc 843816436283,
    Int.ofNat 337931376272, Int.ofNat 847868003317, Int.negSucc 788668306369, Int.negSucc 390627219383, Int.ofNat 606887253406, Int.ofNat 357615215983, Int.ofNat 139097810998, Int.negSucc 111682904868,
    Int.negSucc 361719836016, Int.negSucc 236420554394, Int.negSucc 110362916802, Int.negSucc 50954685909, Int.negSucc 7607047489, Int.negSucc 2783770943, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 31106860123465, Int.negSucc 63685358405395, Int.ofNat 67599302885471, Int.negSucc 74178980562848, Int.ofNat 82607356625872, Int.negSucc 92728951034783, Int.ofNat 103267677375689, Int.negSucc 113531792331311,
    Int.ofNat 121703152553975, Int.negSucc 126565643003500, Int.ofNat 126038331519039, Int.negSucc 118890699052545, Int.ofNat 103722791782723, Int.negSucc 80461602463776, Int.ofNat 49868143161074, Int.negSucc 14327128597523,
    Int.negSucc 22310951274631, Int.ofNat 55289496717224, Int.negSucc 79093911314316, Int.ofNat 89526377684790, Int.negSucc 83750514156906, Int.ofNat 62755056336471, Int.negSucc 30444671343556, Int.negSucc 5644967043561,
    Int.ofNat 36834184122684, Int.negSucc 55215248652976, Int.ofNat 56252912802489, Int.negSucc 40825517672970, Int.ofNat 14855864344201, Int.ofNat 12143144380153, Int.negSucc 30641229212912, Int.ofNat 34946097968955,
    Int.negSucc 25023204277910, Int.ofNat 6884412554573, Int.ofNat 10571697755779, Int.negSucc 19954498538474, Int.ofNat 18065486469066, Int.negSucc 8045151465716, Int.negSucc 3612264265291, Int.ofNat 10821898522038,
    Int.negSucc 10271864230719, Int.ofNat 4392888900291, Int.ofNat 2434630984805, Int.negSucc 6147082405865, Int.ofNat 4958813511620, Int.negSucc 1211511736217, Int.negSucc 2137630232748, Int.ofNat 3309707681696,
    Int.negSucc 1930899411360, Int.negSucc 239664508653, Int.ofNat 1702181435547, Int.negSucc 1643818491628, Int.ofNat 491478228401, Int.ofNat 838695285965, Int.negSucc 1463698520588, Int.ofNat 535571735676,
    Int.ofNat 1066281336802, Int.negSucc 800965492795, Int.negSucc 355557803763, Int.ofNat 326333375283, Int.ofNat 226756926540, Int.ofNat 423115406258, Int.ofNat 57915442451, Int.negSucc 381779015415,
    Int.negSucc 281749109802, Int.negSucc 168423795089, Int.negSucc 82809356390, Int.negSucc 14187050393, Int.negSucc 5488005573, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 64824809366310, Int.ofNat 129731474939396, Int.negSucc 129793550092363, Int.ofNat 129628401658354, Int.negSucc 128655501047463, Int.ofNat 126329495274627, Int.negSucc 121743228338853, Int.ofNat 114186369740424,
    Int.negSucc 102690467539728, Int.ofNat 86798516399203, Int.negSucc 66055309969170, Int.ofNat 40949163729072, Int.negSucc 12321728441427, Int.negSucc 17745316909532, Int.ofNat 46681737707477, Int.negSucc 71006313762838,
    Int.ofNat 87278782885026, Int.negSucc 92467642113514, Int.ofNat 84830785895180, Int.negSucc 64820783287034, Int.ofNat 35150188788765, Int.negSucc 1208490963308, Int.negSucc 30337070514447, Int.ofNat 52574731520447,
    Int.negSucc 60429667478504, Int.ofNat 52556714954394, Int.negSucc 31519777607342, Int.ofNat 4427234237857, Int.ofNat 20425618983606, Int.negSucc 35038302646165, Int.ofNat 35551571670131, Int.negSucc 23477089263929,
    Int.ofNat 4538975465670, Int.ofNat 12496138555860, Int.negSucc 21292429681616, Int.ofNat 19191780029036, Int.negSucc 8841791427221, Int.negSucc 3145277902251, Int.ofNat 11166378273495, Int.negSucc 11632158420107,
    Int.ofNat 5976841639559, Int.ofNat 1370876910939, Int.negSucc 6285708491578, Int.ofNat 6367227268059, Int.negSucc 2682464738813, Int.negSucc 1634666568690, Int.ofNat 3886003640276, Int.negSucc 3146559694566,
    Int.ofNat 496062217232, Int.ofNat 2082684525913, Int.negSucc 2353763583806, Int.ofNat 752277764203, Int.ofNat 923933315534, Int.negSucc 1557118384925, Int.ofNat 607950130614, Int.ofNat 784408218304,
    Int.negSucc 590150988303, Int.ofNat 18076578240, Int.negSucc 91500087594, Int.negSucc 67711577478, Int.ofNat 688035874773, Int.ofNat 252362733255, Int.negSucc 337401808532, Int.negSucc 295731585480,
    Int.negSucc 242737462759, Int.negSucc 127165296655, Int.negSucc 25360827880, Int.negSucc 10366232749, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 40510665145216, Int.negSucc 79982575244056, Int.ofNat 76677467468586, Int.negSucc 71135782495636, Int.ofNat 63025341872246, Int.negSucc 52349386743775, Int.ofNat 38801726729177, Int.negSucc 22643479281246,
    Int.ofNat 3913862466214, Int.ofNat 16479279179190, Int.negSucc 37782885643021, Int.ofNat 58158526802730, Int.negSucc 76022654280449, Int.ofNat 88852095934312, Int.negSucc 94819953999895, Int.ofNat 91911281746629,
    Int.negSucc 79532115879554, Int.ofNat 58087565707911, Int.negSucc 29790017274594, Int.negSucc 1402040849484, Int.ofNat 30718456647020, Int.negSucc 52430744394721, Int.ofNat 62665050575236, Int.negSucc 58748434913235,
    Int.ofNat 42264518963278, Int.negSucc 17213695189919, Int.negSucc 9338220314519, Int.ofNat 29927873900871, Int.negSucc 39155719075480, Int.ofNat 34665419716571, Int.negSucc 19675815571168, Int.ofNat 108907973245,
    Int.ofNat 16152619415755, Int.negSucc 23260181225547, Int.ofNat 19866677054622, Int.negSucc 8596494404775, Int.negSucc 4071094371836, Int.ofNat 12290901674188, Int.negSucc 12955388751908, Int.ofNat 7010614006970,
    Int.ofNat 1208229443247, Int.negSucc 6839668177286, Int.ofNat 7459276777207, Int.negSucc 3653921643606, Int.negSucc 1546932872687, Int.ofNat 4377582351520, Int.negSucc 3728040514793, Int.ofNat 920610258494,
    Int.ofNat 2087009074193, Int.negSucc 2586662706246, Int.ofNat 914970532476, Int.ofNat 672172333446, Int.negSucc 1226358368101, Int.ofNat 746318220864, Int.ofNat 72978457629, Int.negSucc 310444691825,
    Int.ofNat 639017177826, Int.negSucc 511799255312, Int.negSucc 428665497271, Int.ofNat 850932684744, Int.ofNat 404778220041, Int.negSucc 207305617714, Int.negSucc 255889597220, Int.negSucc 329333734635,
    Int.negSucc 183966612955, Int.negSucc 43475922138, Int.negSucc 18771286330, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 13685508268079, Int.negSucc 28563487224761, Int.ofNat 31785424859959, Int.negSucc 37235840622483, Int.ofNat 44403714833251, Int.negSucc 53225903630324, Int.ofNat 62952367608879, Int.negSucc 73091560093500,
    Int.ofNat 82576930007175, Int.negSucc 90391683974619, Int.ofNat 95257303312224, Int.negSucc 95822065931737, Int.ofNat 91094375383571, Int.negSucc 80056700515146, Int.ofNat 62935003437114, Int.negSucc 40063436567985,
    Int.ofNat 13766650856553, Int.ofNat 13664521481620, Int.negSucc 38073538032606, Int.ofNat 56177581937346, Int.negSucc 64322627745667, Int.ofNat 61042825400494, Int.negSucc 46637425197188, Int.ofNat 23984537495668,
    Int.ofNat 1606924882213, Int.negSucc 24314870367553, Int.ofNat 38142889692185, Int.negSucc 40135348980552, Int.ofNat 30294522367125, Int.negSucc 12586421659027, Int.negSucc 6463851179252, Int.ofNat 20419955606923,
    Int.negSucc 24648044391761, Int.ofNat 18850358475784, Int.negSucc 6677794890915, Int.negSucc 6033370061054, Int.ofNat 13585743901272, Int.negSucc 13378449193425, Int.ofNat 7050057558418, Int.ofNat 1552402781867,
    Int.negSucc 7304545366114, Int.ofNat 7782434995919, Int.negSucc 4069575053745, Int.negSucc 1277687011555, Int.ofNat 4395110683833, Int.negSucc 3859279242981, Int.ofNat 1362282092765, Int.ofNat 1471240765676,
    Int.negSucc 2449572386813, Int.ofNat 1403086152803, Int.ofNat 17445781795, Int.negSucc 887531467661, Int.ofNat 1098566608972, Int.negSucc 723255630271, Int.negSucc 130926771282, Int.ofNat 1247585915017,
    Int.negSucc 795757668940, Int.negSucc 686671973335, Int.ofNat 844679537920, Int.ofNat 434258598152, Int.ofNat 14204271114, Int.negSucc 144786758708, Int.negSucc 418604704901, Int.negSucc 249559202225,
    Int.negSucc 71506817652, Int.negSucc 32602760467, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 46917916965146, Int.ofNat 94165795463703, Int.negSucc 94682909592405, Int.ofNat 95596110407561, Int.negSucc 96160343382172, Int.ofNat 96340482307486, Int.negSucc 95145149620799, Int.ofNat 92367524581566,
    Int.negSucc 86911396606757, Int.ofNat 78606729793036, Int.negSucc 66603810545794, Int.ofNat 51167160397099, Int.negSucc 32249035227765, Int.ofNat 11019251272400, Int.ofNat 11278239766336, Int.negSucc 32437201632876,
    Int.ofNat 50082567933400, Int.negSucc 61759298309746, Int.ofNat 65303583075712, Int.negSucc 59829356254007, Int.ofNat 45518658549060, Int.negSucc 24709104697419, Int.ofNat 961493195338, Int.ofNat 20926730134742,
    Int.negSucc 36238362762697, Int.ofNat 41743379696844, Int.negSucc 36254006389457, Int.ofNat 22002229446766, Int.negSucc 3408683600361, Int.negSucc 13633996173862, Int.ofNat 23728412482715, Int.negSucc 24488641219677,
    Int.ofNat 16357133473160, Int.negSucc 3668034094807, Int.negSucc 8065390945048, Int.ofNat 14481341654130, Int.negSucc 13192227210696, Int.ofNat 6574171728152, Int.ofNat 1736285524342, Int.negSucc 7459338060660,
    Int.ofNat 7908137642536, Int.negSucc 4453968607356, Int.negSucc 579053292835, Int.ofNat 4115589669894, Int.negSucc 4217645600728, Int.ofNat 2112992216908, Int.ofNat 650307834984, Int.negSucc 2363516678145,
    Int.ofNat 2272325257192, Int.negSucc 778180645366, Int.negSucc 877195000124, Int.ofNat 1606406345032, Int.negSucc 1221867982114, Int.negSucc 108379866962, Int.ofNat 1547659693637, Int.negSucc 876346084157,
    Int.negSucc 670026755521, Int.ofNat 651076126013, Int.ofNat 277539440001, Int.ofNat 308596523831, Int.ofNat 39999299275, Int.negSucc 494698228688, Int.negSucc 315105056767, Int.negSucc 112886024116,
    Int.negSucc 54337934113, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 35154578591303, Int.negSucc 69694443774821, Int.ofNat 67692543713317, Int.negSucc 64327655657462, Int.ofNat 59313613487405, Int.negSucc 52621422743557, Int.ofNat 43934875231620, Int.negSucc 33342957569029,
    Int.ofNat 20702527353616, Int.negSucc 6467444133871, Int.negSucc 9059457745394, Int.ofNat 24837893814838, Int.negSucc 39927609359291, Int.ofNat 52742462669288, Int.negSucc 61875371695134, Int.ofNat 65790383930739,
    Int.negSucc 63382005323063, Int.ofNat 54342823325556, Int.negSucc 39021364960533, Int.ofNat 19412933410866, Int.ofNat 2117648623278, Int.negSucc 21669580137776, Int.ofNat 36104963443404, Int.negSucc 42295357607189,
    Int.ofNat 39197520493343, Int.negSucc 27762934291047, Int.ofNat 10806162399926, Int.ofNat 6620676066170, Int.negSucc 20246299258987, Int.ofNat 25913088874296, Int.negSucc 22894682925545, Int.ofNat 12978092494454,
    Int.negSucc 40052163653, Int.negSucc 10391910476603, Int.ofNat 15329059029536, Int.negSucc 13116515056772, Int.ofNat 5948349684710, Int.ofNat 2168360242020, Int.negSucc 7852183198891, Int.ofNat 8524176021643,
    Int.negSucc 5005419272417, Int.negSucc 92190341821, Int.ofNat 4137022946850, Int.negSucc 5036133827279, Int.ofNat 2970209767179, Int.ofNat 279502100602, Int.negSucc 2602525047626, Int.ofNat 3088394172240,
    Int.negSucc 1334703110336, Int.negSucc 1127511013032, Int.ofNat 2024103254969, Int.negSucc 1293314515106, Int.negSucc 137919024531, Int.ofNat 1392383707671, Int.negSucc 801804973660, Int.negSucc 299034847677,
    Int.ofNat 319045386900, Int.negSucc 74339848045, Int.ofNat 630779739045, Int.ofNat 276642116551, Int.negSucc 536663615021, Int.negSucc 365689552428, Int.negSucc 171115898034, Int.negSucc 86940694581,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3435203331885, Int.negSucc 7636964518841, Int.ofNat 10003663423997, Int.negSucc 13823736987189, Int.ofNat 19102829583944, Int.negSucc 25526888589172, Int.ofNat 32997373759674, Int.negSucc 40901398418407,
    Int.ofNat 48975576987296, Int.negSucc 56207234245591, Int.ofNat 62181049252251, Int.negSucc 65549720293165, Int.ofNat 65958235850403, Int.negSucc 62106242168606, Int.ofNat 54175117018240, Int.negSucc 41618343055436,
    Int.ofNat 25708766874542, Int.negSucc 7333689225656, Int.negSucc 11070125343205, Int.ofNat 27263003534614, Int.negSucc 38710405736688, Int.ofNat 43228909109903, Int.negSucc 40257490684390, Int.ofNat 29775886704298,
    Int.negSucc 14570162032163, Int.negSucc 2530442034350, Int.ofNat 17013750720114, Int.negSucc 25614380818460, Int.ofNat 26434585837777, Int.negSucc 19474381422891, Int.ofNat 7939210737671, Int.ofNat 4644015783977,
    Int.negSucc 13548872721026, Int.ofNat 16271938427394, Int.negSucc 12619531281928, Int.ofNat 4594875025764, Int.ofNat 3711420767982, Int.negSucc 8902648097691, Int.ofNat 9260562623242, Int.negSucc 5193513415271,
    Int.negSucc 507937915827, Int.ofNat 4712903723792, Int.negSucc 5772147807157, Int.ofNat 3434239891338, Int.ofNat 506241868302, Int.negSucc 3008115309541, Int.ofNat 3384454542806, Int.negSucc 1501793471258,
    Int.negSucc 1243375529765, Int.ofNat 2124632383888, Int.negSucc 1163149562529, Int.negSucc 31873000398, Int.ofNat 897745787715, Int.negSucc 712163176775, Int.ofNat 348347862768, Int.negSucc 46344528254,
    Int.negSucc 552568093840, Int.ofNat 916777762398, Int.ofNat 515310584185, Int.negSucc 521866424382, Int.negSucc 380906572012, Int.negSucc 249140775497, Int.negSucc 133591798990, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 30889514732192, Int.ofNat 62173818125802, Int.negSucc 62673875025377, Int.ofNat 63794503684366, Int.negSucc 64696110060973, Int.ofNat 65709122018096, Int.negSucc 65868534094853, Int.ofNat 65321511669170,
    Int.negSucc 63075746635761, Int.ofNat 59163842508377, Int.negSucc 52795655753169, Int.ofNat 44072316247343, Int.negSucc 32780520976291, Int.ofNat 19361448170546, Int.negSucc 4565355209585, Int.negSucc 10649701399778,
    Int.ofNat 24512901390370, Int.negSucc 35792594632765, Int.ofNat 42378020797497, Int.negSucc 43625295512875, Int.ofNat 38508382798614, Int.negSucc 28037692037774, Int.ofNat 13527989949607, Int.ofNat 2257982086008,
    Int.negSucc 16132147033698, Int.ofNat 25409044424597, Int.negSucc 27741015995339, Int.ofNat 23237191653730, Int.negSucc 13099694185179, Int.ofNat 676354262398, Int.ofNat 10217559642889, Int.negSucc 16470769613985,
    Int.ofNat 16278471368801, Int.negSucc 10491697253083, Int.ofNat 1909731440624, Int.ofNat 6112881981682, Int.negSucc 10094145026103, Int.ofNat 9174687755219, Int.negSucc 4488949178608, Int.negSucc 1592288780695,
    Int.ofNat 5443688346975, Int.negSucc 5860607467030, Int.ofNat 3312491646557, Int.ofNat 838198017739, Int.negSucc 3217219441001, Int.ofNat 3197359680639, Int.negSucc 1486073453018, Int.negSucc 928303835264,
    Int.ofNat 1916416517462, Int.negSucc 1218038915687, Int.ofNat 322820385229, Int.ofNat 386878729941, Int.negSucc 754158730382, Int.ofNat 1049383079034, Int.negSucc 325206852563, Int.negSucc 1018224980157,
    Int.ofNat 1101623483851, Int.ofNat 684312151374, Int.negSucc 431515912857, Int.negSucc 337557170475, Int.negSucc 348525474685, Int.negSucc 197206941366, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 25367548292164, Int.negSucc 50414903933921, Int.ofNat 49196328849975, Int.negSucc 47250072665169, Int.ofNat 44216050883028, Int.negSucc 40239502607974, Int.ofNat 34899156694244, Int.negSucc 28424584723386,
    Int.ofNat 20444261977998, Int.negSucc 11422036254823, Int.ofNat 1210338916424, Int.ofNat 9355000974954, Int.negSucc 20030151888611, Int.ofNat 29610112454472, Int.negSucc 37455379285479, Int.ofNat 42309937908844,
    Int.negSucc 43474670790793, Int.ofNat 40338827143601, Int.negSucc 32812535298664, Int.ofNat 21695149927637, Int.negSucc 8078305837462, Int.negSucc 5763348904958, Int.ofNat 17839289301069, Int.negSucc 25728129185603,
    Int.ofNat 28013141520434, Int.negSucc 24336413208746, Int.ofNat 15483890189737, Int.negSucc 4065251981161, Int.negSucc 7174050307468, Int.ofNat 14991621786616, Int.negSucc 17360337333404, Int.ofNat 14275738993499,
    Int.negSucc 6747895870362, Int.negSucc 1631958366935, Int.ofNat 8206910626479, Int.negSucc 10594565740968, Int.ofNat 8123943422516, Int.negSucc 3094288222905, Int.negSucc 2567735754962, Int.ofNat 5859554695370,
    Int.negSucc 5498118522647, Int.ofNat 2929973035271, Int.ofNat 821960259785, Int.negSucc 3135285236440, Int.ofNat 3049729029472, Int.negSucc 1610925264558, Int.negSucc 335692689412, Int.ofNat 1663171041048,
    Int.negSucc 1662513563348, Int.ofNat 851303854674, Int.ofNat 182126420249, Int.negSucc 984426475384, Int.ofNat 1538183457578, Int.negSucc 438057497171, Int.negSucc 1307438962312, Int.ofNat 1142717978430,
    Int.ofNat 707704661069, Int.negSucc 257227002920, Int.negSucc 214577588384, Int.negSucc 468570936077, Int.negSucc 279758684264, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 697856477093, Int.negSucc 1876304066728, Int.ofNat 3376559825421, Int.negSucc 5794620640232, Int.ofNat 9163074287543, Int.negSucc 13278673546740, Int.ofNat 18128294662501, Int.negSucc 23322900447161,
    Int.ofNat 28767140415047, Int.negSucc 33817213338169, Int.ofNat 38287311820315, Int.negSucc 41303898256932, Int.ofNat 42676496542123, Int.negSucc 41516311887718, Int.ofNat 37852559915068, Int.negSucc 31216738400127,
    Int.ofNat 22152495291872, Int.negSucc 11104457340544, Int.negSucc 765064340543, Int.ofNat 11969691241524, Int.negSucc 21171372176242, Int.ofNat 26531484147356, Int.negSucc 27568644555405, Int.ofNat 23505371739931,
    Int.negSucc 15591624037158, Int.ofNat 5159463348184, Int.ofNat 5365169106764, Int.negSucc 13299781863110, Int.ofNat 17294804428427, Int.negSucc 15826140512221, Int.ofNat 10437310097351, Int.negSucc 2485778038824,
    Int.negSucc 5045172421289, Int.ofNat 9517630310171, Int.negSucc 10267445878703, Int.ofNat 6790998868961, Int.negSucc 1559214047265, Int.negSucc 3274410967993, Int.ofNat 6042241747333, Int.negSucc 5329881211114,
    Int.ofNat 2656354965533, Int.ofNat 675817948122, Int.negSucc 3081301941022, Int.ofNat 3361251725948, Int.negSucc 1949775043614, Int.ofNat 30484172222, Int.ofNat 1670083911470, Int.negSucc 2323105806441,
    Int.ofNat 1320910868448, Int.ofNat 383407199406, Int.negSucc 1326482072273, Int.ofNat 1649029142655, Int.negSucc 386677425601, Int.negSucc 1300892978430, Int.ofNat 1039753267258, Int.ofNat 531045916459,
    Int.negSucc 6702210993, Int.ofNat 517690600, Int.negSucc 605575818042, Int.negSucc 381489114905, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19166272776367, Int.ofNat 38587161758191, Int.negSucc 38931514913255, Int.ofNat 39681622552372, Int.negSucc 40346113775485, Int.ofNat 41103030382939, Int.negSucc 41429833460123, Int.ofNat 41337889081314,
    Int.negSucc 40352226177571, Int.ofNat 38322263257793, Int.negSucc 34970119195326, Int.ofNat 30054978441649, Int.negSucc 23720605523434, Int.ofNat 15781267673515, Int.negSucc 7025231912476, Int.negSucc 2525192250509,
    Int.ofNat 11411183172416, Int.negSucc 19392599379769, Int.ofNat 24760145088749, Int.negSucc 27327115437839, Int.ofNat 26057800330727, Int.negSucc 21276236446498, Int.ofNat 13586527314752, Int.negSucc 4000797566831,
    Int.negSucc 5196881435086, Int.ofNat 12923354963686, Int.negSucc 16755577486726, Int.ofNat 16711417217774, Int.negSucc 12453081986955, Int.ofNat 5512906859695, Int.ofNat 1849036001207, Int.negSucc 7962775579942,
    Int.ofNat 10454679093323, Int.negSucc 9434252587063, Int.ofNat 5360053728775, Int.ofNat 70490928202, Int.negSucc 4313679756965, Int.ofNat 6379804065711, Int.negSucc 5455147357161, Int.ofNat 2372602229038,
    Int.ofNat 1046468607311, Int.negSucc 3415448234928, Int.ofNat 3947274040134, Int.negSucc 2220099540526, Int.negSucc 210166019743, Int.ofNat 2021291977676, Int.negSucc 2784871746889, Int.ofNat 1502329234391,
    Int.ofNat 799436028475, Int.negSucc 1616684219165, Int.ofNat 1417072981692, Int.negSucc 255567743939, Int.negSucc 987039222334, Int.ofNat 841540217204, Int.ofNat 146907114455, Int.ofNat 293705696464,
    Int.ofNat 305281559709, Int.negSucc 752490834265, Int.negSucc 500174617320, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 15961930763659, Int.negSucc 31872667369006, Int.ofNat 31021267634787, Int.negSucc 30019485921583, Int.ofNat 28102198983627, Int.negSucc 25914232273626, Int.ofNat 22639347351053, Int.negSucc 18977266338720,
    Int.ofNat 14128105956895, Int.negSucc 8911893962196, Int.ofNat 2670117653635, Int.ofNat 3618967034413, Int.negSucc 10317266977795, Int.ofNat 16345559672056, Int.negSucc 21664900527589, Int.ofNat 25332302797181,
    Int.negSucc 26972594199688, Int.ofNat 26216886020554, Int.negSucc 22652173456747, Int.ofNat 16945233007116, Int.negSucc 9051968321951, Int.ofNat 728666144421, Int.ofNat 7538512040805, Int.negSucc 13692886332733,
    Int.ofNat 17127365572423, Int.negSucc 16946697468028, Int.ofNat 13213565115735, Int.negSucc 7146034667883, Int.negSucc 193655584609, Int.ofNat 6427394927676, Int.negSucc 10318100765043, Int.ofNat 10824865389755,
    Int.negSucc 7904292759316, Int.ofNat 3100911673937, Int.ofNat 2189739307360, Int.negSucc 5917008464398, Int.ofNat 6813400372130, Int.negSucc 5158906560578, Int.ofNat 1593359217400, Int.ofNat 2172377202165,
    Int.negSucc 4082922384425, Int.ofNat 4189067302571, Int.negSucc 2055652034199, Int.negSucc 940271163647, Int.ofNat 2509929755411, Int.negSucc 2751452517838, Int.ofNat 1337758447301, Int.ofNat 1095158373603,
    Int.negSucc 1714102474622, Int.ofNat 1066571750988, Int.negSucc 168231836945, Int.negSucc 484572120859, Int.ofNat 634074116734, Int.negSucc 390709026487, Int.ofNat 601279207165, Int.ofNat 678231978131,
    Int.negSucc 899180518241, Int.negSucc 630654952273, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r3_e0_p6 : List (List Int) := [
  [
    Int.ofNat 673660000771, Int.negSucc 1694603004484, Int.ofNat 2525499884596, Int.negSucc 4017593518269, Int.ofNat 5968643397786, Int.negSucc 8458263724639, Int.ofNat 11316281568380, Int.negSucc 14443067770661,
    Int.ofNat 17716147282423, Int.negSucc 20781792157674, Int.ofNat 23592426082438, Int.negSucc 25519372947289, Int.ofNat 26653113166548, Int.negSucc 26187880647564, Int.ofNat 24461726631962, Int.negSucc 20749607943856,
    Int.ofNat 15750439783050, Int.negSucc 9179620276389, Int.ofNat 2086556023944, Int.ofNat 5129149762844, Int.negSucc 11366886263514, Int.ofNat 15723523065647, Int.negSucc 17649709705025, Int.ofNat 16458833365613,
    Int.negSucc 12690707320535, Int.ofNat 6709366010106, Int.ofNat 45819421260, Int.negSucc 6106563167334, Int.ofNat 10306508542984, Int.negSucc 11305389242049, Int.ofNat 9426875943471, Int.negSucc 5043847285290,
    Int.negSucc 341395683641, Int.ofNat 4717478103591, Int.negSucc 7248505235321, Int.ofNat 6681861811578, Int.negSucc 3788850216048, Int.ofNat 104082970841, Int.ofNat 3508933540176, Int.negSucc 4613984350559,
    Int.ofNat 3694217305796, Int.negSucc 1371497070161, Int.negSucc 1659746226937, Int.ofNat 2827077377135, Int.negSucc 2307918243359, Int.ofNat 978206878608, Int.ofNat 1053627616003, Int.negSucc 1600945038439,
    Int.ofNat 881787636222, Int.negSucc 218308903333, Int.negSucc 5270542908, Int.ofNat 511869531250, Int.negSucc 971727557335, Int.ofNat 864439840660, Int.ofNat 1079022189148, Int.negSucc 1033393397626,
    Int.negSucc 764836857012, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12214042914896, Int.ofNat 24620592606794, Int.negSucc 24725841460070, Int.ofNat 25158688213392, Int.negSucc 25400351266164, Int.ofNat 25795680886088, Int.negSucc 25799261885685, Int.ofNat 25671735635658,
    Int.negSucc 24889063208542, Int.ofNat 23622183592244, Int.negSucc 21464612908836, Int.ofNat 18516406975678, Int.negSucc 14635453666272, Int.ofNat 9901701571190, Int.negSucc 4590034340778, Int.negSucc 1177079143682,
    Int.ofNat 6664413188493, Int.negSucc 11689678378175, Int.ofNat 15278843013851, Int.negSucc 17279939345399, Int.ofNat 17030829079961, Int.negSucc 14589962508071, Int.ofNat 10258330458272, Int.negSucc 4409979034984,
    Int.negSucc 1520442402268, Int.ofNat 7029491059166, Int.negSucc 10401294903326, Int.ofNat 11451264781989, Int.negSucc 9751985981165, Int.ofNat 5699950488865, Int.negSucc 925967469415, Int.negSucc 3952454565058,
    Int.ofNat 6735628052885, Int.negSucc 7236361227783, Int.ofNat 5428606369339, Int.negSucc 1608050635666, Int.negSucc 1695831269351, Int.ofNat 4291666181250, Int.negSucc 4579833407897, Int.ofNat 2696654828720,
    Int.negSucc 439430548954, Int.negSucc 1979024764477, Int.ofNat 2831858196477, Int.negSucc 1841951952996, Int.ofNat 655204780832, Int.ofNat 753762957580, Int.negSucc 1401487501005, Int.ofNat 1032352616268,
    Int.negSucc 412408541121, Int.ofNat 232363752620, Int.ofNat 542634191447, Int.negSucc 1456917628162, Int.ofNat 1034024903701, Int.ofNat 1453904024349, Int.negSucc 1142364431670, Int.negSucc 892309666514,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8863369867457, Int.negSucc 17701189990799, Int.ofNat 17134722070430, Int.negSucc 16495016048150, Int.ofNat 15255727131445, Int.negSucc 13889484275978, Int.ofNat 11841048691039, Int.negSucc 9620123685444,
    Int.ofNat 6683610402820, Int.negSucc 3603912091454, Int.negSucc 68356149112, Int.ofNat 3702301209752, Int.negSucc 7541627823085, Int.ofNat 10969500464769, Int.negSucc 13923155174089, Int.ofNat 15979233634663,
    Int.negSucc 16751601439737, Int.ofNat 16286882627626, Int.negSucc 14011174697611, Int.ofNat 10685243999306, Int.negSucc 5827964310516, Int.ofNat 855597773592, Int.ofNat 4337688138992, Int.negSucc 8296488321525,
    Int.ofNat 10696623112437, Int.negSucc 11083857244628, Int.ofNat 8996833855760, Int.negSucc 5640239105019, Int.ofNat 868033933548, Int.ofNat 3213717038499, Int.negSucc 6242850043109, Int.ofNat 7280924593418,
    Int.negSucc 5775473991429, Int.ofNat 3237016668757, Int.ofNat 505026640383, Int.negSucc 3159041617973, Int.ofNat 4326776851301, Int.negSucc 3973632213815, Int.ofNat 1747922698833, Int.ofNat 393237508301,
    Int.negSucc 1983951466704, Int.ofNat 2648501124523, Int.negSucc 1685669800543, Int.ofNat 489298734995, Int.ofNat 521552915266, Int.negSucc 1301274345739, Int.ofNat 1460467973726, Int.negSucc 657767601434,
    Int.ofNat 100603185380, Int.ofNat 739580772774, Int.negSucc 1719050223574, Int.ofNat 1075314174525, Int.ofNat 1745857947386, Int.negSucc 1214781298549, Int.negSucc 1001572074659, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1850140778940, Int.negSucc 3857991549085, Int.ofNat 4336666449972, Int.negSucc 5098960116979, Int.ofNat 6177007167729, Int.negSucc 7432360602109, Int.ofNat 8973974007766, Int.negSucc 10485467906170,
    Int.ofNat 12199510322254, Int.negSucc 13553105336500, Int.ofNat 14950129399356, Int.negSucc 15554104611319, Int.ofNat 15986062539229, Int.negSucc 15200123177878, Int.ofNat 14060198704607, Int.negSucc 11508405931731,
    Int.ofNat 8609287872872, Int.negSucc 4611805078332, Int.ofNat 597901709234, Int.ofNat 3555495939987, Int.negSucc 7117746339016, Int.ofNat 9485979026075, Int.negSucc 10734393937696, Int.ofNat 9863802927795,
    Int.negSucc 7951991608532, Int.ofNat 4303907428249, Int.negSucc 511168421843, Int.negSucc 3215132160661, Int.ofNat 5953941387182, Int.negSucc 6715921110497, Int.ofNat 6214163274248, Int.negSucc 3645201808086,
    Int.ofNat 798868111659, Int.ofNat 2049206007421, Int.negSucc 3973162688769, Int.ofNat 4031031482446, Int.negSucc 3099172591587, Int.ofNat 1073336381420, Int.ofNat 1027225088881, Int.negSucc 2094829727914,
    Int.ofNat 2503383822392, Int.negSucc 1798188209043, Int.ofNat 392547795919, Int.ofNat 683942841595, Int.negSucc 1418014364379, Int.ofNat 1903542814222, Int.negSucc 804172476628, Int.negSucc 376299589486,
    Int.ofNat 1053469693670, Int.negSucc 1683898835597, Int.ofNat 977151816348, Int.ofNat 1907031275763, Int.negSucc 1242703481910, Int.negSucc 1081697840632, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7285724675680, Int.ofNat 14860542994040, Int.negSucc 14641707009976, Int.ofNat 14971620719908, Int.negSucc 14738073400024, Int.ofNat 14963163632622, Int.negSucc 14526005681575, Int.ofNat 14396138746482,
    Int.negSucc 13495310411941, Int.ofNat 12703135833355, Int.negSucc 11087849510443, Int.ofNat 9379922910271, Int.negSucc 6954827525691, Int.ofNat 4314420629256, Int.negSucc 1327229496300, Int.negSucc 1825521595085,
    Int.ofNat 4659651690378, Int.negSucc 7397530092508, Int.ofNat 9015286616167, Int.negSucc 10162632840892, Int.ofNat 9657233879292, Int.negSucc 8455996384619, Int.ofNat 5839259090809, Int.negSucc 2732325292336,
    Int.negSucc 609146148315, Int.ofNat 3787051671516, Int.negSucc 5672245309664, Int.ofNat 6725213907296, Int.negSucc 5844935376190, Int.ofNat 4081251509281, Int.negSucc 1417294989561, Int.negSucc 1371293386854,
    Int.ofNat 3222464640361, Int.negSucc 4242522404733, Int.ofNat 3719974188241, Int.negSucc 2149173867847, Int.ofNat 349143605493, Int.ofNat 1628719908000, Int.negSucc 2563557411147, Int.ofNat 2464168732402,
    Int.negSucc 1778433933646, Int.ofNat 146989648729, Int.ofNat 1307685779687, Int.negSucc 1710905809847, Int.ofNat 2042070188219, Int.negSucc 719351623991, Int.negSucc 1028585627213, Int.ofNat 1388416907014,
    Int.negSucc 1355381100693, Int.ofNat 755199551614, Int.ofNat 1910018201055, Int.negSucc 1222987182975, Int.negSucc 1124117363794, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4199872115797, Int.negSucc 8324135836056, Int.ofNat 8032441068525, Int.negSucc 7595724479922, Int.ofNat 6891245228550, Int.negSucc 6067422294788, Int.ofNat 4889747685631, Int.negSucc 3658349621668,
    Int.ofNat 1989552897986, Int.negSucc 401666413032, Int.negSucc 1648402105749, Int.ofNat 3390712068658, Int.negSucc 5498450193313, Int.ofNat 6991072336605, Int.negSucc 8595089514806, Int.ofNat 9280293385170,
    Int.negSucc 9707365738085, Int.ofNat 9089039576209, Int.negSucc 7883303757232, Int.ofNat 5889730808240, Int.negSucc 3254150204482, Int.ofNat 550666340306, Int.ofNat 2411569791261, Int.negSucc 4511027980327,
    Int.ofNat 6167619490008, Int.negSucc 6419125336576, Int.ofNat 5687549937843, Int.negSucc 3947143805370, Int.ofNat 1410858747402, Int.ofNat 957097344398, Int.negSucc 3126355591789, Int.ofNat 4205161406265,
    Int.negSucc 4057031369262, Int.ofNat 3097425869282, Int.negSucc 1010500054091, Int.negSucc 834679582725, Int.ofNat 2332449961681, Int.negSucc 3125050060894, Int.ofNat 2335296836403, Int.negSucc 1206287080655,
    Int.negSucc 401594097944, Int.ofNat 2118507254140, Int.negSucc 1990376993186, Int.ofNat 1684014029165, Int.negSucc 358250490020, Int.negSucc 1612883548202, Int.ofNat 1635307471221, Int.negSucc 814783067710,
    Int.ofNat 448193935125, Int.ofNat 1754569510595, Int.negSucc 1157864435586, Int.negSucc 1124117363794, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1921873597378, Int.negSucc 4090824114236, Int.ofNat 4162106996744, Int.negSucc 4711368667508, Int.ofNat 5071940175567, Int.negSucc 5854857410036, Int.ofNat 6420163166454, Int.negSucc 7294559506810,
    Int.ofNat 7904365099429, Int.negSucc 8633754670706, Int.ofNat 9041139888069, Int.negSucc 9302936997534, Int.ofNat 9202921718293, Int.negSucc 8662238259205, Int.ofNat 7790978950332, Int.negSucc 6263019281078,
    Int.ofNat 4570046610558, Int.negSucc 2237390736383, Int.ofNat 64107991640, Int.ofNat 2382795568108, Int.negSucc 4269913355168, Int.ofNat 5776086089601, Int.negSucc 6462353165776, Int.ofNat 6162419378264,
    Int.negSucc 5168300250228, Int.ofNat 3144411914515, Int.negSucc 973529949740, Int.negSucc 1422349176761, Int.ofNat 3340537970331, Int.negSucc 4253832966243, Int.ofNat 4500412864403, Int.negSucc 3209680822416,
    Int.ofNat 1633039155380, Int.ofNat 463369186773, Int.negSucc 2347774300179, Int.ofNat 2962449801083, Int.negSucc 3166018482579, Int.ofNat 1816457144541, Int.negSucc 23705711895, Int.negSucc 1187215276452,
    Int.ofNat 2660613006982, Int.negSucc 2023417301358, Int.ofNat 875960508408, Int.ofNat 209684305049, Int.negSucc 1914584724757, Int.ofNat 1709267701098, Int.negSucc 194291204893, Int.ofNat 108374851267,
    Int.ofNat 1467622868334, Int.negSucc 1054529766603, Int.negSucc 1081697840632, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6515434233663, Int.ofNat 13063785119752, Int.negSucc 12843327615478, Int.ofNat 12684420265298, Int.negSucc 12199733025056, Int.ofNat 11767350215501, Int.negSucc 10878052496511, Int.ofNat 10038922327368,
    Int.negSucc 8587529229704, Int.ofNat 7213904057394, Int.negSucc 5113221061332, Int.ofNat 3178549363316, Int.negSucc 537957703030, Int.negSucc 1762962736932, Int.ofNat 4512513281749, Int.negSucc 6676178241266,
    Int.ofNat 8755745771201, Int.negSucc 10019840614611, Int.ofNat 10507408115384, Int.negSucc 10140441817078, Int.ofNat 8473588199400, Int.negSucc 6284202854811, Int.ofNat 2890344432569, Int.ofNat 316961994635,
    Int.negSucc 3764990216058, Int.ofNat 6277804847293, Int.negSucc 7574499810405, Int.ofNat 7733132992812, Int.negSucc 5820483790786, Int.ofNat 3443351994373, Int.ofNat 167489123070, Int.negSucc 3157835154819,
    Int.ofNat 5123663912632, Int.negSucc 6007865630589, Int.ofNat 4393157859986, Int.negSucc 2308490133454, Int.negSucc 770455332045, Int.ofNat 3456845748309, Int.negSucc 3966469597350, Int.ofNat 3928182520369,
    Int.negSucc 1525650384633, Int.negSucc 1081914225779, Int.ofNat 2289604167176, Int.negSucc 3241635302315, Int.ofNat 1832009624575, Int.ofNat 555613047712, Int.negSucc 841390619822, Int.ofNat 1861486699316,
    Int.negSucc 923839615380, Int.negSucc 1001572074659, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_3_r3_e0_M : List (List Int) := c2_LHA_3_r3_e0_p0 ++ c2_LHA_3_r3_e0_p1 ++ c2_LHA_3_r3_e0_p2 ++ c2_LHA_3_r3_e0_p3 ++ c2_LHA_3_r3_e0_p4 ++ c2_LHA_3_r3_e0_p5 ++ c2_LHA_3_r3_e0_p6
private def c2_LHA_3_r3_e0 : List (List Int) × Nat := (c2_LHA_3_r3_e0_M, 53128091639652507)
private def c2_LHA_3_r3 : List (List (List Int) × Nat) := [c2_LHA_3_r3_e0]

private def c2_LHA_3_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x5d68e3f6f9959f0bd 0x4a436a89ad5dcec0245e true 0x2ff2e78f3f259f9206be2d86f441d23ba644535a2512a85ad19625af8f79a4b0a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fd511f6f85f0de4ec07bb1f3e58e04b11d066fddc1c877ac98fdb8aa8da528bc400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097535b6c5a03ff319c9921d3f4e7d9b52fe8c5ee667e384305fed78acb7b4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000619849bef39bf395f2e421d78bbc918c1ecbbc96aed859630b8d04ccfbb9c0044800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000676ee31dca8aa789be0f15d9b776c59e908ee4e18777e0ed773ade298d9bbc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088c4860a7fed828781826692d8e0ad2079b38eebc5c336c7e1247573b33ad108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145e20255adb2bc1b67abcb7f9556ce02aba3fc117c3377708420d5d24217900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b0b5f71d3ec2fc3777f1b6f13cdf9a04e7deff200e4233e97ea525e93b99a37c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d44649e2b25139642003b2af462d0da1c0bf2812f1f515aad4499796e58d4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000345b410ce7fc80a394820bf8786fef65b0a6157cca51a858fcd96d41d94de42a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176d543eca340435773a97b109cbaa52ceeaf337dac78e0873c7967a0dacbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000112fad1bf018128f088eef0d6f5a6f10b5623f64a3f45a7446d75d1e1dfdf6a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000baeecc6013040dcc3edfeffb66bcf2008464555f5c035c03f9bc3a5bcf1f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f999028605df620bbd073e3906eb5c255e8c5f4511f10c31ea2630baf51d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e586e4bb8360eb4985da818eb6f878e75e6b4412d988c283a01a2e190b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abb1c7a84ba1665ed0dab9d528695e1c4b45e94c01deebb9f02da197c54f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e974c846f38ed02038075658e4cbb83a7f58933d688d78a2edc67f0a158000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015ad3f2ddc0b77b79478acca61ff4f257c5a24c76668eb2513767a1a6638000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027aaf1866dbfd08762dde4866931719fc9af5f0dbfcdcf2ecf443f4fc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002162bd3e1d529f2fbab059273865ddc3946bc9eff01d908200b9fd7212000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000503f9a041eadc4e3e8ef84d3d95e615fa76237cebf01345f656ec5350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027bf8afbd3841cd11149793c86c1640d2eb9b98ef36191b9d62f9615000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007afb2cd048e845ffdb400c1298d1bef7ac653a67d66c3b35f247a0780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024f16b5bc6c7c352d7710c2bd1294b068575a63259532a9c85331d94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009098d1369cd9a4d489ea7a70c56ee215b6a47509c876f7cd30ef5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afb179d4d1c5d6786e9f5d53c16b9d1e18f4f4b46225bbc4dbe540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000838e2fec28cd93434d7d1a9d3f2988d751955221e1db706f665b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8adb5bcf7a8d201a6cb4078d228e421c4e7cdfab2e37933f498000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d14d485efe709ee6f27fa58b677eb29c40312d0f77eac5c0d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007122f4cc7d76d0e8a14fbafb7545ae7cc0e1ebca99c24c86e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000334ff9b0fed3e049ed0f0ffa3a32623d6c5d02cfc37cee17e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289d51af1d4b367c92ad3614faafc3b808415ec82e54887080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016039c6e856e146c7c11dec318612bd6f84c853a307fee18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7915098c92241d570bdb8e324b330b36a45f488a974f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000752249591a89f484c7f49e7825ac6f9f6230c406f06540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a29c27c948d56cafa3725db3b302d7288c3ad0fef900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dfd32258e0c5b02d5513f87c6280f7842e65cbbbf300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000703e27dafbbbcc8fcd80e354d1a075410e0194d0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dadf727d6bd4c6a044bc3f11efb948ef2bb63bc10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0c4f2c28795c6d30815cc9694c8f6cd1ada4e9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc8b8b0132f92472cdbf98dc21c6f1cc356ae780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019032f09f569211e0640e20677179ddd549814000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018247dbba9b6618d7299905c364232cf6a59400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000203af28d3bf0f527e16c24d9a1885e1f18480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f0f2eb8999e6a29e9ba1b40f2697339bb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020230a843617c3f4b781aaad14de0484c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce122405ec629381782eff586151c7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001822355f66e58af1e4807f31be408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012838ec13466ac6e63c65ecf965e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c353d9ae67f1e7fcde9433d28ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f1059f5fb971c861917f349a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003080734b721c37ddd36066c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef7ff05cedb9acbef599380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067e9e38c60248a4add4b 0x5ec7db089b1fc144521eef2c8670e20e0807448ef0fc99d5bc18237510d93bb638000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c04b400566c77f6ca60f12f6cf4def3cf76db0beddd739f390bc50b3cb7b978c18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001269e76c6b91bf51faf538926b957ff207d6b4884778384b6609b6d544084c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ea074ec7f54df83e6e480178c635609a59a26188d3c75f4dfa61fd489a4a1b12700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000267eaaf68ddcc490c21ee2eef70eadca85cc31579bdedd443837dcc187db9f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d730870f1adc538a209cd97b61b59cb8a222d2b809786a1c32558059580bc8a0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce57122ee27d657d1bdf4978ce3f8819cea24cd0b61a815b0cb0d6b22e84b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810edd14f022ef5986b9ebe250198aa9470a5ea64e09c1de2680c24c05988892b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a84d10129d1d69c806d39b6a649737bb8786cd8c8f77f3d1128b830bb67a980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004efcd38572b716f533342bb9b4a1aa2b4ff2e8126da8d2736cd0ad2806bcb8c3c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf069b0935467bea6daaf3ed2534ac7cf18f20b918eeeb32beebb8715070200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f6bf33ad33909f3762b7778ea5fc1035a246c75cd509d26c5b3236389154972000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117671e67cc32e867e077520f200632961da5b484e171ec95590fd0492bc2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089d35b68b4e433c17463e9a82b558cd368a666335a90a9efabb5e5f95e91a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071231ebab898aa474458f90d74409e8845b9e7896e66e97f31e60dd26cbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b207cbfcd507afcfb6175fd9157b8908e5e6694ca38502645130651acfd34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f737ead32239478c50746eb8be233419b5142a7198e63237ec5b38f8be400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f2d03096f15161cb0e1b3eda1f27fd9bfc2d547abc0ec9b77e03c092f4d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063fd51a58858822ce880e10e3963ce8a208aa46ed1aabeafa27890fd760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f35b0516e4e5a09253d28eff24a6e142d345de7a5f05d30f8a87fe5ec400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9e1df666705dde2d322f159569152dd7cb9d9ee12904ac1dfc7118080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000965fb62ce258aaf83f7c3edd092437726527350441c743f7d7af5324900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b098200ad1015dec3721a399d2ff589919daa6efef5f985b8342680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e05cb38957032e24d3a459084580f3e03456b001869f5fd8287a1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022707243560df454c95d583e7924d4d3163997e6a6c5f21c5e34aa80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000821c3feef600baade9e07e9e6fc8d9faa270becb3e9bf1f36c34e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002396fddce2be5efa9216cb4bb0916a33c6fb53416997af73dfa4d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000545dd95383e08fb4dcea1b7313891669122953a6075f32c6955b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8aeae1fe1033d3f6734f150441caf96fbb7f5292012e48f5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b3077641c5111a16b52d935599422c7448a22d536deb2a1eae80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d33bbd7427f2cf04067e9ab955d80cdaf00605dacbab533000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011754fed9fe3595cf52eba902555ea53e816751fc35250558b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008abe3909b928a95b0620b6b209c1b4354289d2007273c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058fdf27f6fb9fd4cc37a233d4f6da4f1cdf831e08a6233d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034710bce9b5a8a3ece752ac9e0e14d8f57c03c522fdd360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000164440108b5f6541023a5fc9e9d3667b4f93a5051de72c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5152e9d4cee9a89d7fac8e024767dd82e80be34823800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045afffdf22c4fd0be958415bd3a0e9cf9e0a5768b510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036de33acb0d2a90ab442fad3e1e8ee59f1bc23bdd4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9b476a21fea1bccc347d718b77b01051858778630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000950783ddda9b384359eeb03e158e8c5babb075a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140799a760e14cf785d8144c44a0eecd2dd65c980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012f1d87a0d8bfacd9a22610ac1bb217e0c86f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d4f0cca00d579956372f89dcbe52b52cadbe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c7ba0a2060df84e64c82268ac362562c8580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002140afafab54b4047af1f2af6bbda2cf09000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f3d535cfbf3ce1498ebc7bd81f6bf0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cf809ab024a89f81ed79253ec5689fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000185e38c38650805a93014f3a062e1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012447f8924cd959fe1cb4704506de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5ae1462abdcac2c00d5451e2600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e0f61da02733bdd457d5d0a18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030f82913ce9c632869109c2c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8ca58d5c9f8786af3225c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006afe4d445f9423a4cda6 0x31f65b6425bd4ad09716b0ea70018fdeefa43fc62d665ffe75bd62a7786e413629c2097394cba2b24468f915d7511c521f6baa973 0x6b0baec03198b9747f550492f6475ee8320fffcd3d3a72c1580c8a544c9061c4eca0b5a990dba37bec937fe6fbc0181e09ccd9442,
  BSMonomPM.mk 56 0x4d5cc5bcdce483b7a 0x3608301e73306de5d01f true 0x617169afb4523323121bbec10b1786f5bd3375cad657f8914604bfb33582cb66d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c706d761d69820d3075228cd5b62a8a57895b1dda099b429d9a9cf3ae60c9f50140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0b23081e9bfffab3642a685d8e8100f2cc1a1fc157ed715520b60bc343400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000414c3ae6cb5d139589356fc1e76f0c58f19c2663fd4d9934de5e71d23bae05cd6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036baf6ff773322143fd79daa5524a35a9f30f9296f4c7826c0c6713cfddf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083d9a2291e162d2248fecd40ceb4c5bc5fbc2d68e863022f6e476bddf041354a18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9cff2b0f567bb2db959660a2406fa38360d043a4a64a27f01c0847f6032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088d26bdcc34eb8d155f65b37a60235ed86e5c6b802da5c497d2256425c64406d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c07cbecc8e3497c50598c8f8c306efc7c3c8d17bed4f8f40e18c8a6119d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005485e706d872b26547bb9b79d21ea8a14da8d83cfcd17abf63c0d008958d94b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006493b95a69bc2f2bf784b0daa519edb94fd21c3b9b8b89c3b85ab6f9a1318000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021f6012223e229f8839b47cd50692540e001885af621bda03c0bc1be49c7f93b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bcb553e15f8d6310f65e0b497609d9071096d56c15a428ae7102eb5e4a6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000968ed2bbe2f1c4936224eff22876194fbd86d9fc749d80de20367c7d91f04f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023fcbb4cee5822d13f8c454fcdf45d7d6949f3c48b5ae1e50fa9c1a909580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001df846c468320790883450671441d82edee2280a2f02de33d996bc3676e8e1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7ebff2e6b5a6e478577f311f6489bcbdb6167233ad51de0f7e0a482340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046a2e77b07dc86060f711c7b9a9335e241f21337d934d7d0591ffb9f9e7c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000295a148fed2a5a21ed46c60e3797233471281d411bd68502b10a7b72fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007deaf3616cc4276bfc27161aba149d92962257c94778edc856093dc8f48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c2455723c0848b8a4db138221fb031319d11f985e099891fdb2e44f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac85552f2a566b8961b37200a8d3f99a5b513e487f17b02580426295e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d27619a55f17a3cff7b0d8a13f2b4a53990b65fa9a8809298ff047c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7ccb4b9b40b3c82a7d8bfda8964a0c312d5ba88026f1503fc0d29b880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001360201c9a5934e5e4c82c05d146f80fdd0be8a847f0972a232f7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000997da5adb1a8f41ae39e73314952b86adfefad34d9097bec60d0d740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015dbf8a36cf1eb90e1873e14e4002f74e6eb3d58f4a96d3b767cb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064f95a1c302efc02776f2dc2f6e635739386958411fd3ba07a469000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013093922a22654a719f9c04cb6930eb324c75f43f6fbd9027dbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000347211462ce303f65e3104f2ce0768591510d9a004776cb92078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd9ab4783fac7f028965dab00f758d5ca51310523fa402d240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001580dbcf5910e6277ca0ada4455f71256a21c6b21e733f7a4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bb2980e2ad9d30947a384ca80ca237f99d76b9d75ddff64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f18d72a2b22585246c27fe0b1144596cfcbb4d3f601a6b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002baf91308e922a43a54cdc788c331f73bd4e7733cbedca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c227a42a6f521139c354ef9cfbf0ef81c02e75e95c0c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da76fa1fb177bb011d3700ab96339c241a7cf4b7786800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058ebbeb4f9346f22e28d5886505ecb417dba741818a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000343185ccf49846c1a34363bbe21b828a7c90a5529c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d9f7232de1f69954019640fd1665b7de3acb252c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096d5119d4612324826e4f6b1a62a9c8e76aa0bcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c76c5935217cfabd607995572c98b679aa2fb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144e3e5e6e744abdfe237b9276b91425d215580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000258e647df49315fde908e52d7bab5929cadfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020043255f44495a12fa1eaf9f473fe70a9e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029ef989dc713965d074d500d4b3608a1b9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002403fde98c8decd5279888cc1ce671774000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000231af4a558ddfdb3ac24564e9f2b4e0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9121e0ed552d70453849c5897e798000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001464594574587f48975d30ec0610e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cda38840bbbec7e9121fb883d580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ba33de1e29880722884e022b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c1a2e49cc2118be3a1da97c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1415df4508ae939251850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e3f7615943579806286 0x31751df3506faf9889c20059bbc05890111c0a1335607e1c7c1aa58e6ae0717cb60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002110c4f5d9a221a635c3e1f54c2f6ffcdea0a88a5710da8acc4b6729a4bdb84f840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a10f4bd076c26a5da6ac96eaa32da99e43c3c8312264b438168a2eb6073310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066281d1f549cef1f3e1c3fa1ddc45e8d3030932d603ec23d649ea1c785e9a9b174000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b82edf02f83acef27204fce51025d12236b237dec9be71d6990c46f4d4c97000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000905b7fde0a2fc9624d88b9604e28c3f0397dcac754e91345e388ba911eee905ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032fc66e213503ff8c5a716d2671a35251a1ee2749f93ab2d3989848c32504780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072011e9848b9310d59ef82f60880a06d9c50a3103087e086a3d69f9e0c0aa28a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e9b76973b62757ba80f965ebe500964726010fafa2f352cb0ee2fac2ef03c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000384d1a6687a11df463b650ab9796429b7053a85f3f04507bff96c7362af859b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cfc06ca825a8471b59e367aa3618276ae8c1d605a39dd772f26f47a2c4d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012ac34ff1b8a5813657c5f629d74a24743bd32083095c7d7553578f150d29310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037126ea40cf38ebb9fafda7bb9accdf62e04c5a69623ab5da60a2e3a325b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045dd02ecc3c51c5943360f25630df38056e44d88f6aa7eee356179be5fd53800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000154dd4fd3cf6b9d72dbb481fe33d83f8bf24463dbdf83b4af9a4b58419820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000becf759026bda9d3170db1c959d9cea55aa3045c6d53718c9e264de14e6300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005aeab83c0a0dc84098e6bee6a5cdae39b3799da58f98f40f5da6ae3a9b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186342791133aefc633cf434a10ab5161c11376fedacb9820a733ac0294c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115e8f4ad7848c8fc4ce2cbdfdd55a299b74a90442bcb755b53a383344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260c6396a008d1720c10862778501e17e29c6aa098bfad6753e2e7b6d180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027169d5db7a30d671fccf35e3246935a1a0c3e99e5543494b41bf091000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002de9cb9d4ef8a66696e45ca0a3df687e598ae2361894cf9c9adcba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000421073cd98f0ae3d72d509eb8e3685491b50dce8815c20daff17e420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b45b87fad0b8146101ff6ec49a1b051156c7bd14036c331edc13cb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000550fb0aa6d8f3779d47b467026d9886e5c7fc7ef2211938320e5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200f1a929805cbbdeef8e0700381c1caeefd136af7bc106fd7af8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054401f7f85a9e3ba95880d5c738d0e1ec2984a4d82f1db27b12e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012bcc5031589381ca12f9718ef394722cfb15b6ea1757568c6da8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004093704eea6d8fb6bca4e67a31ae224bf3fed13e94711ec3d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a5f3b650b1f27840df69f456429f014403e4b11d82ebcee9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002666e9695ebcba1feaba5cdfda571737e81a3d22aa1fe07b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000325e8f3b9c719308f1cdb2dd7c66e1c62ada9e85edc4c63c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b58da71b48375c756bbaa75170e3c19f1575786b691ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e69a1c178ec8bba9515b2c1b5eeb4cc2e165c634b9271e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064f8b6ffa3806c45dfe47e2496dae5c484827853144b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000339d38529ac21c39828e22c9ae4425a2b73bea55414580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9fd82ad4656ba274d377ffa47de2176bfdb261307000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fc2729a9356a1ba95b6510c9a5afab1cf1b0b96dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bf557bb9ba8131d1c85b937fb64086a9e947d7cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135c2bf1fa84371642a40a9d4c2d6c36d68b3c0a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e5e2df7d04ec1c137ccdf987cb07633ba7897080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020275a32b9665922a99a21d831620e2c850e9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a8bfd9af17775f39d3fc4a68b191f10e066400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000290dd143e91e40da64e4020e15e6811a0028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000237f5f816acade0f599d809d059f9e32dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e47603a73596750e82324b18135f29c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021378d4ff61ed94666500ad1a80e8b8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c3f144257331ccb65c203793dd6938000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001442405002934183f1225b60e77ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd4540822296ee3ca201d051ca40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c23743b83b470f39d6ced54a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bcafd91c8b7e20b376a60b70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c614fda0aef4b396db75f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b3205960867ab38276a 0x6e23a7d4147fd77ccf8bfa46ed0e8392caf863148f242b7e9d036636b492d8fa0992295d890d68aa9c235e28d0f8c368bd595f596 0x338c95dc27ee345c2a8b848d206c941e8853dcdfc1f4a595de8027c2f7bc85ef94032fa6c54e0af63e0c1dd01851bdd8645030710,
  BSMonomPM.mk 56 0x5bea96d9a9464d695 0x23064746c62211ca3e7e true 0x3c9e3c500d5420b7e3060e48e3e189087dfaab33af2d80df02ec749db69c478116000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289a9712dd86fd9ae67df6284fff10ffdf653da4f711d14810786fb8106311f63d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035643f6171b14a46e834e09767e7c4ba582ca81ac2f5d379835a12d2c28a5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007db7018cc43e5f79cd6b3eb6c66472b398d4089a3f99f8c02b961461fcf4b3a5bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f57116adc7675eb188640a2832e7269b82efadadd99a85416a0002e2320a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b21380bc717420338104fdc5720765db322e0f87b71ca3a3f8c85596936d98a5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000252f56a0f4f5a4f887305f9a2780138c990aafa6695fb1894f4d8f75f766b48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d042433f4f7290c30ced600333e9f4e3aa63bfc80fd2cb7f2c822a8a83b1a7f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c2c3ef984ada322219d4c637d2bd0491e64e241452079542cc3250289337800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045dac2761d177ed9f0e7e86d1c143042e1eee8285f9825996c7124144437928b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fe1381b838df161e8142bb7ca72ebf172dad0b03808235530e3cf6bf64e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000173f626bf5e8861068d5e57e6915c43e9883ecab277d417844ddcb2b45330d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031a563d48814abce24f645bfbceb50414d30fd68e48fe5a341d4de5a0dc08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005750fb9b9a1672ae549f9b2483677b2fe4279702c96e05af2707bd2ccc06280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013f7785cf46d57b070aa961680c740a19e623a27fc50cdb682209ba14d620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef820690d27e9ffceb22b64843ce2ddc3c8ca27677ad1d100aeb2c58357b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058163b270f6d3c57d6779f37aef5c1fce8f0ff063e530b7df6a80d5d12800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ec24eaad09150df113944771a15bdf160f291ac38a30d3c4c0d11c6d1f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001155244bcbea2952d2d2a9190f46c6df7e0fa94f94c8015448c66f6b70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303e7da60e504a9a8cc8b6e7742741ae9e061fc708a1d3a28e139c6ed1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000281231940e2a8da19bd13321386bffa4b145bd7d0358453ca6a7a987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a8ec636ff0b1fb5d869f7862b3e36f03786fd3f9f969b7e9fbf5eff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004572537461c2c0744bfea858860d3d79aefb974cb66bac541514f5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000378ad1f352f26e92259388c4c2332101fe980b5c405f7bf6f8a5362e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b8ed3ef1feac3eafd0237df6ce750dab42e08200cc7e3c8eccdbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296ebf8e3bddc49ebfac0ef92a85fa4d24045129a1939bfda9f52000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cbefc24b467681113de783307b244788efabf235b0c621ec5ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018646524dde62a8e1ac729ac8e39fdc5069e1edf8e6f8543ff4f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000489f2f5f19eb7c61787991cb3867d825b3046db8f5e644da5f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b57ac685585ad299ae7773c319048c3a2a155919f5f3740b0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c1126f36dee2e889f78b42acce2427bf40dfba4a37880f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000428c1e2ffd1cd1cdc09c585bf3a52ca10f3596b9657c625880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b50c2f5b439387577628553ca1068a6878d4bfb7a3bdf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000132b43af3aaf42c6b294c489a4f10b5e8cf689db0cb8d7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000781765b4be36ea136bca75275acc84d7029aa030087720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044ff4f7e2a3152d2eca5628c8b934897db6f824a342080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002156290c6ee27492ed835b73e64300a81819443df4400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0906c66fa84b9f0e71c63060b94830ea53ff9c640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000702f26f911a68a42b2ab270422190cc93506138d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d7634cf47183af5040264cfdb474ccbd1a3ed9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000119d51afd1567ca2331c78d392f7215c473c3570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a5b0011e92e9994e8077f373835db27be7f820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000205fd2c90332febfc1ecf6c9755220e0d85e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000347fa0581c2cd8db815ff37472be88eeece00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a49aedda5a5ff06a6f97b1128240d7837000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003037632cf34d76c776abafff528115bf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025787cbe74ff796dfc623e86eab8d15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f0a45e743abe3b2040497bd49f62c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a8a049afa1547038815c644aee800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3ca8091f3afff5d19b7ee78b9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e7ac8b5a0a3df33282ee8fab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c06568293125152d84afb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e2fd26c7e5a0dfafbf9160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030a2001f2c13e7cc253e 0x775432c618a70cf426fd082e0dfa7195cb70dc8d78440f7140b0fa9dfbf56751f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f429ca9fe8a4b65f7e75255790b43671706056bd3c2108285ccf1a853ee1bc13480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005044825e3956749f10d97b4e1b43e5dfb03036d47d95d51ba55793663ca9b4fd8f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b64308ab2631abe350304ac620d9fd8f456720e7a530b388514faa951415800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a27214bb4471ffe13fbec7150721058d60f43beb28d8e83a151eb22dcca0d9a2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012ab9a72ed4f40674c5b624a12fcf34d579b017fb02e9cc857f70f99ed2de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a900d952a142081ce420e2908ab6aefac7292844583ce9bcf0583ac0bfa8be02b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a9f24f7c1cf6f3a1b20a2180b50c9b22a46eef8a48e207a87341dc8030a2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068b4818dcdb973187a0562b11459367a77da208a2b461dbd25d12e689a1916adc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053e19b06d6947a8a927f7c343e7de9b6bbaf36842d52f510009ceda94970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a34f1372d43b833c63389e371f2c720518cc2765b28334ae391647455414625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042ccbd0b28187ba1f64a9baa769dead5782d10b38e7060221f1ba625c5b7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbcc0ae0122a52c8179e56f935e115f96d960b98daf5b82d3b32bd0742ded680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000211b9b8313d3642580b6957a8f10d5a642438e16d63297202f7415f562d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025890e7e437e2651f331068baaa5ad07ebf43dc35aec745474139b2ee6a9fb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af5c5a7f5bf2d867ae26b5e06d510b4954e765d89294c1a8e54959595ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058defd5f32b7ce88a284da759d490616d7debfd0f1f12a85d00df37e0cf7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028ace82aa7d646240f33ff3e2d67263fb0380d4c47d091377aa62cbb880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f39c0e58ed49e494766fa0e7eaa2c02a53be294f477c3a6970974330fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d67f6e7543dcf46dcc1ba7b4e795d84760254f9862acb3d14634a6380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db604bfb392fc5130d8bb286efe199078e38a7c2c420f0750cb2cdbd30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da855d8e2f3ebc0a50e75b54d901b3a406431f1f32d6a1d16d3200c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb26902756ec42c4f067c3b5263f511e2e18765c99ed913053bf0f408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149cfe0c9e19a31de42dd23de937047030f60c551ee4510a66f66f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c5add2a37dd3d9d5e38c36bdb75bbf099f334ad1a12ef68ca191de80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017cc49b04edcdc23d1ab896d4e35acff1f4a9a256fc9627e26a8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082f75a94bde6dee5a724ded84a480dd8bfbb0e7303181ff2dee740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152ef7194bec78e0287f675ee8d5461127c1b66e0cd2d22b5b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044870fd55abbaf1810eda59b364d88151876002c1e148e7468b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e99a4f38bcf0599e88990372bd90e4b4605c899ba1cb182740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c4ea47d647df341a03a48f1d73b50c143b1b764630920c1c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007cc6a6bcb27b05f370e665f54f8c2aee366974c0b8555750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009349e5bf5547165285d022fbd45cff6c56e2570f729a71480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003387fb1d30b2a7d249813b7175486d7d483b046103cdf40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000258664eb72f0d778eb06ccb103a8c1062ce0bc8e1c9f5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105d35ce9043620b706410ba7d70c2b16ce96cfe21680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000770c88f35d5f598a092791aba136ed311cea3e90c46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f5d5afc0029898c9be86c8a442a3dab990afd2c6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123b60268b18a9d0e8f8cdfe78e852e96b3cd0b6290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8a27dea8b2f3c4066a14c3ce9e0ab823bc467140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000223c7cb955fcf245f4b9306497fb6c764aa3fc780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018dea85448d1a9c8b5a60b75d72c5cda503d70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030df0ef731ccc077c3e75c7359d86d9afb9620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026b45195e0fa86437f9f48d57feb2d5091e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034598c9acb7423c57ebb67c69d0075b18b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f47158d0eee158501b9cc446bb1e56800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028aec84ae4d961dc78efeaf21b5d78d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dc3241e37ac54574f34f2c24770ea80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014ffe51dca41025a0a3b840afc6a900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c35d712f93d726726f12e9b87000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e1699a0bac605b6e7fb6786300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230d29dc4376ecf840edddca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089a225d200b3b333e20a1e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032cd25a7c9ae7c30fb7a 0x3f2fcc5f2898c3f4289190b31a78ed619832b413ac6202fdc5cd94a7035fd684c719e5a7f65235a23b46d2c45c9376768f998e0d4 0x86e7b70fbd079e87b28a4ab580118dc7e5f24b54831cc44fe5593bac63c3521cba5fc3ef7337ac217fc3edbd9b3c6df63d8975538,
  BSMonomPM.mk 56 0x357e7043aad55944c 0x1b9160c7ab2a9b058869 true 0x520ad55e03b6ef0ad6611d92ec2a5796c2d51ea4c7ea1cef1df5f5b15f1b8816e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8c98a4cd62805d84f38367afc5c72f44950ad119861357eb7cc3a692807fb0b7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037d2d7e613444972eb3e679bf03293728d34540417d67df811282e4b0e1093d5150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000381ff55ad42776d3da470db782473d0f89575faebefdec83e67bddb524de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071bb9abec97bd653f2d1505dc905dce51927b0ea11b223909af27926b0bdbe30280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ed205bc0fc9ba1b04b838d8ec8dac9a9b6736d2880531d0948f64eb737b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007733f029aa35b60f62e08a9882802ee1a6e5096f1b494bc6da034c9afb626aba58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae6aa61ae446d8f3790a50e8d317dd20850ac9ff7050c3918e45268f361940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a75866e51c091092dbab2f28b0bb9b8455cf17b0771bb27b691b613d28f87614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121925cb2766195567962b1c9533aad18ffdd93531f89272d80ffdf9e030a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e49a402323ade2f5a7cf042511eddf94f525e1d7d375580016f7b83355ed7a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001071f6923e6444367d75bd9e8cde171eb6fd8b3496ab41411eef9ea9d087000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000881dbd65d1cd2340954ea99023b210f5bfca5a3902b5f63b6b9805b270602580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092e1d4b04fddcbf9cd62ed862003cccd3402a54515d8ab5363bb44bac3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8199622d9753018302dbcb0c35f813011c632ff94a49e9d916c5b8e3005a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003633fec0b8d5958428e42d86048605c5c3355418bdc6a2c8ed5403c4784000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041e9f4ecf3f9872114824a74747ecba0153a920a54300c59b8ce8f0078c180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000de602db9e06cb55d9c24e79b3d43df12b65f21aeeaf8942b0b1129d3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077a7d4985b5f828189f283b288b636232e6723416ea0ec5493791af2a4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000290aee1461d8db49e04ee1b83d631eedc9c4ac9369555fe3ac2f893d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a73a09dadaf017c4ed15900f79fb970a93046fab5bbeb30d795af10580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000597ccfb58d691ad9efffb082bda4a25b788af612c78180f72bf8044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6095a1af13a7b2af3af45cd9decb65f2e370355492ac8809e6d79228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092bb2585f7f23f3d3bb8611b6ac6ae8d042337353b895aa9b8ebc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b9580b37d650de91f443d54a64e1d384ed22b20dbe6998369eb9f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b748c889e0fc0031c8c4b2c513881747f36fec14949413ff976600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068e9cdbe8af4be9e2de92467d3c608906159c2ec178da072edbda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afe5b197d64dd7b1769e1dc530df8f0fcbebcec4ba51404f25c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037edb01c81f289a1a1154ee5f69bec42b1380f9948c065074970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000824d2355a4469504379770f801d15676cf5de081bda6faabc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178e73903a6c45b231d0c0b1a0dd47c77b91e991d2caaad311000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a98033d6ad7abca4b0909e3808efe3eadcfc4bcbc58add4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d0a1ea74ea27a7fe0b76c9cdfc8dc9e2d9e10c6d36aa87800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ed88e73b4acf57e7137cfa3a12e5ad21393c4b621e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208001b9059612228ac3b941651a0af578fcea5fb6098c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b252163c5a1630107e707ffdef5d51999861ffdea1d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000691f579e1e0d9526de02b0f5e363be86c83acadc8b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dd9069bf62306a8bbe3158405d7db5838e06b0a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001062e9d608cbdba8f4e7c7f461329a03e0816ab8ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d54ba153519f5dc7556c1ce2ccaba0f1b61f1b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f37feea6431b06d61ec8ba41d11f87d39b23108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001404e156cbcfb5c25e0f0c6d4c1c17e777f10200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cf668fd555ff928c98718bd84801c7e942f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020782ebb8d5ecc6f1a042a4e2cc7d3f51000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000302cf8c53e49d11cd3aa20515a170169c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002432f02faf38b0226a646253c73befde00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002505a48d0c71295bc9d3d257ba6e1028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f43efb22a168e7e4c4fec4c1f56780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012ae4db81e0815f71dca912721cfb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a911dfc6bb3092ed1baa718c9f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000514548b7aa92520b75c5b8b1ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da579cef26e52e1bed2ad0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075473bb168286e29a791d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000273687d15e13cddb9e76 0x29c9a880e1e7f60c05e7ac160c8123a9809e20cccf555d5df967168a4cef55038a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c26cd01928f2b40b418259a298167c690e344feff7c116e5f77dfe053794d484e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000615258df7aac574a8bcef56309bdee41471184f359265fb7cd9066bebbf90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057b734fc98c0974eb4734930fa4faf54351c380016ef991dafd3e1d84457e5cdbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd8e02180dedae7790793d07f7de84093fd8dc670ee6cc9d8ac6fad088a38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d2063d506653147108a1fc662f663d6b3d66ad09b04c26ffbece358bcfea8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065e6aeedcdbb3ec7a8f3ec1145dc41a0544fb981cf59d900f36ec5ca17dc200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063dc5718506133a905cbec26fca0d417ac52e5bf50f5f4374ac1b0b6eb43780220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f4b50aff63f850e52eb0cb180e39f780ee64b5ff495b232309d455e85312c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031e546cd6b1e31cfd860f2a417c1a4b7755bcae03069fcbb5af005ad5330a15200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001271931e3b00972f3a1f52bdfb2714da0611333ad1c4c4701915e6b965b81000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c395f232a5779854bdec83ab96436aa98d81f7d2cd67821cc90c245c9822e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cfd5d444ec97790f3961085500930dde29cf641754f11073f1e896636148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fa0abc7f3c72ad20df93fe5d306c6e292aabb831f2e2c940e9ac64121c3240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005da237d7d1182fb35631f2e7fe3b5b9a43fc84f6cba6f243a62c9ab945c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b08c83d2d9e81547f7275555c8e139380a907842fa43687dc089e2f4840740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca767336c559bab7b49747e223d4d91c6468e3a99ad225748935261fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016f5de999ccf182b52ddc523dfcd1fa64295efca13d1622aa4d71a7f78ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000635da6c549bc032b651aa87a77a3bc3d9f63f3af39d5906c0522e527000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024824ef4734870e5e121a92c566a5d9eacdeb693fe97416b3f6971e6540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb7565a37657d2f457a3b4c18921e9dbd032393f85f9525b1814d86000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cf9fd2abb42962088b4f603bad2fbc7b86c3ec995b257287e5400ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da8a5e8160458605c2af3422d46a9e62eee19338f85441d1a831a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b59223794fa67f953b18966d72f2c445b56538de436ef9006ee3b66000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a63ca4ccdf2a741f518bf55afb87d82739283fde41cc91839d5ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020e4fc0db34442b9f95d8401e281e19c1da41cc2501206405b643400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e5fd31b8df3d9fc4b7d155952e1a51922ffb598e22c2ec095fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013b879457df4571eb39edf88c21e58ea06768ce99ea5b72d21b0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027164a378856db3d12521236565694f1a90d99510a41f57610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000958c5565505172a387c61ad3cb37ecd54274565ec6350c5d9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001974a21656992ee72b4d57080c161eee77d6b0cd4799124ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037ee8e679693fe911a84d266b121f00a7ca030094699ccff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccd7ebae717498fc27699fd7728eb50e8abbe9e121cff4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106ffa6871aabd0c1ff9766fa4cbc39b5c626d05fdf7e06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f40b4b6c9bc8e0d55cad5f4f031140f90a58401670f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c58e309c40a8822add8ca9e2d77fa198ae63efcfd31800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017699726606287ad3e621df7371a44863361738ba3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab990e026a1f7be4dedd07e4d57bce0c7252c976c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000538a4cb8546641d5956bdb15ffaf32e0dfa4d77ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017680863e3631ba83434d02d87ee57f58b1fd271000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd6d7fdc99a33b2a3a74f66b1eae1e4ab13fba00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d41e0b5dbc35a34de2f46d94578fdbce6dc200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa3e279a5a24e889dae96160cd6eeea589dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000305e46dc65569dcc5b8f69d96bce2bd19f50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240c27ee2c0e03cc1b22c12d9687470f69000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c3121e52fc027cada88b11eaff66a6d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020945c09f352e7a8de481c1b473c177000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf6a0015fdf9d705d3046bca025be80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011fbf23924940eab42dd7f99fb8ad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000abae8be3143dc72bb98c2266a040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005101b1ddf104c1b306aed1904400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da35775b12904a14e263020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074b42fb29e6637f5a42228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002710cf0dea1ae871e6be 0x5ccfb30e0b878df85a34241e94b570e6372c4ad2340c534910ce5fe46553792b65dc8d4d13d08483195328d94c952e59b7f6247fc 0x2b91989d038ead279e84f6a8a4badf2aa7cacc54c2f6bd414260adfc7b21f37e69731f3b12281f3d52ccf11574b0d5423f3356326
]

private theorem c2_LHA_3_hne :
    (bsSlice 12 4 raw_sep_bpL_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LHA_3_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice 12 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_3_r0) = true := by decide +kernel

private theorem c2_LHA_3_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (12 + 1) 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_3_r1) = true := by decide +kernel

private theorem c2_LHA_3_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (12 + 2) 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_3_r2) = true := by decide +kernel

private theorem c2_LHA_3_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice ((12 + 2) + 1) 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_3_r3) = true := by decide +kernel

private theorem c2_LHA_3_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 12 4 raw_sep_bpL_cH_2a_uvs) c2_LHA_3_pms = true := by decide +kernel

private theorem c2_LHA_3_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LHA_3_pms ((c2_LHA_3_r0 ++ c2_LHA_3_r1) ++ (c2_LHA_3_r2 ++ c2_LHA_3_r3)) st_LHA_ccc3.1 55443476267163 = true := by decide +kernel

private theorem c2_LHA_3_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LHA_3_pms ((c2_LHA_3_r0 ++ c2_LHA_3_r1) ++ (c2_LHA_3_r2 ++ c2_LHA_3_r3)) st_LHA_ccc3.1 10814465542502 = true := by decide +kernel

private theorem c2_LHA_3_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LHA_3_pms ((c2_LHA_3_r0 ++ c2_LHA_3_r1) ++ (c2_LHA_3_r2 ++ c2_LHA_3_r3)) st_LHA_ccc3.1 555598515895 = true := by decide +kernel

private theorem c2_LHA_3_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LHA_3_pms ((c2_LHA_3_r0 ++ c2_LHA_3_r1) ++ (c2_LHA_3_r2 ++ c2_LHA_3_r3)) st_LHA_ccc3.1 52452288283 = true := by decide +kernel

private theorem c2_LHA_3_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LHA_3_pms ((c2_LHA_3_r0 ++ c2_LHA_3_r1) ++ (c2_LHA_3_r2 ++ c2_LHA_3_r3)) st_LHA_ccc3.1 14715242085 = true := by decide +kernel

private theorem c2_LHA_3_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LHA_3_pms ((c2_LHA_3_r0 ++ c2_LHA_3_r1) ++ (c2_LHA_3_r2 ++ c2_LHA_3_r3)) st_LHA_ccc3.1 3427872213 = true := by decide +kernel

private theorem c2_LHA_3_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LHA_3_pms ((c2_LHA_3_r0 ++ c2_LHA_3_r1) ++ (c2_LHA_3_r2 ++ c2_LHA_3_r3)) st_LHA_ccc3.1 837653429 = true := by decide +kernel

private theorem c2_LHA_3_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LHA_3_pms ((c2_LHA_3_r0 ++ c2_LHA_3_r1) ++ (c2_LHA_3_r2 ++ c2_LHA_3_r3)) st_LHA_ccc3.1 275323383 = true := by decide +kernel

private theorem c2_LHA_3_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LHA_3_pms ((c2_LHA_3_r0 ++ c2_LHA_3_r1) ++ (c2_LHA_3_r2 ++ c2_LHA_3_r3)) st_LHA_ccc3.1 139443208 = true := by decide +kernel

private theorem c2_LHA_3_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LHA_3_pms ((c2_LHA_3_r0 ++ c2_LHA_3_r1) ++ (c2_LHA_3_r2 ++ c2_LHA_3_r3)) st_LHA_ccc3.1 27421068 = true := by decide +kernel

private theorem c2_LHA_3_hj :
    bsCheckConv80JoinFast c2_LHA_3_pms ((c2_LHA_3_r0 ++ c2_LHA_3_r1) ++ (c2_LHA_3_r2 ++ c2_LHA_3_r3)) st_LHA_ccc3 (55443476267163 + 10814465542502) (555598515895 + 52452288283) (14715242085 + 3427872213) (837653429 + 275323383) (139443208 + 27421068) = true := by decide +kernel

theorem cert_LHA_ccc3 :
    bTube2DEq (fStageC2Chunk false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_ccc3 = true :=
  cert_fStageC2Chunk_v10 false 12 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a
    c2_LHA_3_r0 c2_LHA_3_r1 c2_LHA_3_r2 c2_LHA_3_r3 c2_LHA_3_pms st_LHA_ccc3 55443476267163 10814465542502 555598515895 52452288283 14715242085 3427872213 837653429 275323383 139443208 27421068
    eq_pURev_bpH_cH_2a c2_LHA_3_hne c2_LHA_3_hp0 c2_LHA_3_hp1 c2_LHA_3_hp2 c2_LHA_3_hp3 c2_LHA_3_hpm c2_LHA_3_hs0 c2_LHA_3_hs1 c2_LHA_3_hs2 c2_LHA_3_hs3 c2_LHA_3_hs4 c2_LHA_3_hs5 c2_LHA_3_hs6 c2_LHA_3_hs7 c2_LHA_3_hs8 c2_LHA_3_hs9 c2_LHA_3_hj

end TruthMines.UnconditionalPrimeGaps
