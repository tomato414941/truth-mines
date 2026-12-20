import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_HH_bxc3_p0 : List (List Int) := [
  [
    Int.negSucc 132827779891791, Int.ofNat 250074325572786, Int.negSucc 207216801517178, Int.ofNat 147479455258207, Int.negSucc 84448850550990, Int.ofNat 30742552819347, Int.ofNat 5490604039523, Int.negSucc 22225864243278,
    Int.ofNat 22970063201504, Int.negSucc 14429483129985, Int.ofNat 3579172547987, Int.ofNat 4647247928052, Int.negSucc 8297664643148, Int.ofNat 7953289076033, Int.negSucc 5473988041254, Int.ofNat 2714481043763,
    Int.negSucc 766774333262, Int.negSucc 141672455567, Int.ofNat 319025650862, Int.negSucc 193360991449, Int.ofNat 52104122206, Int.ofNat 9274194269, Int.negSucc 11545767354, Int.negSucc 409826751,
    Int.ofNat 4341255720, Int.negSucc 1226071920, Int.negSucc 1585650677, Int.ofNat 1331005876, Int.ofNat 134904606, Int.negSucc 671508009, Int.ofNat 152043527, Int.ofNat 359097620,
    Int.negSucc 233449294, Int.negSucc 234521591, Int.ofNat 442831546, Int.negSucc 186789600, Int.negSucc 234603608, Int.ofNat 414397327, Int.negSucc 221965906, Int.negSucc 129936545,
    Int.ofNat 320618576, Int.negSucc 216339982, Int.negSucc 48347565, Int.ofNat 223354444, Int.negSucc 173136571, Int.negSucc 14105957, Int.ofNat 146020388, Int.negSucc 119619543,
    Int.negSucc 6015412, Int.ofNat 94075275, Int.negSucc 73290539, Int.negSucc 8187812, Int.ofNat 57160183, Int.negSucc 43444456, Int.negSucc 4255583, Int.ofNat 44525885,
    Int.negSucc 29538414, Int.negSucc 21756673, Int.ofNat 31647245, Int.ofNat 443749, Int.negSucc 17369619, Int.ofNat 9063510, Int.ofNat 3014243, Int.negSucc 7952875,
    Int.ofNat 4749974, Int.ofNat 2553143, Int.negSucc 5554300, Int.ofNat 1555777, Int.ofNat 1675724, Int.negSucc 2199508, Int.ofNat 1730471, Int.negSucc 233419,
    Int.negSucc 500542, Int.ofNat 628287, Int.negSucc 530884, Int.ofNat 288024, Int.negSucc 152489, Int.ofNat 59076, Int.negSucc 23255, Int.ofNat 7033
],
  [
    Int.ofNat 68701528930308, Int.negSucc 129038793788432, Int.ofNat 105987168099293, Int.negSucc 73748537494084, Int.ofNat 39616624035397, Int.negSucc 10521972327009, Int.negSucc 8887653201018, Int.ofNat 17282456021700,
    Int.negSucc 16491317512302, Int.ofNat 10313058030184, Int.negSucc 2865768827864, Int.negSucc 2824556172074, Int.ofNat 5491293563615, Int.negSucc 5453097285484, Int.ofNat 3890426087301, Int.negSucc 2038370302326,
    Int.ofNat 669203408129, Int.ofNat 13444887573, Int.negSucc 184021846638, Int.ofNat 123481625068, Int.negSucc 34382163915, Int.negSucc 7307401854, Int.ofNat 9061051712, Int.negSucc 103605842,
    Int.negSucc 3361576988, Int.ofNat 1265576881, Int.ofNat 1104935868, Int.negSucc 1255784690, Int.ofNat 200365463, Int.ofNat 422834613, Int.negSucc 253413601, Int.negSucc 77378586,
    Int.ofNat 69607374, Int.ofNat 174252194, Int.negSucc 273667720, Int.ofNat 73968812, Int.ofNat 223463210, Int.negSucc 328418042, Int.ofNat 149401108, Int.ofNat 138137441,
    Int.negSucc 277064346, Int.ofNat 169908624, Int.ofNat 60256698, Int.negSucc 200445018, Int.ofNat 143753137, Int.ofNat 26002780, Int.negSucc 137808459, Int.ofNat 103875657,
    Int.ofNat 19133897, Int.negSucc 99323795, Int.ofNat 64339183, Int.ofNat 26409195, Int.negSucc 71301422, Int.ofNat 26888401, Int.ofNat 39189959, Int.negSucc 31575132,
    Int.negSucc 6632576, Int.ofNat 9538582, Int.negSucc 10098286, Int.ofNat 9774869, Int.ofNat 10638842, Int.negSucc 15530732, Int.negSucc 3327924, Int.ofNat 11658677,
    Int.negSucc 2293687, Int.negSucc 4224061, Int.ofNat 2915480, Int.negSucc 1953952, Int.negSucc 1017768, Int.ofNat 2693112, Int.negSucc 1008093, Int.ofNat 311138,
    Int.ofNat 404017, Int.negSucc 617527, Int.ofNat 382506, Int.negSucc 273156, Int.ofNat 108007, Int.negSucc 53916, Int.ofNat 16253, Int.negSucc 6198
],
  [
    Int.ofNat 228720307474413, Int.negSucc 430847216975358, Int.ofNat 357824556828115, Int.negSucc 256358309374214, Int.ofNat 149707465560561, Int.negSucc 59106487271025, Int.negSucc 2134288588139, Int.ofNat 31129340953988,
    Int.negSucc 34045086517079, Int.ofNat 21968054642916, Int.negSucc 6064238519455, Int.negSucc 5996654451909, Int.ofNat 11302061605210, Int.negSucc 10801597336322, Int.ofNat 7284942276805, Int.negSucc 3444509962078,
    Int.ofNat 805390769232, Int.ofNat 361738444321, Int.negSucc 527616701089, Int.ofNat 303312524017, Int.negSucc 83439792400, Int.negSucc 10644819739, Int.ofNat 16286579192, Int.ofNat 84502509,
    Int.negSucc 5937515077, Int.ofNat 1868830178, Int.ofNat 2165635833, Int.negSucc 2112611969, Int.ofNat 186643122, Int.ofNat 751811038, Int.negSucc 325700542, Int.negSucc 231588787,
    Int.ofNat 111946671, Int.ofNat 391261782, Int.negSucc 569632462, Int.ofNat 172800112, Int.ofNat 411625922, Int.negSucc 642726683, Int.ofNat 333984645, Int.ofNat 214153874,
    Int.negSucc 520635364, Int.ofNat 365035199, Int.ofNat 61127606, Int.negSucc 361712606, Int.ofNat 300120933, Int.ofNat 4353830, Int.negSucc 237876371, Int.ofNat 210571525,
    Int.ofNat 1126033, Int.negSucc 163304324, Int.ofNat 129276659, Int.ofNat 20628065, Int.negSucc 112281209, Int.ofNat 62371546, Int.ofNat 41714891, Int.negSucc 58922486,
    Int.ofNat 10270584, Int.ofNat 17850075, Int.negSucc 26956535, Int.ofNat 14326110, Int.ofNat 19341231, Int.negSucc 23764197, Int.negSucc 4254358, Int.ofNat 17654969,
    Int.negSucc 5409769, Int.negSucc 6037715, Int.ofNat 6129544, Int.negSucc 3269895, Int.negSucc 1898199, Int.ofNat 4337653, Int.negSucc 2118175, Int.ofNat 552605,
    Int.ofNat 699160, Int.negSucc 1051408, Int.ofNat 728243, Int.negSucc 480351, Int.ofNat 210829, Int.negSucc 97234, Int.ofNat 32343, Int.negSucc 11439
],
  [
    Int.negSucc 209670874105019, Int.ofNat 391156280834154, Int.negSucc 314333972884798, Int.ofNat 209321787602669, Int.negSucc 102150676210069, Int.ofNat 15831899295038, Int.ofNat 36358314163028, Int.negSucc 53347390193803,
    Int.ofNat 44085057701527, Int.negSucc 22262835042118, Int.ofNat 538026557956, Int.ofNat 13379763224164, Int.negSucc 17682788167818, Int.ofNat 14881570692878, Int.negSucc 9099203694197, Int.ofNat 3749822638137,
    Int.negSucc 460461698861, Int.negSucc 770768449370, Int.ofNat 766101966839, Int.negSucc 375705191386, Int.ofNat 77019993033, Int.ofNat 27501416790, Int.negSucc 20696225052, Int.negSucc 3391916511,
    Int.ofNat 8376878444, Int.negSucc 1265031643, Int.negSucc 3523092970, Int.ofNat 2313473375, Int.ofNat 536676782, Int.negSucc 1266085983, Int.ofNat 146667393, Int.ofNat 710872092,
    Int.negSucc 332311765, Int.negSucc 561814713, Int.ofNat 861153983, Int.negSucc 290668385, Int.negSucc 523274924, Int.ofNat 826705336, Int.negSucc 415137142, Int.negSucc 280541674,
    Int.ofNat 645185771, Int.negSucc 429940198, Int.negSucc 97374733, Int.ofNat 446187823, Int.negSucc 349372121, Int.negSucc 21478628, Int.ofNat 287035593, Int.negSucc 240655419,
    Int.negSucc 4853390, Int.ofNat 181057801, Int.negSucc 145723777, Int.negSucc 10624459, Int.ofNat 107257706, Int.negSucc 84666660, Int.negSucc 3296305, Int.ofNat 82230425,
    Int.negSucc 59066127, Int.negSucc 38509178, Int.ofNat 60519855, Int.ofNat 65082, Int.negSucc 32645769, Int.ofNat 16567178, Int.ofNat 5808185, Int.negSucc 14398966,
    Int.ofNat 8640281, Int.ofNat 4633705, Int.negSucc 10368197, Int.ofNat 2838492, Int.ofNat 3240987, Int.negSucc 4077770, Int.ofNat 3216355, Int.negSucc 418381,
    Int.negSucc 951248, Int.ofNat 1168821, Int.negSucc 988777, Int.ofNat 532602, Int.negSucc 281885, Int.ofNat 108698, Int.negSucc 42708, Int.ofNat 12870
],
  [
    Int.negSucc 91587776369031, Int.ofNat 176839545958995, Int.negSucc 158644708593499, Int.ofNat 130998494574734, Int.negSucc 97715902961338, Int.ofNat 63501902637456, Int.negSucc 33046533624559, Int.ofNat 9936684332435,
    Int.ofNat 4204611512856, Int.negSucc 9961253656070, Int.ofNat 9625462733901, Int.negSucc 6189175438810, Int.ofNat 2285048559652, Int.ofNat 491849651279, Int.negSucc 1695693288048, Int.ofNat 1685217871099,
    Int.negSucc 1110127797723, Int.ofNat 505032921663, Int.negSucc 122367771797, Int.negSucc 26569491734, Int.ofNat 40335069126, Int.negSucc 15096568149, Int.negSucc 1695867004, Int.ofNat 3834604149,
    Int.negSucc 578396071, Int.negSucc 1191790760, Int.ofNat 755133546, Int.ofNat 47652256, Int.negSucc 189734533, Int.negSucc 47795028, Int.ofNat 124207595, Int.ofNat 51365956,
    Int.negSucc 225757260, Int.ofNat 209772297, Int.negSucc 39450948, Int.negSucc 131468482, Int.ofNat 186680843, Int.negSucc 116688697, Int.negSucc 12041136, Int.ofNat 109587468,
    Int.negSucc 116970494, Int.ofNat 43196853, Int.ofNat 47674847, Int.negSucc 85461043, Int.ofNat 49506537, Int.ofNat 18695073, Int.negSucc 56774059, Int.ofNat 38729918,
    Int.ofNat 10871418, Int.negSucc 41463621, Int.ofNat 24139283, Int.ofNat 14400098, Int.negSucc 32649477, Int.ofNat 6124080, Int.ofNat 28236547, Int.negSucc 7612875,
    Int.negSucc 18771372, Int.negSucc 687458, Int.ofNat 7969800, Int.ofNat 6523980, Int.negSucc 879943, Int.negSucc 7026503, Int.negSucc 870741, Int.ofNat 5124658,
    Int.ofNat 538959, Int.negSucc 2360870, Int.negSucc 402748, Int.negSucc 477146, Int.negSucc 58869, Int.ofNat 1026627, Int.ofNat 77708, Int.ofNat 52863,
    Int.ofNat 91693, Int.negSucc 177065, Int.ofNat 33240, Int.negSucc 60459, Int.ofNat 4352, Int.negSucc 9035, Int.negSucc 45, Int.negSucc 711
],
  [
    Int.ofNat 230069653933006, Int.negSucc 432648328537074, Int.ofNat 357035673641267, Int.negSucc 251658576529081, Int.ofNat 140520874768150, Int.negSucc 45941435962753, Int.negSucc 17624040265740, Int.ofNat 46524419238696,
    Int.negSucc 46904031758472, Int.ofNat 30624567323611, Int.negSucc 10108657748014, Int.negSucc 5759684791640, Int.ofNat 13350630800909, Int.negSucc 13562424815246, Int.ofNat 9647627538654, Int.negSucc 4944022405420,
    Int.ofNat 1495847731318, Int.ofNat 180468419894, Int.negSucc 554640509139, Int.ofNat 357686222689, Int.negSucc 106110734264, Int.negSucc 12571877092, Int.ofNat 22722894887, Int.negSucc 1699290270,
    Int.negSucc 7489748628, Int.ofNat 3181459583, Int.ofNat 2234925159, Int.negSucc 2678931776, Int.ofNat 374501255, Int.ofNat 937757666, Int.negSucc 466653044, Int.negSucc 317687734,
    Int.ofNat 271352504, Int.ofNat 353174353, Int.negSucc 666606716, Int.ofNat 280041047, Int.ofNat 392393372, Int.negSucc 700594631, Int.ofNat 393593447, Int.ofNat 205417961,
    Int.negSucc 553232079, Int.ofNat 395952397, Int.ofNat 60545581, Int.negSucc 384330838, Int.ofNat 318068037, Int.ofNat 8218424, Int.negSucc 256062647, Int.ofNat 223271828,
    Int.ofNat 5763158, Int.negSucc 179040343, Int.ofNat 139350603, Int.ofNat 25211164, Int.negSucc 125692716, Int.ofNat 71108244, Int.ofNat 48012142, Int.negSucc 72044882,
    Int.ofNat 12029293, Int.ofNat 26132187, Int.negSucc 31578136, Int.ofNat 13101057, Int.ofNat 22226069, Int.negSucc 26238480, Int.negSucc 4264489, Int.ofNat 20050632,
    Int.negSucc 6925367, Int.negSucc 6863166, Int.ofNat 7370819, Int.negSucc 3653048, Int.negSucc 2088834, Int.ofNat 4871331, Int.negSucc 2525801, Int.ofNat 615878,
    Int.ofNat 784230, Int.negSucc 1195361, Int.ofNat 845684, Int.negSucc 547465, Int.ofNat 246501, Int.negSucc 111117, Int.ofNat 37948, Int.negSucc 13098
],
  [
    Int.negSucc 31979495490697, Int.ofNat 54629568723644, Int.negSucc 29756845812936, Int.negSucc 2516942209664, Int.ofNat 32121595875216, Int.negSucc 50741291285568, Int.ofNat 54565960584010, Int.negSucc 45070527999001,
    Int.ofNat 27697289005997, Int.negSucc 9230058067173, Int.negSucc 4875075785097, Int.ofNat 12096059987948, Int.negSucc 12935214458534, Int.ofNat 9804191674499, Int.negSucc 5488269122498, Int.ofNat 1969915171400,
    Int.negSucc 7926603680, Int.negSucc 607201908292, Int.ofNat 495244421265, Int.negSucc 207919314208, Int.ofNat 21083808776, Int.ofNat 30137313838, Int.negSucc 14868042608, Int.negSucc 3941564146,
    Int.ofNat 6429666126, Int.negSucc 673511991, Int.negSucc 2677489628, Int.ofNat 1556420443, Int.ofNat 569610542, Int.negSucc 1017830556, Int.ofNat 112207928, Int.ofNat 567766250,
    Int.negSucc 325913301, Int.negSucc 307197406, Int.ofNat 543596876, Int.negSucc 198003460, Int.negSucc 304616685, Int.ofNat 478502952, Int.negSucc 218210574, Int.negSucc 186924671,
    Int.ofNat 370571528, Int.negSucc 216315700, Int.negSucc 89513305, Int.ofNat 262127030, Int.negSucc 176017784, Int.negSucc 41624719, Int.ofNat 172212512, Int.negSucc 120811043,
    Int.negSucc 23767814, Int.ofNat 107230836, Int.negSucc 70903819, Int.negSucc 17697997, Int.ofNat 58732212, Int.negSucc 40485911, Int.ofNat 802051, Int.ofNat 45771644,
    Int.negSucc 40655681, Int.negSucc 24843266, Int.ofNat 42283584, Int.ofNat 3170247, Int.negSucc 23675392, Int.ofNat 7792331, Int.ofNat 5422474, Int.negSucc 7553267,
    Int.ofNat 4725836, Int.ofNat 2337918, Int.negSucc 6616453, Int.ofNat 1528429, Int.ofNat 2285767, Int.negSucc 2213608, Int.ofNat 1922102, Int.negSucc 181450,
    Int.negSucc 617536, Int.ofNat 670421, Int.negSucc 590634, Int.ofNat 298651, Int.negSucc 163277, Int.ofNat 60049, Int.negSucc 24141, Int.ofNat 6999
],
  [
    Int.negSucc 195855374783153, Int.ofNat 370417460403998, Int.negSucc 311509707527307, Int.ofNat 228386417191354, Int.negSucc 138843373104072, Int.ofNat 59916811151469, Int.negSucc 3357405375262, Int.negSucc 26788195588846,
    Int.ofNat 33856869509136, Int.negSucc 25952489301479, Int.ofNat 12312755248765, Int.negSucc 166924656514, Int.negSucc 6855932118532, Int.ofNat 8555435110201, Int.negSucc 6798540969368, Int.ofNat 3895053551734,
    Int.negSucc 1471689324683, Int.ofNat 129426236996, Int.ofNat 293427573440, Int.negSucc 244109325926, Int.ofNat 92339244027, Int.negSucc 3078105025, Int.negSucc 14148786215, Int.ofNat 3549125959,
    Int.ofNat 3567084137, Int.negSucc 2191745332, Int.negSucc 946705037, Int.ofNat 1447803602, Int.negSucc 141885871, Int.negSucc 670507937, Int.ofNat 338422842, Int.ofNat 261600579,
    Int.negSucc 322083010, Int.negSucc 77589699, Int.ofNat 369361117, Int.negSucc 238036644, Int.negSucc 130201218, Int.ofNat 349691070, Int.negSucc 234531834, Int.negSucc 69816808,
    Int.ofNat 270859185, Int.negSucc 211845505, Int.negSucc 15707163, Int.ofNat 188389772, Int.negSucc 164573624, Int.ofNat 4599901, Int.ofNat 121559100, Int.negSucc 110416794,
    Int.ofNat 5481234, Int.ofNat 73933326, Int.negSucc 64469600, Int.ofNat 1208007, Int.ofNat 38147446, Int.negSucc 36485953, Int.ofNat 14001926, Int.ofNat 31352668,
    Int.negSucc 41547133, Int.negSucc 13533164, Int.ofNat 36928235, Int.negSucc 492802, Int.negSucc 18728237, Int.ofNat 6395199, Int.ofNat 3518526, Int.negSucc 5070531,
    Int.ofNat 4238025, Int.ofNat 941362, Int.negSucc 5484072, Int.ofNat 1566600, Int.ofNat 1750423, Int.negSucc 1698305, Int.ofNat 1707866, Int.negSucc 266738,
    Int.negSucc 462059, Int.ofNat 535535, Int.negSucc 509598, Int.ofNat 263741, Int.negSucc 149370, Int.ofNat 56653, Int.negSucc 23294, Int.ofNat 7020
]
]

private def st_HH_bxc3_p1 : List (List Int) := [
  [
    Int.ofNat 129128853121025, Int.negSucc 236622529396316, Int.ofNat 178123567097396, Int.negSucc 99612411042113, Int.ofNat 22278952135699, Int.ofNat 35655993493303, Int.negSucc 64520861474604, Int.ofNat 65027537334670,
    Int.negSucc 46080680818766, Int.ofNat 20001094073821, Int.ofNat 2504095946763, Int.negSucc 15565241665099, Int.ofNat 18677719590363, Int.negSucc 15010604048896, Int.ofNat 8834990211945, Int.negSucc 3437670046594,
    Int.ofNat 252803752186, Int.ofNat 860850141511, Int.negSucc 783159477973, Int.ofNat 365022845320, Int.negSucc 63856098979, Int.negSucc 35351689149, Int.ofNat 23680885105, Int.ofNat 3052383946,
    Int.negSucc 8986510328, Int.ofNat 1833004360, Int.ofNat 3428334831, Int.negSucc 2643692604, Int.negSucc 115248082, Int.ofNat 1060397650, Int.negSucc 224049823, Int.negSucc 482194694,
    Int.ofNat 122368702, Int.ofNat 664945987, Int.negSucc 852865030, Int.ofNat 201312914, Int.ofNat 644950167, Int.negSucc 921492299, Int.ofNat 430569834, Int.ofNat 350753852,
    Int.negSucc 745192286, Int.ofNat 484720259, Int.ofNat 123143007, Int.negSucc 520477127, Int.ofNat 404108394, Int.ofNat 29752545, Int.negSucc 341227988, Int.ofNat 286164163,
    Int.ofNat 11961497, Int.negSucc 230853462, Int.ofNat 179185413, Int.ofNat 28310538, Int.negSucc 157353850, Int.ofNat 97063594, Int.ofNat 54159021, Int.negSucc 98344906,
    Int.ofNat 20170152, Int.ofNat 39946839, Int.negSucc 40571235, Int.ofNat 10552772, Int.ofNat 26893531, Int.negSucc 29007140, Int.negSucc 4827767, Int.ofNat 23412040,
    Int.negSucc 8656676, Int.negSucc 8667620, Int.ofNat 9319011, Int.negSucc 3764291, Int.negSucc 2777083, Int.ofNat 5793727, Int.negSucc 3090443, Int.ofNat 584425,
    Int.ofNat 1002762, Int.negSucc 1447731, Int.ofNat 1028401, Int.negSucc 640910, Int.ofNat 292995, Int.negSucc 127388, Int.ofNat 44179, Int.negSucc 14718
],
  [
    Int.ofNat 111164276087297, Int.negSucc 215098058810806, Int.ofNat 194188568399464, Int.negSucc 161976420048834, Int.ofNat 122400265032640, Int.negSucc 80603649202968, Int.ofNat 42089992919320, Int.negSucc 11521461197553,
    Int.negSucc 8417969197807, Int.ofNat 17601387562607, Int.negSucc 18200612970157, Int.ofNat 13699241313533, Int.negSucc 7619426314708, Int.ofNat 2496796067465, Int.ofNat 545156344618, Int.negSucc 1598285309331,
    Int.ofNat 1406072005770, Int.negSucc 780740174042, Int.ofNat 249188975068, Int.ofNat 14520781600, Int.negSucc 67483116999, Int.ofNat 33846939931, Int.ofNat 50168125, Int.negSucc 8967542657,
    Int.ofNat 3278154337, Int.ofNat 2234579678, Int.negSucc 2525654802, Int.ofNat 280052171, Int.ofNat 1021851939, Int.negSucc 650441946, Int.negSucc 166284868, Int.ofNat 368984531,
    Int.ofNat 10777154, Int.negSucc 353591037, Int.ofNat 269501402, Int.ofNat 100723683, Int.negSucc 367260913, Int.ofNat 300123638, Int.ofNat 7915002, Int.negSucc 271802607,
    Int.ofNat 281374453, Int.negSucc 65703630, Int.negSucc 165476320, Int.ofNat 218868534, Int.negSucc 80218536, Int.negSucc 94176534, Int.ofNat 146870335, Int.negSucc 59590750,
    Int.negSucc 55975678, Int.ofNat 86506594, Int.negSucc 29790893, Int.negSucc 34576643, Int.ofNat 39524479, Int.negSucc 9501617, Int.negSucc 3708508, Int.ofNat 20832131,
    Int.negSucc 26191360, Int.negSucc 14308121, Int.ofNat 30657300, Int.ofNat 4438756, Int.negSucc 19629482, Int.ofNat 2281764, Int.ofNat 7346349, Int.negSucc 3639769,
    Int.ofNat 766523, Int.ofNat 1580027, Int.negSucc 4019845, Int.ofNat 360898, Int.ofNat 2146889, Int.negSucc 1177172, Int.ofNat 944245, Int.ofNat 91459,
    Int.negSucc 502186, Int.ofNat 383661, Int.negSucc 328084, Int.ofNat 138656, Int.negSucc 75769, Int.ofNat 23704, Int.negSucc 9474, Int.ofNat 2319
],
  [
    Int.negSucc 169809560546686, Int.ofNat 316144605215019, Int.negSucc 251800741213331, Int.ofNat 162858193751887, Int.negSucc 70578356004753, Int.negSucc 5355731240881, Int.ofNat 52439960467028, Int.negSucc 68064017779625,
    Int.ofNat 58605956280260, Int.negSucc 35633513553677, Int.ofNat 11028082215605, Int.ofNat 6934120897863, Int.negSucc 15218508946280, Int.ofNat 15273750933344, Int.negSucc 10823376593987, Int.ofNat 5551579533715,
    Int.negSucc 1693865035172, Int.negSucc 187763462454, Int.ofNat 613352191765, Int.negSucc 395157667659, Int.ofNat 112448669594, Int.ofNat 20794926916, Int.negSucc 30123593438, Int.ofNat 3542765251,
    Int.ofNat 8753622850, Int.negSucc 4315195685, Int.negSucc 2185099588, Int.ofNat 2989608428, Int.negSucc 332733108, Int.negSucc 1289230087, Int.ofNat 695797255, Int.ofNat 450802793,
    Int.negSucc 633069988, Int.negSucc 52281026, Int.ofNat 609482675, Int.negSucc 454075262, Int.negSucc 138611119, Int.ofNat 533521918, Int.negSucc 400899987, Int.negSucc 56656827,
    Int.ofNat 387437389, Int.negSucc 331568798, Int.ofNat 5577384, Int.ofNat 261116384, Int.negSucc 245170526, Int.ofNat 18524065, Int.ofNat 171012819, Int.negSucc 161534589,
    Int.ofNat 8055184, Int.ofNat 110853205, Int.negSucc 93139797, Int.negSucc 6742957, Int.ofNat 63956766, Int.negSucc 44716863, Int.ofNat 4683267, Int.ofNat 38813433,
    Int.negSucc 47357390, Int.negSucc 12846173, Int.ofNat 48374871, Int.negSucc 7407894, Int.negSucc 26937835, Int.ofNat 14375549, Int.ofNat 5702949, Int.negSucc 10123929,
    Int.ofNat 5806725, Int.ofNat 1900787, Int.negSucc 7509521, Int.ofNat 3006129, Int.ofNat 2305802, Int.negSucc 2845525, Int.ofNat 2398601, Int.negSucc 519450,
    Int.negSucc 644282, Int.ofNat 813092, Int.negSucc 726144, Int.ofNat 403597, Int.negSucc 213787, Int.ofNat 85974, Int.negSucc 33291, Int.ofNat 10521
],
  [
    Int.negSucc 4310150283647, Int.ofNat 17248761724304, Int.negSucc 39459695621821, Int.ofNat 65850228070282, Int.negSucc 85377564085794, Int.ofNat 89990421398534, Int.negSucc 77697645082186, Int.ofNat 52820580144721,
    Int.negSucc 23583877183467, Int.negSucc 1582406717784, Int.ofNat 17228286482769, Int.negSucc 22255043322614, Int.ofNat 19230109328538, Int.negSucc 12402122439272, Int.ofNat 5607227553509, Int.negSucc 1011142201741,
    Int.negSucc 1021929839401, Int.ofNat 1263626833696, Int.negSucc 758683187915, Int.ofNat 241657979753, Int.ofNat 15867644338, Int.negSucc 57314076499, Int.ofNat 18931388632, Int.ofNat 9506613931,
    Int.negSucc 10145284052, Int.ofNat 476021191, Int.ofNat 4130509724, Int.negSucc 2245394757, Int.negSucc 651897111, Int.ofNat 1130850182, Int.ofNat 36806945, Int.negSucc 727665886,
    Int.ofNat 219841983, Int.ofNat 650128218, Int.negSucc 863177109, Int.ofNat 258478183, Int.ofNat 524378196, Int.negSucc 798672110, Int.ofNat 405066589, Int.ofNat 248571217,
    Int.negSucc 597478828, Int.ofNat 413487950, Int.ofNat 66776627, Int.negSucc 399346310, Int.ofNat 330001477, Int.ofNat 2262679, Int.negSucc 255866469, Int.ofNat 229841632,
    Int.negSucc 5324926, Int.negSucc 173301198, Int.ofNat 146307881, Int.ofNat 10825627, Int.negSucc 121497775, Int.ofNat 88203633, Int.ofNat 38684858, Int.negSucc 88468713,
    Int.ofNat 17264091, Int.ofNat 39164337, Int.negSucc 30445623, Int.ofNat 4832293, Int.ofNat 18525834, Int.negSucc 21855921, Int.negSucc 1435019, Int.ofNat 18222449,
    Int.negSucc 8158674, Int.negSucc 6909987, Int.ofNat 7419045, Int.negSucc 2811184, Int.negSucc 1792551, Int.ofNat 4456141, Int.negSucc 2451091, Int.ofNat 448889,
    Int.ofNat 720640, Int.negSucc 1106977, Int.ofNat 782782, Int.negSucc 488290, Int.ofNat 223877, Int.negSucc 96334, Int.ofNat 33538, Int.negSucc 10995
],
  [
    Int.ofNat 153879761088665, Int.negSucc 290330931905871, Int.ofNat 242015938643256, Int.negSucc 173572839436449, Int.ofNat 99453706131668, Int.negSucc 33765183589390, Int.negSucc 13410466881063, Int.ofNat 38164369377314,
    Int.negSucc 42781509356656, Int.ofNat 33839733711576, Int.negSucc 19298155404427, Int.ofNat 5772775462956, Int.ofNat 3050796176082, Int.negSucc 6544833544405, Int.ofNat 6150259308491, Int.negSucc 3992292227534,
    Int.ofNat 1784576831323, Int.negSucc 362920940877, Int.negSucc 208451376661, Int.ofNat 252851085170, Int.negSucc 121562192541, Int.ofNat 15502247248, Int.ofNat 18731163686, Int.negSucc 11477664096,
    Int.negSucc 894511270, Int.ofNat 4224629930, Int.negSucc 1520015842, Int.negSucc 971132690, Int.ofNat 1095080546, Int.negSucc 139114267, Int.negSucc 358760753, Int.ofNat 170432112,
    Int.ofNat 126607441, Int.negSucc 128395414, Int.negSucc 72911052, Int.ofNat 185653518, Int.negSucc 93281002, Int.negSucc 85583597, Int.ofNat 168942091, Int.negSucc 92765189,
    Int.negSucc 50467022, Int.ofNat 127243918, Int.negSucc 82909702, Int.negSucc 24228327, Int.ofNat 88965513, Int.negSucc 62874008, Int.negSucc 13203198, Int.ofNat 62972144,
    Int.negSucc 44131647, Int.negSucc 15696396, Int.ofNat 47854959, Int.negSucc 26320100, Int.negSucc 22520230, Int.ofNat 41207906, Int.ofNat 3659312, Int.negSucc 31608251,
    Int.negSucc 261261, Int.ofNat 12252486, Int.ofNat 2893078, Int.ofNat 1812094, Int.negSucc 4645269, Int.negSucc 5868028, Int.ofNat 4977430, Int.ofNat 4430011,
    Int.negSucc 3723087, Int.negSucc 1838637, Int.ofNat 1081475, Int.negSucc 734617, Int.ofNat 481170, Int.ofNat 1201942, Int.negSucc 639865, Int.ofNat 242763,
    Int.ofNat 25973, Int.negSucc 283594, Int.ofNat 190344, Int.negSucc 153531, Int.ofNat 70531, Int.negSucc 34942, Int.ofNat 12572, Int.negSucc 4555
],
  [
    Int.negSucc 71702085056980, Int.ofNat 126983225372900, Int.negSucc 82827315684219, Int.ofNat 24389721802879, Int.ofNat 31382105899734, Int.negSucc 69944413764275, Int.ofNat 83786688066828, Int.negSucc 74083838210031,
    Int.ofNat 48984125207044, Int.negSucc 19579654192123, Int.negSucc 4518166289086, Int.ofNat 18149554411806, Int.negSucc 21191856995735, Int.ofNat 17049198798669, Int.negSucc 10209578774303, Int.ofNat 4172313415437,
    Int.negSucc 523679032317, Int.negSucc 831116812859, Int.ofNat 820604770313, Int.negSucc 384881872936, Int.ofNat 54560412136, Int.ofNat 54060177248, Int.negSucc 34841469727, Int.negSucc 2158733979,
    Int.ofNat 12381405422, Int.negSucc 3972686106, Int.negSucc 3699714242, Int.ofNat 3659384328, Int.negSucc 151053512, Int.negSucc 1585223978, Int.ofNat 776652789, Int.ofNat 420839695,
    Int.negSucc 465075239, Int.negSucc 292016328, Int.ofNat 699679464, Int.negSucc 279744014, Int.negSucc 459808825, Int.ofNat 756124889, Int.negSucc 360221508, Int.negSucc 307810253,
    Int.ofNat 632757947, Int.negSucc 382201498, Int.negSucc 148758288, Int.ofNat 461926687, Int.negSucc 319457613, Int.negSucc 69974020, Int.ofNat 312910819, Int.negSucc 223361666,
    Int.negSucc 47162817, Int.ofNat 205960976, Int.negSucc 129793724, Int.negSucc 48941913, Int.ofNat 124118332, Int.negSucc 53326681, Int.negSucc 31192061, Int.ofNat 60248856,
    Int.negSucc 42306297, Int.negSucc 23282868, Int.ofNat 59433918, Int.negSucc 9900913, Int.negSucc 38821673, Int.ofNat 22773285, Int.ofNat 11423820, Int.negSucc 17817856,
    Int.ofNat 5847805, Int.ofNat 5343046, Int.negSucc 10012231, Int.ofNat 3663280, Int.ofNat 3897276, Int.negSucc 4648948, Int.ofNat 3077292, Int.negSucc 494616,
    Int.negSucc 1093875, Int.ofNat 1267204, Int.negSucc 1017409, Int.ofNat 568314, Int.negSucc 282193, Int.ofNat 114001, Int.negSucc 41984, Int.ofNat 13267
],
  [
    Int.negSucc 83249031120397, Int.ofNat 162678058515700, Int.negSucc 150850305388783, Int.ofNat 130451024848351, Int.negSucc 101957621633915, Int.ofNat 67929761250866, Int.negSucc 33032350840064, Int.ofNat 2827833246436,
    Int.ofNat 18119733983138, Int.negSucc 27860332768503, Int.ofNat 27578025750057, Int.negSucc 20811986435045, Int.ofNat 11854829089338, Int.negSucc 4156412774492, Int.negSucc 572127993192, Int.ofNat 2330490835239,
    Int.negSucc 2143796103670, Int.ofNat 1224504561671, Int.negSucc 404126774127, Int.negSucc 15991730823, Int.ofNat 105045004777, Int.negSucc 52784732935, Int.negSucc 2071074228, Int.ofNat 16606292346,
    Int.negSucc 6714513106, Int.negSucc 3167802765, Int.ofNat 4228532460, Int.negSucc 717707975, Int.negSucc 1460851349, Int.ofNat 918344068, Int.ofNat 385135078, Int.negSucc 673943265,
    Int.negSucc 20048568, Int.ofNat 657332247, Int.negSucc 563188689, Int.negSucc 63267594, Int.ofNat 573860856, Int.negSucc 551918803, Int.ofNat 93280548, Int.ofNat 369760734,
    Int.negSucc 465574080, Int.ofNat 180128346, Int.ofNat 195175533, Int.negSucc 341097957, Int.ofNat 176785593, Int.ofNat 96570443, Int.negSucc 225019671, Int.ofNat 134336042,
    Int.ofNat 49289526, Int.negSucc 146151169, Int.ofNat 88077305, Int.ofNat 31141807, Int.negSucc 93285431, Int.ofNat 62655174, Int.ofNat 34346481, Int.negSucc 79521354,
    Int.ofNat 11111093, Int.ofNat 46493599, Int.negSucc 23146332, Int.negSucc 9086271, Int.ofNat 15353176, Int.negSucc 9898927, Int.negSucc 2998551, Int.ofNat 12171283,
    Int.negSucc 4873980, Int.negSucc 6625638, Int.ofNat 5418200, Int.negSucc 526287, Int.negSucc 1915960, Int.ofNat 3255243, Int.negSucc 1521508, Int.negSucc 44209,
    Int.ofNat 676354, Int.negSucc 845344, Int.ofNat 546621, Int.negSucc 320496, Int.ofNat 140477, Int.negSucc 57455, Int.ofNat 19254, Int.negSucc 5995
],
  [
    Int.ofNat 110959990010148, Int.negSucc 203108253776617, Int.ofNat 151924019480096, Int.negSucc 82334787566388, Int.ofNat 12339450032086, Int.ofNat 41861471499341, Int.negSucc 70684109388992, Int.ofNat 73271760646290,
    Int.negSucc 56347496799427, Int.ofNat 30598944919826, Int.negSucc 6312886111642, Int.negSucc 9925001337312, Int.ofNat 16376501269507, Int.negSucc 15175848557159, Int.ofNat 10180529449553, Int.negSucc 4880221026302,
    Int.ofNat 1228610081502, Int.ofNat 424588543693, Int.negSucc 695242186866, Int.ofNat 403380159470, Int.negSucc 98925125306, Int.negSucc 33836426150, Int.ofNat 37338545763, Int.negSucc 5778296149,
    Int.negSucc 9368099550, Int.ofNat 5801406495, Int.ofNat 1163148093, Int.negSucc 2848540932, Int.ofNat 739036235, Int.ofNat 879344765, Int.negSucc 548065863, Int.negSucc 415126970,
    Int.ofNat 592429403, Int.ofNat 42107001, Int.negSucc 625539847, Int.ofNat 552595017, Int.ofNat 11343259, Int.negSucc 491514767, Int.ofNat 494832979, Int.negSucc 97739527,
    Int.negSucc 302127450, Int.ofNat 381999397, Int.negSucc 137603712, Int.negSucc 168504441, Int.ofNat 265042353, Int.negSucc 116464413, Int.negSucc 94063273, Int.ofNat 172924018,
    Int.negSucc 80901190, Int.negSucc 62808685, Int.ofNat 111915442, Int.negSucc 46394142, Int.negSucc 47069425, Int.ofNat 82706144, Int.negSucc 15637560, Int.negSucc 61642570,
    Int.ofNat 34677519, Int.ofNat 23142458, Int.negSucc 23616312, Int.ofNat 4172551, Int.ofNat 6399195, Int.negSucc 12389532, Int.ofNat 5281268, Int.ofNat 8744099,
    Int.negSucc 8598588, Int.negSucc 2415298, Int.ofNat 4950970, Int.negSucc 2308817, Int.negSucc 20793, Int.ofNat 2478955, Int.negSucc 1859917, Int.ofNat 569104,
    Int.ofNat 212166, Int.negSucc 625866, Int.ofNat 500189, Int.negSucc 334206, Int.ofNat 165631, Int.negSucc 73663, Int.ofNat 27394, Int.negSucc 9222
]
]

private def st_HH_bxc3_p2 : List (List Int) := [
  [
    Int.ofNat 10712709828201, Int.negSucc 28467162996769, Int.ofNat 46371423620438, Int.negSucc 66923860700131, Int.ofNat 80572014072783, Int.negSucc 80561758802679, Int.ofNat 65655003234193, Int.negSucc 40283834929048,
    Int.ofNat 12272512529436, Int.ofNat 10612685619352, Int.negSucc 23607907559274, Int.ofNat 26162194867720, Int.negSucc 21183511968092, Int.ofNat 13052368514171, Int.negSucc 5565794747777, Int.ofNat 738472188350,
    Int.ofNat 1259688702144, Int.negSucc 1374220346869, Int.ofNat 761758438520, Int.negSucc 197750397776, Int.negSucc 56780049909, Int.ofNat 75432248262, Int.negSucc 18567706864, Int.negSucc 15900698909,
    Int.ofNat 14039502373, Int.negSucc 354333480, Int.negSucc 5872270237, Int.ofNat 3319269486, Int.ofNat 735134280, Int.negSucc 1654316038, Int.ofNat 245291230, Int.ofNat 766977389,
    Int.negSucc 298152136, Int.negSucc 722046001, Int.ofNat 1001845874, Int.negSucc 279298983, Int.negSucc 677930457, Int.ofNat 997597968, Int.negSucc 472890974, Int.negSucc 361362792,
    Int.ofNat 779327158, Int.negSucc 503808753, Int.negSucc 129811506, Int.ofNat 535507558, Int.negSucc 408503894, Int.negSucc 39061195, Int.ofNat 350037981, Int.negSucc 280377629,
    Int.negSucc 25759550, Int.ofNat 231525911, Int.negSucc 165347776, Int.negSucc 42205498, Int.ofNat 149466695, Int.negSucc 68831766, Int.negSucc 46355635, Int.ofNat 67996956,
    Int.negSucc 33511073, Int.negSucc 20822628, Int.ofNat 55109703, Int.negSucc 17088408, Int.negSucc 36660336, Int.ofNat 29234562, Int.ofNat 9726343, Int.negSucc 21208096,
    Int.ofNat 6898061, Int.ofNat 5687185, Int.negSucc 10057469, Int.ofNat 4587206, Int.ofNat 3481081, Int.negSucc 4886786, Int.ofNat 3160885, Int.negSucc 653683,
    Int.negSucc 1014415, Int.ofNat 1248387, Int.negSucc 992662, Int.ofNat 563639, Int.negSucc 274497, Int.ofNat 111390, Int.negSucc 40177, Int.ofNat 12648
],
  [
    Int.negSucc 88973839015281, Int.ofNat 167245998258929, Int.negSucc 137316226606351, Int.ofNat 94208835704155, Int.negSucc 46481926622159, Int.ofNat 3165398048790, Int.ofNat 28478263573174, Int.negSucc 44733504752428,
    Int.ofNat 46120190501755, Int.negSucc 36712595757427, Int.ofNat 22364260568957, Int.negSucc 8582670321356, Int.negSucc 1088704808652, Int.ofNat 5631359301420, Int.negSucc 6050824303096, Int.ofNat 4278521052486,
    Int.negSucc 2098718781119, Int.ofNat 542530517506, Int.ofNat 158794007514, Int.negSucc 260974207339, Int.ofNat 129980486915, Int.negSucc 8175765333, Int.negSucc 31774189802, Int.ofNat 18544019696,
    Int.ofNat 1692806629, Int.negSucc 7866462521, Int.ofNat 3407784105, Int.ofNat 1515064865, Int.negSucc 2244732689, Int.ofNat 406248610, Int.ofNat 920521844, Int.negSucc 666924468,
    Int.negSucc 255769421, Int.ofNat 687093697, Int.negSucc 355774370, Int.negSucc 236066710, Int.ofNat 513710101, Int.negSucc 325990144, Int.negSucc 73879427, Int.ofNat 332153993,
    Int.negSucc 281105009, Int.ofNat 29604810, Int.ofNat 185195525, Int.negSucc 204338951, Int.ofNat 55907649, Int.ofNat 95786206, Int.negSucc 125384003, Int.ofNat 44163567,
    Int.ofNat 46739105, Int.negSucc 69123006, Int.ofNat 25711662, Int.ofNat 20695703, Int.negSucc 30190196, Int.ofNat 26948925, Int.ofNat 2492452, Int.negSucc 42051601,
    Int.ofNat 14773478, Int.ofNat 31196867, Int.negSucc 14823096, Int.negSucc 13340681, Int.ofNat 8231062, Int.ofNat 1489842, Int.negSucc 1734259, Int.ofNat 2894924,
    Int.negSucc 2194830, Int.negSucc 3121567, Int.ofNat 2231595, Int.ofNat 801497, Int.negSucc 651701, Int.ofNat 946494, Int.negSucc 303678, Int.negSucc 237274,
    Int.ofNat 212234, Int.negSucc 223947, Int.ofNat 90629, Int.negSucc 42920, Int.ofNat 8859, Int.negSucc 1175, Int.negSucc 963, Int.ofNat 645
],
  [
    Int.ofNat 38574924671384, Int.negSucc 64939688315652, Int.ofNat 32329232502636, Int.ofNat 10102369978822, Int.negSucc 49079426467458, Int.ofNat 73357619217061, Int.negSucc 77466541048304, Int.ofNat 63045980997505,
    Int.negSucc 37396485614285, Int.ofNat 10063776562711, Int.ofNat 10933149763961, Int.negSucc 21622739094694, Int.ofNat 22505561160891, Int.negSucc 17118356463818, Int.ofNat 9779340627789, Int.negSucc 3706154844080,
    Int.ofNat 223474649364, Int.ofNat 942486175195, Int.negSucc 806990463281, Int.ofNat 325107670434, Int.negSucc 2648148920, Int.negSucc 78616263079, Int.ofNat 37139471631, Int.ofNat 8610917404,
    Int.negSucc 17586005323, Int.ofNat 5093687891, Int.ofNat 4846575209, Int.negSucc 4628729001, Int.ofNat 78829467, Int.ofNat 2146267494, Int.negSucc 1029982529, Int.negSucc 713976973,
    Int.ofNat 991347867, Int.negSucc 41257252, Int.negSucc 755641815, Int.ofNat 619279096, Int.ofNat 99057622, Int.negSucc 603071887, Int.ofNat 479455139, Int.ofNat 40475575,
    Int.negSucc 425140266, Int.ofNat 372932281, Int.negSucc 12980084, Int.negSucc 285502811, Int.ofNat 270603132, Int.negSucc 23614182, Int.negSucc 184823314, Int.ofNat 179540968,
    Int.negSucc 15825355, Int.negSucc 120684601, Int.ofNat 109223180, Int.negSucc 2005257, Int.negSucc 70794093, Int.ofNat 72518018, Int.negSucc 6752608, Int.negSucc 72218240,
    Int.ofNat 48373829, Int.ofNat 36120189, Int.negSucc 45454216, Int.negSucc 1786917, Int.ofNat 23144674, Int.negSucc 13339202, Int.negSucc 2293682, Int.ofNat 12177658,
    Int.negSucc 8461121, Int.negSucc 4887936, Int.ofNat 8001758, Int.negSucc 2103457, Int.negSucc 1974226, Int.ofNat 3879005, Int.negSucc 2536326, Int.ofNat 376947,
    Int.ofNat 725200, Int.negSucc 1069749, Int.ofNat 806905, Int.negSucc 486592, Int.ofNat 235744, Int.negSucc 99356, Int.ofNat 36222, Int.negSucc 11750
],
  [
    Int.ofNat 53169565272696, Int.negSucc 103735210259784, Int.ofNat 95527235356577, Int.negSucc 81007095747384, Int.ofNat 60266428543227, Int.negSucc 35160640508053, Int.ofNat 9396737267847, Int.ofNat 12465426300875,
    Int.negSucc 26648229491177, Int.ofNat 31584600873023, Int.negSucc 28404300136860, Int.ofNat 20268488701069, Int.negSucc 10953887862621, Int.ofNat 3425388861832, Int.ofNat 962544545433, Int.negSucc 2416510169843,
    Int.ofNat 2045309860531, Int.negSucc 1064438171045, Int.ofNat 267193014327, Int.ofNat 94218340610, Int.negSucc 128478980039, Int.ofNat 45022682562, Int.ofNat 17045845534, Int.negSucc 25443275302,
    Int.ofNat 7586318808, Int.ofNat 6028109467, Int.negSucc 6557102648, Int.ofNat 1077372830, Int.ofNat 2213570852, Int.negSucc 1498536544, Int.negSucc 455743348, Int.ofNat 1061658619,
    Int.negSucc 184724029, Int.negSucc 804188962, Int.ofNat 865374771, Int.negSucc 112177696, Int.negSucc 641378947, Int.ofNat 760572842, Int.negSucc 253120707, Int.negSucc 369065794,
    Int.ofNat 587701542, Int.negSucc 297808420, Int.negSucc 177323692, Int.ofNat 412791013, Int.negSucc 253190486, Int.negSucc 88691920, Int.ofNat 278141300, Int.negSucc 181814198,
    Int.negSucc 58230646, Int.ofNat 190980677, Int.negSucc 112768232, Int.negSucc 53489504, Int.ofNat 133414915, Int.negSucc 51296941, Int.negSucc 67426296, Int.ofNat 65341715,
    Int.ofNat 5638, Int.negSucc 29015231, Int.ofNat 29321438, Int.negSucc 6444471, Int.negSucc 24761407, Int.ofNat 21107686, Int.ofNat 8473024, Int.negSucc 17818504,
    Int.ofNat 3239747, Int.ofNat 6382921, Int.negSucc 6787221, Int.ofNat 2503735, Int.ofNat 3293497, Int.negSucc 3978806, Int.ofNat 2084970, Int.negSucc 186352,
    Int.negSucc 981491, Int.ofNat 1047505, Int.negSucc 770000, Int.ofNat 423139, Int.negSucc 197525, Int.ofNat 78075, Int.negSucc 27166, Int.ofNat 8306
],
  [
    Int.negSucc 80685638653142, Int.ofNat 144776727502596, Int.negSucc 100064751452093, Int.ofNat 40584178364552, Int.ofNat 16868160025703, Int.negSucc 57869741398024, Int.ofNat 74882009668171, Int.negSucc 68805526169483,
    Int.ofNat 47278988815695, Int.negSucc 20800746355011, Int.negSucc 1467139561784, Int.ofNat 14488428758699, Int.negSucc 17908255728076, Int.ofNat 14676390273911, Int.negSucc 8816748319701, Int.ofNat 3526060118894,
    Int.negSucc 303160218585, Int.negSucc 877485161438, Int.ofNat 823379117307, Int.negSucc 382665357632, Int.ofNat 48159129870, Int.ofNat 65359969336, Int.negSucc 45147272398, Int.ofNat 1507002004,
    Int.ofNat 15111316731, Int.negSucc 8477703170, Int.negSucc 1450709313, Int.ofNat 4257653543, Int.negSucc 1725656923, Int.negSucc 811232852, Int.ofNat 1047470352, Int.negSucc 56229876,
    Int.negSucc 481456657, Int.ofNat 143583478, Int.ofNat 402068347, Int.negSucc 478612914, Int.ofNat 58436759, Int.ofNat 397205674, Int.negSucc 469054715, Int.ofNat 138670003,
    Int.ofNat 259906421, Int.negSucc 383110268, Int.ofNat 170593009, Int.ofNat 144534151, Int.negSucc 275060801, Int.ofNat 141842010, Int.ofNat 84274977, Int.negSucc 185878960,
    Int.ofNat 94309479, Int.ofNat 64376930, Int.negSucc 122264381, Int.ofNat 48773964, Int.ofNat 61789869, Int.negSucc 72270132, Int.negSucc 6307361, Int.ofNat 35970792,
    Int.negSucc 14645239, Int.ofNat 3851062, Int.ofNat 12213338, Int.negSucc 20644734, Int.negSucc 2301735, Int.ofNat 18622888, Int.negSucc 4683205, Int.negSucc 9392225,
    Int.ofNat 5533688, Int.ofNat 203964, Int.negSucc 3221921, Int.ofNat 3657446, Int.ofNat 21101, Int.negSucc 1772516, Int.ofNat 1596142, Int.negSucc 804836,
    Int.negSucc 108165, Int.ofNat 404878, Int.negSucc 414184, Int.ofNat 270735, Int.negSucc 144176, Int.ofNat 63745, Int.negSucc 24511, Int.ofNat 8254
],
  [
    Int.ofNat 20707688497224, Int.negSucc 30483166367305, Int.ofNat 2181881130039, Int.ofNat 32006618459941, Int.negSucc 58656113163785, Int.ofNat 68065822154376, Int.negSucc 57941501289523, Int.ofNat 33567726064470,
    Int.negSucc 4731000255088, Int.negSucc 18838136423193, Int.ofNat 31251233059594, Int.negSucc 31912829585850, Int.ofNat 24439188594259, Int.negSucc 14086168174758, Int.ofNat 5209805840962, Int.ofNat 104254178409,
    Int.negSucc 1976559518972, Int.ofNat 1744702781621, Int.negSucc 846697921269, Int.ofNat 155737522913, Int.ofNat 104368238655, Int.negSucc 86461892167, Int.ofNat 4911136934, Int.ofNat 30467167806,
    Int.negSucc 18313691962, Int.negSucc 3011647462, Int.ofNat 9979461419, Int.negSucc 4548879177, Int.negSucc 1745912608, Int.ofNat 2833487423, Int.negSucc 527210726, Int.negSucc 1096066473,
    Int.ofNat 551966384, Int.ofNat 813819098, Int.negSucc 1224103889, Int.ofNat 325815155, Int.ofNat 867518938, Int.negSucc 1235313310, Int.ofNat 539098282, Int.ofNat 513998427,
    Int.negSucc 1000927714, Int.ofNat 604590783, Int.ofNat 214517752, Int.negSucc 706305365, Int.ofNat 507375540, Int.ofNat 76080475, Int.negSucc 458558229, Int.ofNat 350763058,
    Int.ofNat 38136117, Int.negSucc 289335595, Int.ofNat 205627312, Int.ofNat 46176238, Int.negSucc 166229274, Int.ofNat 98992554, Int.ofNat 20564064, Int.negSucc 102976320,
    Int.ofNat 72945797, Int.ofNat 44075541, Int.negSucc 82329025, Int.ofNat 8334276, Int.ofNat 47749379, Int.negSucc 28754494, Int.negSucc 10051111, Int.ofNat 22976506,
    Int.negSucc 11735269, Int.negSucc 7819887, Int.ofNat 13681359, Int.negSucc 4340478, Int.negSucc 3740196, Int.ofNat 6189508, Int.negSucc 4033322, Int.ofNat 655460,
    Int.ofNat 1158811, Int.negSucc 1587808, Int.ofNat 1199827, Int.negSucc 699088, Int.ofNat 333897, Int.negSucc 136864, Int.ofNat 48892, Int.negSucc 15449
],
  [
    Int.ofNat 18909850360021, Int.negSucc 38015401372500, Int.ofNat 37216634229223, Int.negSucc 32306048024430, Int.ofNat 20860728916596, Int.negSucc 3345024426666, Int.negSucc 16395994191348, Int.ofNat 32705829535212,
    Int.negSucc 40812337537158, Int.ofNat 39064027014507, Int.negSucc 29488372753689, Int.ofNat 16521098969864, Int.negSucc 4791789394828, Int.negSucc 2766383952666, Int.ofNat 5615788593528, Int.negSucc 5064941106252,
    Int.ofNat 3076911953497, Int.negSucc 1207399314595, Int.ofNat 140808762939, Int.ofNat 175544543388, Int.negSucc 112255630369, Int.negSucc 6476449367, Int.ofNat 47199667346, Int.negSucc 24172997497,
    Int.negSucc 6277856512, Int.ofNat 14632059195, Int.negSucc 6129383839, Int.negSucc 2813331903, Int.ofNat 4226234373, Int.negSucc 851211163, Int.negSucc 1687486224, Int.ofNat 1222071713,
    Int.ofNat 630186358, Int.negSucc 1561689338, Int.ofNat 875649634, Int.ofNat 494324716, Int.negSucc 1276130190, Int.ofNat 964603628, Int.ofNat 13917707, Int.negSucc 814148678,
    Int.ofNat 864161351, Int.negSucc 258873535, Int.negSucc 424553001, Int.ofNat 638287922, Int.negSucc 297465131, Int.negSucc 204309479, Int.ofNat 416111990, Int.negSucc 232898329,
    Int.negSucc 102599619, Int.ofNat 264245832, Int.negSucc 147681962, Int.negSucc 61392329, Int.ofNat 165138490, Int.negSucc 92085849, Int.negSucc 69269143, Int.ofNat 110031271,
    Int.negSucc 10071637, Int.negSucc 56009756, Int.ofNat 35891873, Int.ofNat 4432672, Int.negSucc 26426638, Int.ofNat 18799125, Int.ofNat 8039258, Int.negSucc 19361112,
    Int.ofNat 4011002, Int.ofNat 8586485, Int.negSucc 7312937, Int.ofNat 1842191, Int.ofNat 3487006, Int.negSucc 4181505, Int.ofNat 1976186, Int.negSucc 39084,
    Int.negSucc 993510, Int.ofNat 1016160, Int.negSucc 702813, Int.ofNat 374434, Int.negSucc 167168, Int.ofNat 63735, Int.negSucc 21214, Int.ofNat 6209
],
  [
    Int.negSucc 3996606141376, Int.ofNat 4423863692159, Int.ofNat 5502799575676, Int.negSucc 19453038233873, Int.ofNat 33753523148862, Int.negSucc 44139604767844, Int.ofNat 47086925420790, Int.negSucc 41245555311777,
    Int.ofNat 28183379823382, Int.negSucc 11880873179311, Int.negSucc 2892206683612, Int.ofNat 12512010265596, Int.negSucc 15756750778925, Int.ofNat 13822677315230, Int.negSucc 9273146860555, Int.ofNat 4639349098322,
    Int.negSucc 1434666489439, Int.negSucc 54721928052, Int.ofNat 349700475231, Int.negSucc 162423617683, Int.negSucc 28054789638, Int.ofNat 73496524138, Int.negSucc 29052035849, Int.negSucc 15096686954,
    Int.ofNat 22295022975, Int.negSucc 6875434789, Int.negSucc 5856711496, Int.ofNat 6397540567, Int.negSucc 728316472, Int.negSucc 2748175367, Int.ofNat 1740015283, Int.ofNat 824402851,
    Int.negSucc 1819742520, Int.ofNat 811730621, Int.ofNat 674836213, Int.negSucc 1230622950, Int.ofNat 688863251, Int.ofNat 211086583, Int.negSucc 706784898, Int.ofNat 560335517,
    Int.negSucc 60087613, Int.negSucc 342836364, Int.ofNat 386464283, Int.negSucc 130192799, Int.negSucc 152384545, Int.ofNat 233801903, Int.negSucc 105572477, Int.negSucc 74585562,
    Int.ofNat 136580846, Int.negSucc 54991583, Int.negSucc 50543375, Int.ofNat 81682166, Int.negSucc 15240358, Int.negSucc 56976870, Int.ofNat 27204384, Int.ofNat 25149221,
    Int.negSucc 14036969, Int.negSucc 1660962, Int.ofNat 650410, Int.negSucc 8730430, Int.ofNat 6993008, Int.ofNat 8495732, Int.negSucc 8832497, Int.negSucc 3895534,
    Int.ofNat 5341396, Int.negSucc 897962, Int.negSucc 1077619, Int.ofNat 2420378, Int.negSucc 760046, Int.negSucc 822219, Int.ofNat 951269, Int.negSucc 602313,
    Int.ofNat 23284, Int.ofNat 228511, Int.negSucc 264565, Int.ofNat 186136, Int.negSucc 102571, Int.ofNat 46770, Int.negSucc 18314, Int.ofNat 6261
]
]

private def st_HH_bxc3_p3 : List (List Int) := [
  [
    Int.negSucc 49388365124599, Int.ofNat 92206016269154, Int.negSucc 74304635968741, Int.ofNat 49781027243787, Int.negSucc 24440926034822, Int.ofNat 3197595987216, Int.ofNat 11226961085715, Int.negSucc 18505951790084,
    Int.ofNat 20018048755596, Int.negSucc 17828053355410, Int.ofNat 13869774721531, Int.negSucc 9561296107303, Int.ofNat 5772880859590, Int.negSucc 2938820264372, Int.ofNat 1164645262361, Int.negSucc 306060277085,
    Int.ofNat 61530170352, Int.negSucc 96596265756, Int.ofNat 162477657724, Int.negSucc 153212591696, Int.ofNat 81727960452, Int.negSucc 7664329400, Int.negSucc 27575925582, Int.ofNat 23477184473,
    Int.negSucc 4346195648, Int.negSucc 7811283578, Int.ofNat 7325403923, Int.negSucc 1051322471, Int.negSucc 2910989732, Int.ofNat 2226205401, Int.ofNat 411918987, Int.negSucc 1758613087,
    Int.ofNat 1011793276, Int.ofNat 487071999, Int.negSucc 1201699747, Int.ofNat 754842108, Int.ofNat 165342499, Int.negSucc 706828805, Int.ofNat 562530022, Int.negSucc 36164748,
    Int.negSucc 364325847, Int.ofNat 365291016, Int.negSucc 76050058, Int.negSucc 191640305, Int.ofNat 220657049, Int.negSucc 47852323, Int.negSucc 120828248, Int.ofNat 128681254,
    Int.negSucc 10191474, Int.negSucc 86446254, Int.ofNat 72368875, Int.ofNat 22305122, Int.negSucc 65982398, Int.ofNat 12857654, Int.ofNat 21847608, Int.negSucc 15860316,
    Int.ofNat 19246377, Int.ofNat 1733522, Int.negSucc 32194619, Int.ofNat 13045383, Int.ofNat 21387967, Int.negSucc 17079435, Int.negSucc 4783700, Int.ofNat 10074960,
    Int.negSucc 5525696, Int.negSucc 1476744, Int.ofNat 5941181, Int.negSucc 2601911, Int.negSucc 1171755, Int.ofNat 2375661, Int.negSucc 1779485, Int.ofNat 375553,
    Int.ofNat 421535, Int.negSucc 638960, Int.ofNat 496982, Int.negSucc 291568, Int.ofNat 139384, Int.negSucc 56701, Int.ofNat 20012, Int.negSucc 6209
],
  [
    Int.ofNat 81065290215305, Int.negSucc 143664979357749, Int.ofNat 94693541216996, Int.negSucc 31776344940049, Int.negSucc 25229407960608, Int.ofNat 60895313342126, Int.negSucc 69372918571062, Int.ofNat 55004213586585,
    Int.negSucc 28747205756199, Int.ofNat 2645277038584, Int.ofNat 14907353955059, Int.negSucc 21246724046552, Int.ofNat 18628157519461, Int.negSucc 11666986811974, Int.ofNat 4669709584098, Int.negSucc 61850456606,
    Int.negSucc 1777991286065, Int.ofNat 1736775669665, Int.negSucc 978824115848, Int.ofNat 299375074976, Int.ofNat 29228148007, Int.negSucc 81572435434, Int.ofNat 29352667464, Int.ofNat 13278943923,
    Int.negSucc 18713873023, Int.ofNat 5739234460, Int.ofNat 4355740131, Int.negSucc 5334145879, Int.ofNat 1664491258, Int.ofNat 1200858807, Int.negSucc 1568866654, Int.ofNat 630125708,
    Int.ofNat 109662283, Int.negSucc 187515962, Int.negSucc 8007948, Int.ofNat 27705995, Int.ofNat 178057138, Int.negSucc 331685783, Int.ofNat 198921744, Int.ofNat 140745653,
    Int.negSucc 379847727, Int.ofNat 290817225, Int.ofNat 42072266, Int.negSucc 306005713, Int.ofNat 274374043, Int.negSucc 10718515, Int.negSucc 216943380, Int.ofNat 207158453,
    Int.negSucc 14092318, Int.negSucc 144387752, Int.ofNat 133777474, Int.ofNat 5677466, Int.negSucc 101808805, Int.ofNat 50883886, Int.ofNat 22903417, Int.negSucc 30472966,
    Int.ofNat 23321979, Int.negSucc 2525658, Int.negSucc 28220224, Int.ofNat 17317883, Int.ofNat 15968751, Int.negSucc 16450011, Int.negSucc 4197491, Int.ofNat 9148947,
    Int.negSucc 3534122, Int.negSucc 2320827, Int.ofNat 5587574, Int.negSucc 2086822, Int.negSucc 1813941, Int.ofNat 2834794, Int.negSucc 1982127, Int.ofNat 391265,
    Int.ofNat 544068, Int.negSucc 794736, Int.ofNat 631583, Int.negSucc 381116, Int.ofNat 189104, Int.negSucc 80255, Int.ofNat 29725, Int.negSucc 9733
],
  [
    Int.negSucc 46287008999656, Int.ofNat 78261182579463, Int.negSucc 41175969363827, Int.negSucc 3842558655190, Int.ofNat 39735366999059, Int.negSucc 54619515502367, Int.ofNat 46251080828031, Int.negSucc 21712902313780,
    Int.negSucc 6973815363258, Int.ofNat 28693989047876, Int.negSucc 37583780243187, Int.ofNat 34151258390192, Int.negSucc 23353276176639, Int.ofNat 11256591846579, Int.negSucc 2211318387494, Int.negSucc 2299279052342,
    Int.ofNat 3134519293710, Int.negSucc 2131190744166, Int.ofNat 867794277270, Int.negSucc 105452485777, Int.negSucc 112474769578, Int.ofNat 58809126408, Int.ofNat 20971849377, Int.negSucc 36782319257,
    Int.ofNat 11095550391, Int.ofNat 11059985712, Int.negSucc 12610299853, Int.ofNat 3079565626, Int.ofNat 3725946115, Int.negSucc 3560656107, Int.ofNat 384855236, Int.ofNat 1194996754,
    Int.negSucc 326863764, Int.negSucc 1049888626, Int.ofNat 1136633344, Int.ofNat 81766745, Int.negSucc 1298321770, Int.ofNat 1380313929, Int.negSucc 310313962, Int.negSucc 927499357,
    Int.ofNat 1280457033, Int.negSucc 562160618, Int.negSucc 500066464, Int.ofNat 974890141, Int.negSucc 547404844, Int.negSucc 247274145, Int.ofNat 649117372, Int.negSucc 401589859,
    Int.negSucc 133177162, Int.ofNat 411958844, Int.negSucc 236518945, Int.negSucc 96469434, Int.ofNat 229276264, Int.negSucc 134351195, Int.negSucc 56461393, Int.ofNat 164815764,
    Int.negSucc 66624218, Int.negSucc 87260443, Int.ofNat 90535131, Int.ofNat 8655226, Int.negSucc 58223211, Int.ofNat 29266082, Int.ofNat 16417657, Int.negSucc 31944889,
    Int.ofNat 9985988, Int.ofNat 15403728, Int.negSucc 16129358, Int.ofNat 3413928, Int.ofNat 7004590, Int.negSucc 8882258, Int.ofNat 4686833, Int.negSucc 229180,
    Int.negSucc 2087498, Int.ofNat 2340310, Int.negSucc 1679092, Int.ofNat 938860, Int.negSucc 437531, Int.ofNat 175347, Int.negSucc 61537, Int.ofNat 19126
],
  [
    Int.negSucc 5113825527580, Int.ofNat 11846935165214, Int.negSucc 14854350453780, Int.ofNat 14974417347536, Int.negSucc 8495073738547, Int.negSucc 4985331764890, Int.ofNat 21822855254702, Int.negSucc 36051641594883,
    Int.ofNat 42464078816349, Int.negSucc 39183748107636, Int.ofNat 28317264888997, Int.negSucc 14533021275751, Int.ofNat 2610090254200, Int.ofNat 4593281828988, Int.negSucc 6805556988751, Int.ofNat 5639554760516,
    Int.negSucc 3250939307536, Int.ofNat 1222097501761, Int.negSucc 148064216061, Int.negSucc 135235493999, Int.ofNat 63236511235, Int.ofNat 33804665778, Int.negSucc 46528823230, Int.ofNat 9669826048,
    Int.ofNat 18114641961, Int.negSucc 17261022704, Int.ofNat 2725861150, Int.ofNat 6439221080, Int.negSucc 5239309491, Int.ofNat 14431480, Int.ofNat 2444981384, Int.negSucc 994323665,
    Int.negSucc 1394476291, Int.ofNat 1985541712, Int.negSucc 550736786, Int.negSucc 1271532314, Int.ofNat 1886561916, Int.negSucc 978927055, Int.negSucc 548090334, Int.ofNat 1444406228,
    Int.negSucc 1116088441, Int.negSucc 2659978, Int.ofNat 922967998, Int.negSucc 942024627, Int.ofNat 201247937, Int.ofNat 541139407, Int.negSucc 667953237, Int.ofNat 206796469,
    Int.ofNat 320723959, Int.negSucc 432401709, Int.ofNat 134139275, Int.ofNat 199447809, Int.negSucc 271052271, Int.ofNat 55951910, Int.ofNat 162420259, Int.negSucc 135060276,
    Int.negSucc 19692015, Int.ofNat 90480074, Int.negSucc 50895324, Int.negSucc 22993550, Int.ofNat 54312906, Int.negSucc 18306547, Int.negSucc 29334451, Int.ofNat 27613360,
    Int.ofNat 2336991, Int.negSucc 17232296, Int.ofNat 12250821, Int.ofNat 1093216, Int.negSucc 8765055, Int.ofNat 7493480, Int.negSucc 2819819, Int.negSucc 973842,
    Int.ofNat 2342236, Int.negSucc 2098726, Int.ofNat 1335245, Int.negSucc 682621, Int.ofNat 294052, Int.negSucc 109415, Int.ofNat 35678, Int.negSucc 10288
],
  [
    Int.ofNat 47946071243901, Int.negSucc 84134079102133, Int.ofNat 52447895271624, Int.negSucc 10397984044244, Int.negSucc 29681551595283, Int.ofNat 56815876054405, Int.negSucc 64965285213950, Int.ofNat 54699099214869,
    Int.negSucc 32333479185692, Int.ofNat 6972002423266, Int.ofNat 13185656802960, Int.negSucc 23631249663070, Int.ofNat 24352870192287, Int.negSucc 18643705720207, Int.ofNat 10855231109610, Int.negSucc 4360113746771,
    Int.ofNat 595157826768, Int.ofNat 710206491475, Int.negSucc 639094829542, Int.ofNat 211359385302, Int.ofNat 47926387460, Int.negSucc 74562584480, Int.ofNat 7707198952, Int.ofNat 33281608567,
    Int.negSucc 24212363203, Int.negSucc 1513853808, Int.ofNat 13106249621, Int.negSucc 7479359370, Int.negSucc 1899814262, Int.ofNat 4710743892, Int.negSucc 1313894040, Int.negSucc 2396788799,
    Int.ofNat 2620091596, Int.negSucc 150210602, Int.negSucc 2069012143, Int.ofNat 2176606757, Int.negSucc 552468154, Int.negSucc 1174270217, Int.ofNat 1695240610, Int.negSucc 870292630,
    Int.negSucc 419333422, Int.ofNat 1120937689, Int.negSucc 825993579, Int.negSucc 39689692, Int.ofNat 671449959, Int.negSucc 604961046, Int.ofNat 59903137, Int.ofNat 395713276,
    Int.negSucc 388352178, Int.ofNat 38122653, Int.ofNat 250932147, Int.negSucc 229308123, Int.negSucc 18133852, Int.ofNat 165839003, Int.negSucc 87916600, Int.negSucc 33797230,
    Int.ofNat 76455186, Int.negSucc 45747665, Int.negSucc 25516150, Int.ofNat 58207378, Int.negSucc 13732215, Int.negSucc 34857884, Int.ofNat 25667526, Int.ofNat 5529204,
    Int.negSucc 17628715, Int.ofNat 10619598, Int.ofNat 3099805, Int.negSucc 8652489, Int.ofNat 5380986, Int.negSucc 540883, Int.negSucc 2137789, Int.ofNat 2185754,
    Int.negSucc 1222486, Int.ofNat 371968, Int.ofNat 34481, Int.negSucc 127953, Int.ofNat 98243, Int.negSucc 52232, Int.ofNat 22271, Int.negSucc 8026
],
  [
    Int.negSucc 55819988226825, Int.ofNat 96723045405808, Int.negSucc 57916647776032, Int.ofNat 10339711435013, Int.ofNat 28491144616721, Int.negSucc 46142612954309, Int.ofNat 39896638635101, Int.negSucc 16619394630126,
    Int.negSucc 11546308237809, Int.ofNat 33110619333816, Int.negSucc 41791746352392, Int.ofNat 37846269687450, Int.negSucc 26234369506403, Int.ofNat 13214302166608, Int.negSucc 3362329785500, Int.negSucc 1708055412641,
    Int.ofNat 2858214391791, Int.negSucc 2008238610238, Int.ofNat 823576274919, Int.negSucc 110556867916, Int.negSucc 80694422997, Int.ofNat 26284346345, Int.ofNat 35621101118, Int.negSucc 31888245066,
    Int.negSucc 1626146372, Int.ofNat 18971704274, Int.negSucc 11628018105, Int.negSucc 2334514667, Int.ofNat 7125898480, Int.negSucc 2359402711, Int.negSucc 3366521162, Int.ofNat 3916351946,
    Int.negSucc 166159722, Int.negSucc 3355882869, Int.ofNat 3558816110, Int.negSucc 872430628, Int.negSucc 2059054444, Int.ofNat 2981243056, Int.negSucc 1560071837, Int.negSucc 754288409,
    Int.ofNat 2067933615, Int.negSucc 1566247098, Int.negSucc 36561133, Int.ofNat 1276864847, Int.negSucc 1213121815, Int.ofNat 171489864, Int.ofNat 754057942, Int.negSucc 804324627,
    Int.ofNat 149390169, Int.ofNat 461279750, Int.negSucc 481045187, Int.ofNat 43080949, Int.ofNat 279572881, Int.negSucc 239037697, Int.ofNat 17440358, Int.ofNat 166613905,
    Int.negSucc 154882560, Int.negSucc 26941002, Int.ofNat 135365089, Int.negSucc 56636382, Int.negSucc 56812806, Int.ofNat 65941582, Int.negSucc 7172385, Int.negSucc 35587785,
    Int.ofNat 29582009, Int.ofNat 2322968, Int.negSucc 18629282, Int.ofNat 12602454, Int.negSucc 208161, Int.negSucc 6620724, Int.ofNat 5993740, Int.negSucc 2495419,
    Int.negSucc 262095, Int.ofNat 1291506, Int.negSucc 1196540, Int.ofNat 755003, Int.negSucc 378336, Int.ofNat 159192, Int.negSucc 57825, Int.ofNat 18428
],
  [
    Int.ofNat 39242397495688, Int.negSucc 69282885163656, Int.ofNat 45922426100956, Int.negSucc 18899187971707, Int.negSucc 469613562232, Int.ofNat 5589198019826, Int.ofNat 2736933626919, Int.negSucc 17659543234436,
    Int.ofNat 30483590161137, Int.negSucc 35118936379745, Int.ofNat 30428400344402, Int.negSucc 19657790342770, Int.ofNat 7861870463452, Int.ofNat 881892426789, Int.negSucc 4996959775894, Int.ofNat 5258710511578,
    Int.negSucc 3575687159461, Int.ofNat 1688336024916, Int.negSucc 481513245822, Int.ofNat 19353047149, Int.ofNat 28778516615, Int.ofNat 18306822253, Int.negSucc 24654257595, Int.negSucc 2088765008,
    Int.ofNat 18830437405, Int.negSucc 12080274722, Int.negSucc 2500363905, Int.ofNat 8059954527, Int.negSucc 3002454574, Int.negSucc 3702454218, Int.ofNat 4817672007, Int.negSucc 688077955,
    Int.negSucc 3690384475, Int.ofNat 4489869923, Int.negSucc 1745898797, Int.negSucc 1825218470, Int.ofNat 3514944483, Int.negSucc 2515802507, Int.negSucc 12780277, Int.ofNat 2068168942,
    Int.negSucc 2272553181, Int.ofNat 809076929, Int.ofNat 947001483, Int.negSucc 1614526215, Int.ofNat 874567517, Int.ofNat 377805380, Int.negSucc 1003500404, Int.ofNat 652587709,
    Int.ofNat 152327090, Int.negSucc 608306727, Int.ofNat 397171369, Int.ofNat 82467183, Int.negSucc 349932539, Int.ofNat 242487984, Int.ofNat 79693825, Int.negSucc 239991351,
    Int.ofNat 96225789, Int.ofNat 98146334, Int.negSucc 119913058, Int.ofNat 16429889, Int.ofNat 65143459, Int.negSucc 55993236, Int.negSucc 7791288, Int.ofNat 41126357,
    Int.negSucc 20003796, Int.negSucc 9597559, Int.ofNat 18178174, Int.negSucc 8950009, Int.negSucc 2575529, Int.ofNat 6642785, Int.negSucc 4768706, Int.ofNat 1426860,
    Int.ofNat 638792, Int.negSucc 1178887, Int.ofNat 931431, Int.negSucc 533344, Int.ofNat 247052, Int.negSucc 96807, Int.ofNat 32849, Int.negSucc 9787
],
  [
    Int.negSucc 51356963785199, Int.ofNat 92131564680960, Int.negSucc 64928612027678, Int.ofNat 32345924096257, Int.negSucc 6557617274941, Int.negSucc 5135581436143, Int.ofNat 3006261800007, Int.ofNat 6606418719082,
    Int.negSucc 15606723191489, Int.ofNat 18483220166537, Int.negSucc 14363139681993, Int.ofNat 6189554609654, Int.ofNat 1839011841727, Int.negSucc 6736407682751, Int.ofNat 7811765149433, Int.negSucc 6219591028987,
    Int.ofNat 3731601389655, Int.negSucc 1668293816876, Int.ofNat 501981179034, Int.negSucc 66533109196, Int.negSucc 11124347783, Int.ofNat 2541162656, Int.negSucc 3998012138, Int.ofNat 11114432472,
    Int.negSucc 7381048133, Int.negSucc 2963653330, Int.ofNat 7333808502, Int.negSucc 2513427851, Int.negSucc 4241636167, Int.ofNat 5574377312, Int.negSucc 1207947468, Int.negSucc 3789994790,
    Int.ofNat 5037780320, Int.negSucc 2348271185, Int.negSucc 1420035632, Int.ofNat 3407350609, Int.negSucc 2754786039, Int.ofNat 536377246, Int.ofNat 1504850384, Int.negSucc 2128767120,
    Int.ofNat 1235517995, Int.ofNat 280005761, Int.negSucc 1272214639, Int.ofNat 1137279835, Int.negSucc 201032054, Int.negSucc 653879519, Int.ofNat 792905814, Int.negSucc 270331479,
    Int.negSucc 328089961, Int.ofNat 483337362, Int.negSucc 191410339, Int.negSucc 189839627, Int.ofNat 284307411, Int.negSucc 70308381, Int.negSucc 122566284, Int.ofNat 120947307,
    Int.negSucc 23283944, Int.negSucc 60185529, Int.ofNat 67295895, Int.negSucc 700014, Int.negSucc 48245716, Int.ofNat 24370788, Int.ofNat 14999471, Int.negSucc 20766737,
    Int.ofNat 6442123, Int.ofNat 7145615, Int.negSucc 8985864, Int.ofNat 3261631, Int.ofNat 1276466, Int.negSucc 2489517, Int.ofNat 1620987, Int.negSucc 571934,
    Int.ofNat 31615, Int.ofNat 92837, Int.negSucc 61647, Int.ofNat 19260, Int.ofNat 97, Int.negSucc 3943, Int.ofNat 2764, Int.negSucc 1277
]
]

private def st_HH_bxc3_p4 : List (List Int) := [
  [
    Int.ofNat 68911739593720, Int.negSucc 122617142567830, Int.ofNat 82940058122791, Int.negSucc 33743893862596, Int.negSucc 8043082989009, Int.ofNat 30910261166816, Int.negSucc 32783677813990, Int.ofNat 20094221909136,
    Int.negSucc 3127347093055, Int.negSucc 9368849271443, Int.ofNat 13516582480337, Int.negSucc 10456665238008, Int.ofNat 4111283811030, Int.ofNat 1617475988333, Int.negSucc 4637818184290, Int.ofNat 4906482024945,
    Int.negSucc 3578128772084, Int.ofNat 1934336289510, Int.negSucc 735414089168, Int.ofNat 139988986355, Int.ofNat 37016727142, Int.negSucc 35942027670, Int.ofNat 4509848112, Int.ofNat 9699538007,
    Int.negSucc 8529127634, Int.ofNat 2310997256, Int.ofNat 3276906476, Int.negSucc 5815626977, Int.ofNat 4357881398, Int.negSucc 108648030, Int.negSucc 3837216621, Int.ofNat 4789598181,
    Int.negSucc 2544228901, Int.negSucc 805866611, Int.ofNat 2894217744, Int.negSucc 2765301654, Int.ofNat 1082974196, Int.ofNat 766693158, Int.negSucc 1713396058, Int.ofNat 1443707931,
    Int.negSucc 373759566, Int.negSucc 684645527, Int.ofNat 1069951989, Int.negSucc 647630432, Int.negSucc 141480594, Int.ofNat 633295814, Int.negSucc 517973383, Int.ofNat 36704966,
    Int.ofNat 343062318, Int.negSucc 332517107, Int.ofNat 31639355, Int.ofNat 184439056, Int.negSucc 152703857, Int.ofNat 29962294, Int.ofNat 77354028, Int.negSucc 106920423,
    Int.ofNat 12794513, Int.ofNat 78353191, Int.negSucc 46735560, Int.negSucc 27242466, Int.ofNat 38305608, Int.negSucc 7274717, Int.negSucc 16790002, Int.ofNat 17599334,
    Int.negSucc 1232488, Int.negSucc 9393580, Int.ofNat 7754273, Int.negSucc 1861447, Int.negSucc 2203960, Int.ofNat 2746517, Int.negSucc 1624594, Int.ofNat 490263,
    Int.ofNat 75828, Int.negSucc 204638, Int.ofNat 156288, Int.negSucc 84643, Int.ofNat 37391, Int.negSucc 14237, Int.ofNat 4812, Int.negSucc 1470
],
  [
    Int.negSucc 61223132389174, Int.ofNat 107522873343583, Int.negSucc 68590456391140, Int.ofNat 20432080674628, Int.ofNat 19974057037133, Int.negSucc 40736625485539, Int.ofNat 39310749791148, Int.negSucc 22029180416986,
    Int.negSucc 220866619684, Int.ofNat 17497096959943, Int.negSucc 24666800275139, Int.ofNat 22185995278100, Int.negSucc 14190639280255, Int.ofNat 5531487603288, Int.ofNat 534047413725, Int.negSucc 3112693574084,
    Int.ofNat 3079649785787, Int.negSucc 1916403871686, Int.ofNat 774965725349, Int.negSucc 132921063241, Int.negSucc 56208693503, Int.ofNat 32640629504, Int.ofNat 14815170355, Int.negSucc 21476835129,
    Int.ofNat 2780653992, Int.ofNat 11727926203, Int.negSucc 11539976771, Int.ofNat 3229469247, Int.ofNat 3766200343, Int.negSucc 5601061043, Int.ofNat 3746433771, Int.negSucc 1041201724,
    Int.negSucc 837265819, Int.ofNat 1612815831, Int.negSucc 1629311742, Int.ofNat 1157104195, Int.negSucc 366609376, Int.negSucc 519320628, Int.ofNat 1128438404, Int.negSucc 1076469674,
    Int.ofNat 364249240, Int.ofNat 532626333, Int.negSucc 973833447, Int.ofNat 645024240, Int.ofNat 118070593, Int.negSucc 650688891, Int.ofNat 572196153, Int.negSucc 50668148,
    Int.negSucc 397445758, Int.ofNat 394909211, Int.negSucc 66127864, Int.negSucc 225627013, Int.ofNat 261986208, Int.negSucc 33599355, Int.negSucc 181699214, Int.ofNat 136037931,
    Int.ofNat 38254914, Int.negSucc 105800687, Int.ofNat 44617643, Int.ofNat 37972038, Int.negSucc 59470909, Int.ofNat 11382215, Int.ofNat 35373816, Int.negSucc 28745968,
    Int.negSucc 2319104, Int.ofNat 19374140, Int.negSucc 14446872, Int.ofNat 726884, Int.ofNat 7441309, Int.negSucc 7476542, Int.ofNat 3587617, Int.negSucc 94914,
    Int.negSucc 1475326, Int.ofNat 1569263, Int.negSucc 1083485, Int.ofNat 588602, Int.negSucc 268164, Int.ofNat 105624, Int.negSucc 36591, Int.ofNat 11269
],
  [
    Int.ofNat 17537180992687, Int.negSucc 29365609863596, Int.ofNat 15156679401344, Int.ofNat 394909324635, Int.negSucc 9741611453862, Int.ofNat 8834509557587, Int.ofNat 1088351099459, Int.negSucc 14618824200626,
    Int.ofNat 25305226237112, Int.negSucc 28879186500830, Int.ofNat 24876770725822, Int.negSucc 16092951270542, Int.ofNat 6580777939475, Int.ofNat 459683532579, Int.negSucc 3809982962881, Int.ofNat 4088451095877,
    Int.negSucc 2797952394517, Int.ofNat 1316060039706, Int.negSucc 356694267217, Int.negSucc 12162521285, Int.ofNat 43662779544, Int.ofNat 6335767935, Int.negSucc 21337956916, Int.ofNat 2190721198,
    Int.ofNat 14964762437, Int.negSucc 13441218492, Int.ofNat 1487081772, Int.ofNat 6996935161, Int.negSucc 7032300291, Int.ofNat 2544233717, Int.ofNat 990717124, Int.negSucc 1655162738,
    Int.ofNat 802762910, Int.negSucc 254765001, Int.ofNat 499767224, Int.negSucc 830955287, Int.ofNat 520938566, Int.ofNat 383608218, Int.negSucc 1174532965, Int.ofNat 1135512497,
    Int.negSucc 242055290, Int.negSucc 793554020, Int.ofNat 1147235474, Int.negSucc 570562632, Int.negSucc 379816549, Int.ofNat 864226481, Int.negSucc 555057087, Int.negSucc 155938667,
    Int.ofNat 581546490, Int.negSucc 402922061, Int.negSucc 98622419, Int.ofNat 391081134, Int.negSucc 219615138, Int.negSucc 103963716, Int.ofNat 212907049, Int.negSucc 101402466,
    Int.negSucc 68694672, Int.ofNat 137529695, Int.negSucc 43675040, Int.negSucc 79839911, Int.ofNat 76833322, Int.ofNat 9235398, Int.negSucc 54081952, Int.ofNat 31222098,
    Int.ofNat 12506975, Int.negSucc 29766711, Int.ofNat 16085004, Int.ofNat 3945727, Int.negSucc 13037374, Int.ofNat 10429722, Int.negSucc 3723255, Int.negSucc 1193615,
    Int.ofNat 2909910, Int.negSucc 2581654, Int.ofNat 1635274, Int.negSucc 835797, Int.ofNat 361627, Int.negSucc 135764, Int.ofNat 44875, Int.negSucc 13182
],
  [
    Int.ofNat 65256636700125, Int.negSucc 116232249565715, Int.ofNat 77961917541276, Int.negSucc 27699511095466, Int.negSucc 19586439667916, Int.ofNat 51314950082373, Int.negSucc 61400339444632, Int.ofNat 51556866372028,
    Int.negSucc 29517785304602, Int.ofNat 5226820897476, Int.ofNat 13165334461219, Int.negSucc 21808088698271, Int.ofNat 21391677764982, Int.negSucc 15513160257676, Int.ofNat 8337629471777, Int.negSucc 2776103227304,
    Int.negSucc 165660731157, Int.ofNat 967395967335, Int.negSucc 693203787432, Int.ofNat 230349237641, Int.ofNat 19693529649, Int.negSucc 49789043192, Int.ofNat 103368646, Int.ofNat 26991508047,
    Int.negSucc 15432590737, Int.negSucc 5762912186, Int.ofNat 13326610517, Int.negSucc 7191641001, Int.negSucc 968158071, Int.ofNat 3469793379, Int.negSucc 1274095725, Int.negSucc 917550658,
    Int.ofNat 609899332, Int.ofNat 1164672950, Int.negSucc 2111577208, Int.ofNat 1166770584, Int.ofNat 798967488, Int.negSucc 2131997346, Int.ofNat 1812896339, Int.negSucc 184900716,
    Int.negSucc 1393807846, Int.ofNat 1733638032, Int.negSucc 718959793, Int.negSucc 691088757, Int.ofNat 1303789969, Int.negSucc 754219891, Int.negSucc 286274934, Int.ofNat 854943655,
    Int.negSucc 577477751, Int.negSucc 133152369, Int.ofNat 539778967, Int.negSucc 327810070, Int.negSucc 91598107, Int.ofNat 288301256, Int.negSucc 199776810, Int.negSucc 52167264,
    Int.ofNat 211382359, Int.negSucc 106635134, Int.negSucc 89693041, Int.ofNat 125504448, Int.negSucc 19441515, Int.negSucc 65870642, Int.ofNat 58145620, Int.ofNat 1416210,
    Int.negSucc 36960290, Int.ofNat 26695587, Int.negSucc 315387, Int.negSucc 14454256, Int.ofNat 12938539, Int.negSucc 4856744, Int.negSucc 1261077, Int.ofNat 3232329,
    Int.negSucc 2660374, Int.ofNat 1479821, Int.negSucc 616394, Int.ofNat 189834, Int.negSucc 35493, Int.negSucc 2740, Int.ofNat 5970, Int.negSucc 3211
],
  [
    Int.negSucc 113899335668969, Int.ofNat 201077691427951, Int.negSucc 131106776549022, Int.ofNat 43863174989337, Int.ofNat 30365902824458, Int.negSucc 69644053828996, Int.ofNat 68250922588787, Int.negSucc 36579808308749,
    Int.negSucc 5899750326948, Int.ofNat 40348131872326, Int.negSucc 56015401607651, Int.ofNat 52489479040496, Int.negSucc 36885387614291, Int.ofNat 18553275671347, Int.negSucc 4452228951335, Int.negSucc 2852065236567,
    Int.ofNat 4492493846344, Int.negSucc 3208435459270, Int.ofNat 1408599955276, Int.negSucc 278505387831, Int.negSucc 82580001877, Int.ofNat 53653014019, Int.ofNat 23769351911, Int.negSucc 29957212558,
    Int.negSucc 2835674337, Int.ofNat 20763276617, Int.negSucc 12386893034, Int.negSucc 2505470727, Int.ofNat 7026283966, Int.negSucc 1803166877, Int.negSucc 3328098744, Int.ofNat 2450673052,
    Int.ofNat 2211786911, Int.negSucc 5166712782, Int.ofNat 3561035857, Int.ofNat 964460441, Int.negSucc 4517924731, Int.ofNat 4475313034, Int.negSucc 1203762425, Int.negSucc 2538682362,
    Int.ofNat 3881524771, Int.negSucc 2144022883, Int.negSucc 910215497, Int.ofNat 2704018204, Int.negSucc 1996942854, Int.negSucc 151313840, Int.ofNat 1665817443, Int.negSucc 1452921458,
    Int.ofNat 63021644, Int.ofNat 1023465300, Int.negSucc 897200608, Int.ofNat 43551750, Int.ofNat 590730480, Int.negSucc 543852718, Int.negSucc 1083793, Int.ofNat 414705613,
    Int.negSucc 290530798, Int.negSucc 96542377, Int.ofNat 256626618, Int.negSucc 103857201, Int.negSucc 99934273, Int.ofNat 132934858, Int.negSucc 21124873, Int.negSucc 67082252,
    Int.ofNat 56621364, Int.negSucc 1640979, Int.negSucc 29720291, Int.ofNat 23279849, Int.negSucc 3402400, Int.negSucc 8466304, Int.ofNat 8855770, Int.negSucc 4172115,
    Int.ofNat 143851, Int.ofNat 1515981, Int.negSucc 1532472, Int.ofNat 995087, Int.negSucc 505377, Int.ofNat 214225, Int.negSucc 78177, Int.ofNat 24997
],
  [
    Int.ofNat 72222178353702, Int.negSucc 127224751662246, Int.ofNat 83096708544177, Int.negSucc 30846339895755, Int.negSucc 8784992933758, Int.ofNat 22810621864292, Int.negSucc 11077122578362, Int.negSucc 15447203480416,
    Int.ofNat 41484701889141, Int.negSucc 55180903202280, Int.ofNat 52719157877208, Int.negSucc 38122242249397, Int.ofNat 19401178495582, Int.negSucc 3863628852362, Int.negSucc 4860492079744, Int.ofNat 7108039214294,
    Int.negSucc 5512047673239, Int.ofNat 2895435134971, Int.negSucc 955497726415, Int.ofNat 85034511397, Int.ofNat 78931686490, Int.negSucc 13660653022, Int.negSucc 25202033733, Int.ofNat 6983214249,
    Int.ofNat 15732660802, Int.negSucc 14221173381, Int.ofNat 167476262, Int.ofNat 6490479164, Int.negSucc 2026894066, Int.negSucc 3980233858, Int.ofNat 3427680663, Int.ofNat 2485694911,
    Int.negSucc 7051283359, Int.ofNat 5826910880, Int.negSucc 17639386, Int.negSucc 5522933419, Int.ofNat 6710857255, Int.negSucc 3148569368, Int.negSucc 2162699585, Int.ofNat 5231126475,
    Int.negSucc 4109898210, Int.ofNat 200740514, Int.ofNat 3181223802, Int.negSucc 3513762476, Int.ofNat 1048756946, Int.ofNat 1698492839, Int.negSucc 2455005065, Int.ofNat 1026808266,
    Int.ofNat 903414475, Int.negSucc 1558332264, Int.ofNat 699227366, Int.ofNat 539874268, Int.negSucc 954565174, Int.ofNat 364585838, Int.ofNat 391569321, Int.negSucc 540653687,
    Int.ofNat 128740457, Int.ofNat 281075907, Int.negSucc 289182323, Int.negSucc 2224398, Int.ofNat 197380131, Int.negSucc 119159435, Int.negSucc 48135463, Int.ofNat 101786999,
    Int.negSucc 39627818, Int.negSucc 30388009, Int.ofNat 43636072, Int.negSucc 16897789, Int.negSucc 9127865, Int.ofNat 16260865, Int.negSucc 10148066, Int.ofNat 2026389,
    Int.ofNat 2433402, Int.negSucc 3249779, Int.ofNat 2386145, Int.negSucc 1321506, Int.ofNat 601396, Int.negSucc 233584, Int.ofNat 79059, Int.negSucc 23618
],
  [
    Int.ofNat 11285568380325, Int.negSucc 20457956607629, Int.ofNat 13659080719465, Int.negSucc 1580007282437, Int.negSucc 14848525858457, Int.ofNat 32152881016901, Int.negSucc 45072062453443, Int.ofNat 48901135180581,
    Int.negSucc 42002231883270, Int.ofNat 26842820626439, Int.negSucc 8862299010322, Int.negSucc 6136130589369, Int.ofNat 14513522259601, Int.negSucc 15895449377782, Int.ofNat 12511950843957, Int.negSucc 7494811220036,
    Int.ofNat 3267929879432, Int.negSucc 818798727967, Int.negSucc 76442190859, Int.ofNat 149368509493, Int.negSucc 22158251575, Int.negSucc 33165649606, Int.ofNat 10973764671, Int.ofNat 16032692649,
    Int.negSucc 14436214364, Int.negSucc 781870596, Int.ofNat 7060312605, Int.negSucc 1298957732, Int.negSucc 4978146787, Int.ofNat 3282019484, Int.ofNat 3897568099, Int.negSucc 8482976859,
    Int.ofNat 5989253306, Int.ofNat 1102394135, Int.negSucc 6909439328, Int.ofNat 7346784726, Int.negSucc 2838102150, Int.negSucc 2831213986, Int.ofNat 5714959893, Int.negSucc 4275803665,
    Int.ofNat 188161447, Int.ofNat 3232946145, Int.negSucc 3679429327, Int.ofNat 1346919256, Int.ofNat 1482098573, Int.negSucc 2497186810, Int.ofNat 1315124047, Int.ofNat 602226660,
    Int.negSucc 1533468864, Int.ofNat 932328688, Int.ofNat 318218724, Int.negSucc 916440204, Int.ofNat 497325891, Int.ofNat 210187208, Int.negSucc 494225016, Int.ofNat 261123345,
    Int.ofNat 152374900, Int.negSucc 310260256, Int.ofNat 97804849, Int.ofNat 152498470, Int.negSucc 153438474, Int.negSucc 784542, Int.ofNat 91788493, Int.negSucc 58504576,
    Int.negSucc 12662553, Int.ofNat 39835533, Int.negSucc 21930761, Int.negSucc 3248562, Int.ofNat 12825115, Int.negSucc 8964240, Int.ofNat 2150184, Int.ofNat 1682448,
    Int.negSucc 2312369, Int.ofNat 1553872, Int.negSucc 730646, Int.ofNat 252414, Int.negSucc 58210, Int.ofNat 2892, Int.ofNat 5305, Int.negSucc 3408
],
  [
    Int.negSucc 75199393115762, Int.ofNat 133649537859605, Int.negSucc 89122000112755, Int.ofNat 31743260093286, Int.ofNat 20122111283910, Int.negSucc 51569909826033, Int.ofNat 56324403678044, Int.negSucc 38120825539800,
    Int.ofNat 7978886383899, Int.ofNat 21103346360226, Int.negSucc 39450196847217, Int.ofNat 43688539508114, Int.negSucc 36485718434884, Int.ofNat 23814378060064, Int.negSucc 11558409904706, Int.ofNat 3191893376372,
    Int.ofNat 704743616019, Int.negSucc 1465230911457, Int.ofNat 892414720336, Int.negSucc 240687802583, Int.negSucc 45710477937, Int.ofNat 51936396756, Int.ofNat 9037384296, Int.negSucc 26291235134,
    Int.ofNat 6482305695, Int.ofNat 9209007913, Int.negSucc 5899480028, Int.negSucc 3035087661, Int.ofNat 3202204690, Int.ofNat 4546244619, Int.negSucc 9837266639, Int.ofNat 6126118310,
    Int.ofNat 3244098499, Int.negSucc 10047540721, Int.ofNat 9113525631, Int.negSucc 1912918902, Int.negSucc 5557808795, Int.ofNat 8086769733, Int.negSucc 4702776405, Int.negSucc 1304632867,
    Int.ofNat 5205343643, Int.negSucc 4610189462, Int.ofNat 813680612, Int.ofNat 2756109339, Int.negSucc 3378580054, Int.ofNat 1223038834, Int.ofNat 1315888401, Int.negSucc 2125612342,
    Int.ofNat 977826030, Int.ofNat 690586386, Int.negSucc 1257531101, Int.ofNat 519948737, Int.ofNat 397310632, Int.negSucc 660493543, Int.ofNat 292830758, Int.ofNat 245410497,
    Int.negSucc 420018771, Int.ofNat 111723561, Int.ofNat 224916453, Int.negSucc 211283508, Int.negSucc 14215370, Int.ofNat 137624680, Int.negSucc 74813329, Int.negSucc 32321518,
    Int.ofNat 59482768, Int.negSucc 19952434, Int.negSucc 16934793, Int.ofNat 20357166, Int.negSucc 5288542, Int.negSucc 6266161, Int.ofNat 7632585, Int.negSucc 3580970,
    Int.negSucc 248485, Int.ofNat 1840293, Int.negSucc 1774467, Int.ofNat 1143849, Int.negSucc 581203, Int.ofNat 246951, Int.negSucc 90358, Int.ofNat 28963
]
]

private def st_HH_bxc3_p5 : List (List Int) := [
  [
    Int.ofNat 84083876948452, Int.negSucc 148953106575075, Int.ofNat 99216835920505, Int.negSucc 38881955293223, Int.negSucc 9492011161878, Int.ofNat 30762375270641, Int.negSucc 22926842373506, Int.negSucc 3876237480320,
    Int.ofNat 33796442585344, Int.negSucc 53226697991961, Int.ofNat 56182868365238, Int.negSucc 45018333783656, Int.ofNat 27157762084283, Int.negSucc 10405273924774, Int.negSucc 517507367119, Int.ofNat 4889153697553,
    Int.negSucc 4739603880167, Int.ofNat 2811859363403, Int.negSucc 1046802811485, Int.ofNat 139716555702, Int.ofNat 78224239530, Int.negSucc 24901660621, Int.negSucc 27160260374, Int.ofNat 19469119738,
    Int.ofNat 4719483708, Int.negSucc 11112433657, Int.ofNat 3954152256, Int.negSucc 495171637, Int.ofNat 5025127673, Int.negSucc 8861742427, Int.ofNat 4544484114, Int.ofNat 5503646004,
    Int.negSucc 12559459133, Int.ofNat 10797367962, Int.negSucc 1822268227, Int.negSucc 7485746740, Int.ofNat 10722087768, Int.negSucc 6528375408, Int.negSucc 1302209914, Int.ofNat 6936465067,
    Int.negSucc 6769654528, Int.ofNat 1910983264, Int.ofNat 3332123676, Int.negSucc 5012970622, Int.ofNat 2502295493, Int.ofNat 1328305668, Int.negSucc 3136985086, Int.ofNat 1991974841,
    Int.ofNat 493950652, Int.negSucc 1888709987, Int.ofNat 1245258787, Int.ofNat 237872968, Int.negSucc 1052098432, Int.ofNat 739002543, Int.ofNat 152871664, Int.negSucc 670761292,
    Int.ofNat 383563944, Int.ofNat 201972753, Int.negSucc 393670263, Int.ofNat 123929433, Int.ofNat 173209406, Int.negSucc 182867476, Int.ofNat 8986254, Int.ofNat 97104126,
    Int.negSucc 64238386, Int.negSucc 10899790, Int.ofNat 39876629, Int.negSucc 21078400, Int.negSucc 5440562, Int.ofNat 15306583, Int.negSucc 10527247, Int.ofNat 2306319,
    Int.ofNat 2611854, Int.negSucc 3650299, Int.ofNat 2750609, Int.negSucc 1554790, Int.ofNat 720204, Int.negSucc 284307, Int.ofNat 97728, Int.negSucc 29644
],
  [
    Int.negSucc 23139744550119, Int.ofNat 40505555051157, Int.negSucc 26697261234735, Int.ofNat 13190589116999, Int.negSucc 7966066574211, Int.ofNat 13826824756044, Int.negSucc 26912852611911, Int.ofNat 39265190955088,
    Int.negSucc 43578618467701, Int.ofNat 37115206383536, Int.negSucc 22608048723954, Int.ofNat 6080494104139, Int.ofNat 6670795194327, Int.negSucc 12731148421736, Int.ofNat 12625695695285, Int.negSucc 9025933400591,
    Int.ofNat 4825988262384, Int.negSucc 1799029687795, Int.ofNat 328278575294, Int.ofNat 68268512605, Int.negSucc 37388684950, Int.negSucc 26074712763, Int.ofNat 22554542620, Int.ofNat 5373266704,
    Int.negSucc 15550582821, Int.ofNat 8874534978, Int.negSucc 3442442460, Int.ofNat 5337464742, Int.negSucc 6765580662, Int.ofNat 1040122337, Int.ofNat 8745805818, Int.negSucc 13961018538,
    Int.ofNat 9832872782, Int.ofNat 426650427, Int.negSucc 9363003160, Int.ofNat 11284646319, Int.negSucc 5995991495, Int.negSucc 2016862574, Int.ofNat 7330078562, Int.negSucc 6971913154,
    Int.ofNat 2144110025, Int.ofNat 3109075352, Int.negSucc 5135802840, Int.ofNat 3082299623, Int.ofNat 741623423, Int.negSucc 3062422094, Int.ofNat 2485919497, Int.negSucc 140367203,
    Int.negSucc 1688717651, Int.ofNat 1629192986, Int.negSucc 258439720, Int.negSucc 926372380, Int.ofNat 980678467, Int.negSucc 156205988, Int.negSucc 561711468, Int.ofNat 542336237,
    Int.negSucc 26908047, Int.negSucc 351751803, Int.ofNat 267349808, Int.ofNat 55028774, Int.negSucc 202672433, Int.ofNat 91141534, Int.ofNat 58543636, Int.negSucc 84227700,
    Int.ofNat 21361061, Int.ofNat 28235588, Int.negSucc 28070762, Int.ofNat 5042785, Int.ofNat 9929985, Int.negSucc 10181961, Int.ofNat 3992161, Int.ofNat 936609,
    Int.negSucc 2571887, Int.ofNat 2169266, Int.negSucc 1262535, Int.ofNat 577836, Int.negSucc 217991, Int.ofNat 69094, Int.negSucc 18454, Int.ofNat 4093
],
  [
    Int.negSucc 54365068538790, Int.ofNat 96825013273446, Int.negSucc 64929746024040, Int.ofNat 23158689412722, Int.ofNat 15651483599005, Int.negSucc 40462432660079, Int.ofNat 45803552821374, Int.negSucc 33300666839789,
    Int.ofNat 10367655139221, Int.ofNat 13281068818267, Int.negSucc 29642970447959, Int.ofNat 35142833451242, Int.negSucc 31010853552324, Int.ofNat 21551741450282, Int.negSucc 11538162045400, Int.ofNat 4153367311486,
    Int.negSucc 299277214611, Int.negSucc 830045072866, Int.ofNat 630455510146, Int.negSucc 188870248644, Int.negSucc 34513203753, Int.ofNat 43833707559, Int.ofNat 8475161180, Int.negSucc 28733621775,
    Int.ofNat 15655630606, Int.negSucc 1028864138, Int.negSucc 1104587737, Int.negSucc 824409157, Int.negSucc 3143254426, Int.ofNat 11032939384, Int.negSucc 13866263075, Int.ofNat 7016702689,
    Int.ofNat 4908247601, Int.negSucc 13056336310, Int.ofNat 12139917387, Int.negSucc 3812703147, Int.negSucc 5431216235, Int.ofNat 9563124278, Int.negSucc 6896021605, Int.ofNat 374814788,
    Int.ofNat 4939148764, Int.negSucc 5718990857, Int.ofNat 2419966301, Int.ofNat 1768191200, Int.negSucc 3597393866, Int.ofNat 2258840095, Int.ofNat 391603203, Int.negSucc 1966887397,
    Int.ofNat 1550051518, Int.negSucc 8508396, Int.negSucc 1087682879, Int.ofNat 908363264, Int.ofNat 5941438, Int.negSucc 585533321, Int.ofNat 453746688, Int.ofNat 16669329,
    Int.negSucc 326554940, Int.ofNat 236020921, Int.ofNat 65649770, Int.negSucc 193690474, Int.ofNat 70846311, Int.ofNat 70478779, Int.negSucc 74201567, Int.ofNat 1432462,
    Int.ofNat 35443320, Int.negSucc 17380616, Int.negSucc 9462008, Int.ofNat 14537963, Int.negSucc 4037182, Int.negSucc 5230036, Int.ofNat 6655567, Int.negSucc 3381308,
    Int.ofNat 50210, Int.ofNat 1450237, Int.negSucc 1491006, Int.ofNat 988862, Int.negSucc 511749, Int.ofNat 220443, Int.negSucc 81560, Int.ofNat 26391
],
  [
    Int.ofNat 66737263711965, Int.negSucc 118557589430702, Int.ofNat 79915575558979, Int.negSucc 32951889319665, Int.negSucc 4857760312048, Int.ofNat 21727168859090, Int.negSucc 16011488350646, Int.negSucc 4514741469261,
    Int.ofNat 27588556529939, Int.negSucc 42612355045636, Int.ofNat 44858454852063, Int.negSucc 36078961754666, Int.ofNat 22013157893310, Int.negSucc 8750744814399, Int.ofNat 16681655084, Int.ofNat 3578278382187,
    Int.negSucc 3589899781501, Int.ofNat 2157388486976, Int.negSucc 811411863525, Int.ofNat 114003354606, Int.ofNat 53144562135, Int.negSucc 10412424474, Int.negSucc 30291473839, Int.ofNat 22463317809,
    Int.ofNat 337352651, Int.negSucc 10461590151, Int.ofNat 9333247017, Int.negSucc 8622777325, Int.ofNat 10836779780, Int.negSucc 9858561517, Int.ofNat 1838633852, Int.ofNat 9257697146,
    Int.negSucc 15282641811, Int.ofNat 11852261538, Int.negSucc 1586547799, Int.negSucc 8434058137, Int.ofNat 11863092002, Int.negSucc 7507162383, Int.negSucc 768266949, Int.ofNat 7051577413,
    Int.negSucc 7427439058, Int.ofNat 2735377390, Int.ofNat 2815813225, Int.negSucc 5131253540, Int.ofNat 3106454604, Int.ofNat 730670100, Int.negSucc 2954901849, Int.ofNat 2292827986,
    Int.ofNat 3389733, Int.negSucc 1671942736, Int.ofNat 1409685215, Int.ofNat 11490624, Int.negSucc 906759572, Int.ofNat 714565962, Int.negSucc 11232578, Int.negSucc 496576231,
    Int.ofNat 416528076, Int.ofNat 59565785, Int.negSucc 332441816, Int.ofNat 164926615, Int.ofNat 112303588, Int.negSucc 161361197, Int.ofNat 23067424, Int.ofNat 77806601,
    Int.negSucc 55181625, Int.negSucc 11725821, Int.ofNat 38276713, Int.negSucc 19450206, Int.negSucc 6967770, Int.ofNat 16682700, Int.negSucc 11454007, Int.ofNat 2665754,
    Int.ofNat 2655063, Int.negSucc 3848033, Int.ofNat 2938147, Int.negSucc 1676712, Int.ofNat 783280, Int.negSucc 311737, Int.ofNat 108035, Int.negSucc 33044
],
  [
    Int.negSucc 12416103582446, Int.ofNat 21993961086873, Int.negSucc 15443182839745, Int.ofNat 9765703141878, Int.negSucc 9128330230714, Int.ofNat 14528561628380, Int.negSucc 23110505298791, Int.ofNat 29903104420843,
    Int.negSucc 30759249215324, Int.ofNat 24615654292886, Int.negSucc 13798097846976, Int.ofNat 2442481423727, Int.ofNat 5786697872434, Int.negSucc 9288569606430, Int.ofNat 8715364809982, Int.negSucc 6005795081220,
    Int.ofNat 3098495746343, Int.negSucc 1099062769510, Int.ofNat 175211062866, Int.ofNat 47711047501, Int.negSucc 13553205652, Int.negSucc 24982930750, Int.ofNat 14795021395, Int.ofNat 9228078653,
    Int.negSucc 18537495218, Int.ofNat 14725409832, Int.negSucc 9771075812, Int.ofNat 7423445623, Int.negSucc 3243139277, Int.negSucc 5037616152, Int.ofNat 13252310172, Int.negSucc 15005541254,
    Int.ofNat 8228140266, Int.ofNat 2702906397, Int.negSucc 10921334456, Int.ofNat 11823035915, Int.negSucc 5844981859, Int.negSucc 2409913225, Int.ofNat 7740345007, Int.negSucc 7332926677,
    Int.ofNat 2382369754, Int.ofNat 3026677451, Int.negSucc 5251354810, Int.ofNat 3360447311, Int.ofNat 499390991, Int.negSucc 2991256489, Int.ofNat 2595987640, Int.negSucc 376287637,
    Int.negSucc 1558580549, Int.ofNat 1693893028, Int.negSucc 358439334, Int.negSucc 791768346, Int.ofNat 893312736, Int.negSucc 283677619, Int.negSucc 383895608, Int.ofNat 553768715,
    Int.negSucc 150233296, Int.negSucc 287496531, Int.ofNat 293124343, Int.ofNat 23237, Int.negSucc 178172947, Int.ofNat 101795650, Int.ofNat 42004850, Int.negSucc 77869341,
    Int.ofNat 21220671, Int.ofNat 28955446, Int.negSucc 29692041, Int.ofNat 5151124, Int.ofNat 11808186, Int.negSucc 12589192, Int.ofNat 5567272, Int.ofNat 489281,
    Int.negSucc 2828837, Int.ofNat 2624913, Int.negSucc 1636398, Int.ofNat 803393, Int.negSucc 328910, Int.ofNat 115492, Int.negSucc 35340, Int.ofNat 9513
],
  [
    Int.negSucc 37216085669239, Int.ofNat 66435254150324, Int.negSucc 45034289080869, Int.ofNat 17075563647393, Int.ofNat 8782379108030, Int.negSucc 25147235518072, Int.ofNat 28435103184920, Int.negSucc 19865367830781,
    Int.ofNat 4522608081435, Int.ofNat 11039611126667, Int.negSucc 21511489877657, Int.ofNat 24621972165462, Int.negSucc 21334584033502, Int.ofNat 14629254578322, Int.negSucc 7727342770565, Int.ofNat 2723005710189,
    Int.negSucc 155300992233, Int.negSucc 571654118888, Int.ofNat 421089049487, Int.negSucc 124085194156, Int.negSucc 19707944939, Int.ofNat 20984580418, Int.ofNat 15564443265, Int.negSucc 27944716147,
    Int.ofNat 16504021003, Int.negSucc 2864622308, Int.negSucc 3058791918, Int.ofNat 5594401548, Int.negSucc 9757758161, Int.ofNat 13380894908, Int.negSucc 11349272216, Int.ofNat 2514216979,
    Int.ofNat 8025815448, Int.negSucc 13422404607, Int.ofNat 10661659775, Int.negSucc 2188217674, Int.negSucc 6076153809, Int.ofNat 9234787405, Int.negSucc 6314097019, Int.ofNat 136810368,
    Int.ofNat 4714260702, Int.negSucc 5390237375, Int.ofNat 2393388636, Int.ofNat 1490846510, Int.negSucc 3284578806, Int.ofNat 2205906480, Int.ofNat 110950008, Int.negSucc 1658937320,
    Int.ofNat 1481941887, Int.negSucc 172985227, Int.negSucc 793496055, Int.ofNat 771540810, Int.negSucc 194966355, Int.negSucc 338324925, Int.ofNat 446315227, Int.negSucc 126022288,
    Int.negSucc 216005681, Int.ofNat 233945570, Int.negSucc 10975128, Int.negSucc 134077880, Int.ofNat 75750960, Int.ofNat 35947073, Int.negSucc 55178868, Int.ofNat 4544759,
    Int.ofNat 27673253, Int.negSucc 16148251, Int.negSucc 6271356, Int.ofNat 12656434, Int.negSucc 5302233, Int.negSucc 2569251, Int.ofNat 4667487, Int.negSucc 2741642,
    Int.ofNat 341912, Int.ofNat 866360, Int.negSucc 998125, Int.ofNat 687857, Int.negSucc 363067, Int.ofNat 158280, Int.negSucc 59027, Int.ofNat 19207
],
  [
    Int.ofNat 36761074913645, Int.negSucc 65799461376642, Int.ofNat 45765446747912, Int.negSucc 21340155878405, Int.ofNat 1553907944893, Int.ofNat 7435810025620, Int.negSucc 4680723124723, Int.negSucc 5855019291468,
    Int.ofNat 17787056980826, Int.negSucc 25505489490155, Int.ofNat 26427005045847, Int.negSucc 21399563662180, Int.ofNat 13451543624952, Int.negSucc 5876225085774, Int.ofNat 748924553993, Int.ofNat 1529042912110,
    Int.negSucc 1760851417406, Int.ofNat 1108807019774, Int.negSucc 432623552405, Int.ofNat 70825647498, Int.ofNat 17904314302, Int.ofNat 2930684963, Int.negSucc 21146363968, Int.ofNat 12214701467,
    Int.ofNat 4728485536, Int.negSucc 13490649600, Int.ofNat 13827701622, Int.negSucc 11763418749, Int.ofNat 9090508428, Int.negSucc 3823446660, Int.negSucc 4310195886, Int.ofNat 11651648295,
    Int.negSucc 13289261706, Int.ofNat 7828757734, Int.ofNat 1435223814, Int.negSucc 8847749118, Int.ofNat 10166224359, Int.negSucc 5435438788, Int.negSucc 1658960427, Int.ofNat 6385767311,
    Int.negSucc 6078782194, Int.ofNat 1923647678, Int.ofNat 2534087679, Int.negSucc 4175695437, Int.ofNat 2414407953, Int.ofNat 612142052, Int.negSucc 2301759278, Int.ofNat 1771428568,
    Int.negSucc 30945750, Int.negSucc 1192930769, Int.ofNat 1055613286, Int.negSucc 120127284, Int.negSucc 599257505, Int.ofNat 580479977, Int.negSucc 69201970, Int.negSucc 338785294,
    Int.ofNat 307149438, Int.ofNat 16221054, Int.negSucc 220353524, Int.ofNat 117818515, Int.ofNat 77315966, Int.negSucc 112952293, Int.ofNat 9856347, Int.ofNat 63810103,
    Int.negSucc 42119036, Int.negSucc 12028336, Int.ofNat 32293224, Int.negSucc 16158327, Int.negSucc 5443035, Int.ofNat 13243686, Int.negSucc 9023494, Int.ofNat 2031808,
    Int.ofNat 2152993, Int.negSucc 3060829, Int.ofNat 2321624, Int.negSucc 1319536, Int.ofNat 614713, Int.negSucc 244182, Int.ofNat 84521, Int.negSucc 25837
],
  [
    Int.negSucc 4870398632375, Int.ofNat 8794627458071, Int.negSucc 6787392802481, Int.ofNat 5612258015431, Int.negSucc 6841931502543, Int.ofNat 10528535702261, Int.negSucc 15008469489810, Int.ofNat 17835691849506,
    Int.negSucc 17209430962707, Int.ofNat 12978909844269, Int.negSucc 6644340354494, Int.ofNat 456112292941, Int.ofNat 3755932955936, Int.negSucc 5327794371531, Int.ofNat 4764011874847, Int.negSucc 3171813593574,
    Int.ofNat 1579894489440, Int.negSucc 532028147652, Int.ofNat 71110531556, Int.ofNat 28022904582, Int.negSucc 5719187486, Int.negSucc 10692571713, Int.ofNat 541240547, Int.ofNat 14124864662,
    Int.negSucc 18095646899, Int.ofNat 13259864912, Int.negSucc 6765923713, Int.ofNat 1447423276, Int.ofNat 3964925013, Int.negSucc 9424510423, Int.ofNat 12220256060, Int.negSucc 9686259684,
    Int.ofNat 2316300197, Int.ofNat 5786803307, Int.negSucc 10127244155, Int.ofNat 8579234301, Int.negSucc 2626767150, Int.negSucc 3719106599, Int.ofNat 6852110490, Int.negSucc 5395678391,
    Int.ofNat 956499242, Int.ofNat 3084482477, Int.negSucc 4260033885, Int.ofNat 2363177586, Int.ofNat 701875518, Int.negSucc 2443365159, Int.ofNat 1950469917, Int.negSucc 205350132,
    Int.negSucc 1188494109, Int.ofNat 1274722613, Int.negSucc 317326086, Int.negSucc 617055155, Int.ofNat 711649265, Int.negSucc 185446164, Int.negSucc 293031945, Int.ofNat 378879559,
    Int.negSucc 109549274, Int.negSucc 191864210, Int.ofNat 207036054, Int.ofNat 2205264, Int.negSucc 132905598, Int.ofNat 70126597, Int.ofNat 41756209, Int.negSucc 64542586,
    Int.ofNat 14411654, Int.ofNat 26942486, Int.negSucc 26174670, Int.ofNat 4814305, Int.ofNat 9724288, Int.negSucc 10565529, Int.ofNat 4785410, Int.ofNat 293647,
    Int.negSucc 2321981, Int.ofNat 2213206, Int.negSucc 1410205, Int.ofNat 708997, Int.negSucc 298404, Int.ofNat 108267, Int.negSucc 34445, Int.ofNat 9715
]
]

private def st_HH_bxc3_p6 : List (List Int) := [
  [
    Int.negSucc 18922253224594, Int.ofNat 34034233846912, Int.negSucc 23754171408891, Int.ofNat 10098118529484, Int.ofNat 2884371774642, Int.negSucc 11528599758304, Int.ofNat 13800942835966, Int.negSucc 9955739867855,
    Int.ofNat 2292701544999, Int.ofNat 5900781434788, Int.negSucc 11733184809256, Int.ofNat 13763172219700, Int.negSucc 12269872121266, Int.ofNat 8726456506792, Int.negSucc 4877438959420, Int.ofNat 1949351269640,
    Int.negSucc 340324566570, Int.negSucc 208225634601, Int.ofNat 207153327136, Int.negSucc 74467092184, Int.ofNat 362540469, Int.ofNat 3034190263, Int.ofNat 13929903096, Int.negSucc 17796940529,
    Int.ofNat 8170901595, Int.ofNat 2730627956, Int.negSucc 8240925758, Int.ofNat 9744892885, Int.negSucc 9937299888, Int.ofNat 8415105356, Int.negSucc 3834867330, Int.negSucc 3110148088,
    Int.ofNat 8878264055, Int.negSucc 9926302203, Int.ofNat 5745577018, Int.ofNat 1016870204, Int.negSucc 6159414772, Int.ofNat 6954604626, Int.negSucc 3698518156, Int.negSucc 1064787808,
    Int.ofNat 4120039807, Int.negSucc 3892277020, Int.ofNat 1310380764, Int.ofNat 1476285109, Int.negSucc 2543331718, Int.ofNat 1522243838, Int.ofNat 231574782, Int.negSucc 1253222755,
    Int.ofNat 1103309610, Int.negSucc 164051728, Int.negSucc 648890956, Int.ofNat 610090813, Int.negSucc 82332234, Int.negSucc 248820782, Int.ofNat 267792486, Int.negSucc 99454055,
    Int.negSucc 113545630, Int.ofNat 163495038, Int.negSucc 24248161, Int.negSucc 93296765, Int.ofNat 60600334, Int.ofNat 26776656, Int.negSucc 47950570, Int.ofNat 9564393,
    Int.ofNat 20487040, Int.negSucc 16694101, Int.ofNat 206110, Int.ofNat 7476496, Int.negSucc 4871405, Int.ofNat 34642, Int.ofNat 2073688, Int.negSucc 1631911,
    Int.ofNat 509511, Int.ofNat 193136, Int.negSucc 369003, Int.ofNat 285016, Int.negSucc 158321, Int.ofNat 71014, Int.negSucc 26955, Int.ofNat 8874
],
  [
    Int.ofNat 18450284612623, Int.negSucc 33336491268808, Int.ofNat 24027055281870, Int.negSucc 12497921484412, Int.ofNat 2853688299977, Int.ofNat 1965381788198, Int.negSucc 1287122283708, Int.negSucc 3295703537325,
    Int.ofNat 8926625730294, Int.negSucc 12901144687601, Int.ofNat 13774423585734, Int.negSucc 11692711303557, Int.ofNat 7940206946421, Int.negSucc 4088140310806, Int.ofNat 1249959455184, Int.ofNat 228762060214,
    Int.negSucc 626833629895, Int.ofNat 472963929844, Int.negSucc 208654956941, Int.ofNat 44071726635, Int.ofNat 4608815330, Int.ofNat 22073859, Int.negSucc 6240610511, Int.ofNat 444304927,
    Int.ofNat 8690758219, Int.negSucc 12669919665, Int.ofNat 10713590732, Int.negSucc 6373584932, Int.ofNat 1741036720, Int.ofNat 2897144201, Int.negSucc 6967788728, Int.ofNat 8907389225,
    Int.negSucc 6995549887, Int.ofNat 1809732158, Int.ofNat 3987764533, Int.negSucc 7232346492, Int.ofNat 6126486404, Int.negSucc 1854394148, Int.negSucc 2759456479, Int.ofNat 4964995319,
    Int.negSucc 3658189749, Int.ofNat 402224915, Int.ofNat 2344872351, Int.negSucc 2953585277, Int.ofNat 1340610500, Int.ofNat 760821632, Int.negSucc 1648295664, Int.ofNat 1143778681,
    Int.ofNat 55430198, Int.negSucc 911118331, Int.ofNat 691110247, Int.ofNat 58881140, Int.negSucc 393698134, Int.ofNat 275466009, Int.negSucc 40600829, Int.negSucc 159523547,
    Int.ofNat 182993090, Int.negSucc 7665367, Int.negSucc 134306605, Int.ofNat 78308749, Int.ofNat 51004100, Int.negSucc 77178559, Int.ofNat 9303171, Int.ofNat 40612650,
    Int.negSucc 28640536, Int.negSucc 4969202, Int.ofNat 18282897, Int.negSucc 9498671, Int.negSucc 2836198, Int.ofNat 7320596, Int.negSucc 4972197, Int.ofNat 1077529,
    Int.ofNat 1229041, Int.negSucc 1709991, Int.ofNat 1286914, Int.negSucc 727788, Int.ofNat 337812, Int.negSucc 133827, Int.ofNat 46233, Int.negSucc 14114
],
  [
    Int.negSucc 4298875170904, Int.ofNat 7827893233769, Int.negSucc 6018208776101, Int.ofNat 4343619276381, Int.negSucc 3893651158799, Int.ofNat 4975882623185, Int.negSucc 6924238826916, Int.ofNat 8512100987044,
    Int.negSucc 8678258984437, Int.ofNat 7105442481515, Int.negSucc 4324502564310, Int.ofNat 1346719796672, Int.ofNat 898057274218, Int.negSucc 1970820765957, Int.ofNat 1994238603684, Int.negSucc 1429570436136,
    Int.ofNat 761093822032, Int.negSucc 280513080002, Int.ofNat 48956433136, Int.ofNat 13000840341, Int.negSucc 9693183574, Int.ofNat 2714754067, Int.negSucc 5932678778, Int.ofNat 10870839198,
    Int.negSucc 10562487919, Int.ofNat 5621119977, Int.ofNat 77016316, Int.negSucc 4191124337, Int.ofNat 6724614202, Int.negSucc 7575645346, Int.ofNat 6331509739, Int.negSucc 2718739224,
    Int.negSucc 2116487839, Int.ofNat 5748264185, Int.negSucc 6428439655, Int.ofNat 3805197583, Int.ofNat 423856625, Int.negSucc 3710843862, Int.ofNat 4480619258, Int.negSucc 2532489575,
    Int.negSucc 527670184, Int.ofNat 2559121864, Int.negSucc 2610585874, Int.ofNat 940723747, Int.ofNat 997226435, Int.negSucc 1673664896, Int.ofNat 1022648617, Int.ofNat 129026783,
    Int.negSucc 938473163, Int.ofNat 758946261, Int.ofNat 28736024, Int.negSucc 423875998, Int.ofNat 315932766, Int.negSucc 85313269, Int.negSucc 136110972, Int.ofNat 228543197,
    Int.negSucc 76937778, Int.negSucc 133044442, Int.ofNat 138300687, Int.ofNat 15076526, Int.negSucc 99464461, Int.ofNat 46045498, Int.ofNat 32748100, Int.negSucc 45495884,
    Int.ofNat 10172074, Int.ofNat 17277958, Int.negSucc 16645419, Int.ofNat 2973118, Int.ofNat 6172797, Int.negSucc 6652607, Int.ofNat 2996131, Int.ofNat 213370,
    Int.negSucc 1506333, Int.ofNat 1445034, Int.negSucc 932488, Int.ofNat 476601, Int.negSucc 204580, Int.ofNat 75930, Int.negSucc 24785, Int.ofNat 7193
],
  [
    Int.negSucc 6888224449154, Int.ofNat 12485639413904, Int.negSucc 8930889458874, Int.ofNat 4013538557088, Int.ofNat 963914989881, Int.negSucc 4639651712149, Int.ofNat 6038738373613, Int.negSucc 4948244940901,
    Int.ofNat 2015051173632, Int.ofNat 1527903937612, Int.negSucc 4393817352408, Int.ofNat 5764306763925, Int.negSucc 5540199128614, Int.ofNat 4226690948173, Int.negSucc 2571012007936, Int.ofNat 1183558491488,
    Int.negSucc 336054228556, Int.negSucc 16820728919, Int.ofNat 76875262123, Int.negSucc 38553367654, Int.ofNat 6231994933, Int.negSucc 519376609, Int.ofNat 5007347847, Int.negSucc 5041922004,
    Int.negSucc 359321370, Int.ofNat 5873176870, Int.negSucc 7833784257, Int.ofNat 6802407278, Int.negSucc 4462206599, Int.ofNat 1561060906, Int.ofNat 1627379137, Int.negSucc 4588398182,
    Int.ofNat 5802298865, Int.negSucc 4426136458, Int.ofNat 1034067758, Int.ofNat 2639403792, Int.negSucc 4409063565, Int.ofNat 3599476692, Int.negSucc 989667993, Int.negSucc 1745873846,
    Int.ofNat 2820610812, Int.negSucc 2007217943, Int.ofNat 195784740, Int.ofNat 1369514825, Int.negSucc 1566728281, Int.ofNat 647771731, Int.ofNat 358838576, Int.negSucc 881834507,
    Int.ofNat 608187980, Int.ofNat 112590530, Int.negSucc 412203720, Int.ofNat 243417872, Int.negSucc 48102190, Int.negSucc 92921474, Int.ofNat 182542077, Int.negSucc 94124261,
    Int.negSucc 92519666, Int.ofNat 133135562, Int.negSucc 9080524, Int.negSucc 83723046, Int.ofNat 51461480, Int.ofNat 20074224, Int.negSucc 39607764, Int.ofNat 12959661,
    Int.ofNat 11332321, Int.negSucc 12848728, Int.ofNat 3038881, Int.ofNat 3601606, Int.negSucc 3860980, Int.ofNat 1436554, Int.ofNat 373790, Int.negSucc 849735,
    Int.ofNat 610511, Int.negSucc 275166, Int.ofNat 75299, Int.negSucc 986, Int.negSucc 12752, Int.ofNat 9003, Int.negSucc 4202, Int.ofNat 1559
],
  [
    Int.ofNat 8369735862751, Int.negSucc 15250285568759, Int.ofNat 11303145729971, Int.negSucc 6253308667350, Int.ofNat 1755882209842, Int.ofNat 873832471941, Int.negSucc 1137603506064, Int.negSucc 531669862256,
    Int.ofNat 3050021781241, Int.negSucc 5207517031537, Int.ofNat 6176182257828, Int.negSucc 5772102808315, Int.ofNat 4385425367259, Int.negSucc 2674193371106, Int.ofNat 1216491827670, Int.negSucc 299270149539,
    Int.negSucc 94176175043, Int.ofNat 154329109645, Int.negSucc 87961822120, Int.ofNat 22849907924, Int.ofNat 3831118595, Int.negSucc 5296561736, Int.ofNat 2547891698, Int.negSucc 3695533752,
    Int.ofNat 6417465937, Int.negSucc 6752569828, Int.ofNat 4088676510, Int.negSucc 450552577, Int.negSucc 2592173003, Int.ofNat 4318833254, Int.negSucc 4818221472, Int.ofNat 3949851198,
    Int.negSucc 1661050242, Int.negSucc 1207073685, Int.ofNat 3509024790, Int.negSucc 3941515046, Int.ofNat 2325175511, Int.ofNat 230995517, Int.negSucc 2332013622, Int.ofNat 2704556013,
    Int.negSucc 1406712808, Int.negSucc 394685194, Int.ofNat 1599203100, Int.negSucc 1457761672, Int.ofNat 339489028, Int.ofNat 630463447, Int.negSucc 908051483, Int.ofNat 488402349,
    Int.ofNat 227391790, Int.negSucc 500256002, Int.ofNat 242157585, Int.ofNat 26300005, Int.negSucc 142148972, Int.ofNat 173940034, Int.negSucc 68690300, Int.negSucc 109786013,
    Int.ofNat 139291164, Int.ofNat 342169, Int.negSucc 100221396, Int.ofNat 55288317, Int.ofNat 31245716, Int.negSucc 48777859, Int.ofNat 10015061, Int.ofNat 19166280,
    Int.negSucc 15314520, Int.negSucc 656103, Int.ofNat 7737624, Int.negSucc 4551277, Int.negSucc 671629, Int.ofNat 2777717, Int.negSucc 2019199, Int.ofNat 532085,
    Int.ofNat 385594, Int.negSucc 603226, Int.ofNat 464818, Int.negSucc 265061, Int.ofNat 123425, Int.negSucc 48947, Int.ofNat 16910, Int.negSucc 5160
],
  [
    Int.negSucc 3846794725021, Int.ofNat 7059214701620, Int.negSucc 5442457269923, Int.ofNat 3552198922535, Int.negSucc 2155221457748, Int.ofNat 1700220998408, Int.negSucc 2132413773859, Int.ofNat 2981014504991,
    Int.negSucc 3645961659085, Int.ofNat 3708616279553, Int.negSucc 3101150964327, Int.ofNat 2070967913929, Int.negSucc 997767561888, Int.ofNat 189913166420, Int.ofNat 231697129802, Int.negSucc 325789577521,
    Int.ofNat 241455568786, Int.negSucc 118406848218, Int.ofNat 32841423324, Int.ofNat 2779911915, Int.negSucc 8287063812, Int.ofNat 5274116369, Int.negSucc 3581197764, Int.ofNat 3234835551,
    Int.negSucc 2070537171, Int.negSucc 477745754, Int.ofNat 3004760066, Int.negSucc 4350641843, Int.ofNat 4224887598, Int.negSucc 2916051067, Int.ofNat 1009682682, Int.ofNat 1152637566,
    Int.negSucc 2825089420, Int.ofNat 3373426749, Int.negSucc 2527693794, Int.ofNat 546068401, Int.ofNat 1444036037, Int.negSucc 2497720769, Int.ofNat 2139326017, Int.negSucc 631645188,
    Int.negSucc 894987517, Int.ofNat 1620999668, Int.negSucc 1260696722, Int.ofNat 145088424, Int.ofNat 738110493, Int.negSucc 880636241, Int.ofNat 454532977, Int.ofNat 210634324,
    Int.negSucc 519582025, Int.ofNat 280551283, Int.ofNat 28197348, Int.negSucc 176170481, Int.ofNat 200805268, Int.negSucc 81158881, Int.negSucc 117452147, Int.ofNat 169137556,
    Int.negSucc 21420674, Int.negSucc 112966166, Int.ofNat 83149154, Int.ofNat 23205876, Int.negSucc 63349692, Int.ofNat 23923017, Int.ofNat 19737739, Int.negSucc 23669939,
    Int.ofNat 4132617, Int.ofNat 9222018, Int.negSucc 8091335, Int.ofNat 1074814, Int.ofNat 3270805, Int.negSucc 3313168, Int.ofNat 1435132, Int.ofNat 146478,
    Int.negSucc 767253, Int.ofNat 726117, Int.negSucc 468022, Int.ofNat 240065, Int.negSucc 103705, Int.ofNat 38812, Int.negSucc 12794, Int.ofNat 3754
],
  [
    Int.negSucc 685707393642, Int.ofNat 1224892043087, Int.negSucc 777675691164, Int.ofNat 43833187999, Int.ofNat 868491227694, Int.negSucc 1726463547982, Int.ofNat 2238024668935, Int.negSucc 2188975452035,
    Int.ofNat 1567720163744, Int.negSucc 589353740996, Int.negSucc 401531054328, Int.ofNat 1093847287091, Int.negSucc 1341192536438, Int.ofNat 1194361665919, Int.negSucc 832482820466, Int.ofNat 450925193733,
    Int.negSucc 174195332634, Int.ofNat 31648808203, Int.ofNat 12601058209, Int.negSucc 11864407766, Int.ofNat 2999649431, Int.ofNat 797825638, Int.negSucc 975881709, Int.ofNat 1303811472,
    Int.negSucc 2721564363, Int.ofNat 3879838243, Int.negSucc 3601285569, Int.ofNat 2149522624, Int.negSucc 224320787, Int.negSucc 1392271918, Int.ofNat 2462168156, Int.negSucc 2799782420,
    Int.ofNat 2188680460, Int.negSucc 848600726, Int.negSucc 835786173, Int.ofNat 2016699672, Int.negSucc 2116181810, Int.ofNat 1220409709, Int.ofNat 214538297, Int.negSucc 1261404261,
    Int.ofNat 1404899463, Int.negSucc 776596426, Int.negSucc 208586486, Int.ofNat 814371572, Int.negSucc 725931391, Int.ofNat 251229948, Int.ofNat 275450512, Int.negSucc 478422551,
    Int.ofNat 243567402, Int.ofNat 58180262, Int.negSucc 189761842, Int.ofNat 188126776, Int.negSucc 69959253, Int.negSucc 110814731, Int.ofNat 166728845, Int.negSucc 34206429,
    Int.negSucc 104975866, Int.ofNat 92576567, Int.ofNat 10003744, Int.negSucc 62079830, Int.ofNat 32428249, Int.ofNat 13004840, Int.negSucc 24064856, Int.ofNat 8328227,
    Int.ofNat 6234888, Int.negSucc 7968639, Int.ofNat 2546355, Int.ofNat 1889737, Int.negSucc 2732856, Int.ofNat 1505543, Int.negSucc 174019, Int.negSucc 469266,
    Int.ofNat 538175, Int.negSucc 374986, Int.ofNat 202150, Int.negSucc 90789, Int.ofNat 35158, Int.negSucc 11968, Int.ofNat 3625, Int.negSucc 985
],
  [
    Int.ofNat 2452752458271, Int.negSucc 4470487237789, Int.ofNat 3303009997624, Int.negSucc 1769439268603, Int.ofNat 339820508071, Int.ofNat 576383531290, Int.negSucc 774213022629, Int.ofNat 317956555342,
    Int.ofNat 503709281530, Int.negSucc 1312907670952, Int.ofNat 1803438846970, Int.negSucc 1851144273870, Int.ofNat 1526940737954, Int.negSucc 1021780242414, Int.ofNat 535583055437, Int.negSucc 193034306090,
    Int.ofNat 19009890554, Int.ofNat 31561162376, Int.negSucc 23976805674, Int.ofNat 5944353194, Int.ofNat 3312626261, Int.negSucc 4164967634, Int.ofNat 2617072806, Int.negSucc 1853411112,
    Int.ofNat 1726345786, Int.negSucc 1019624988, Int.negSucc 361331100, Int.ofNat 1737167610, Int.negSucc 2436800778, Int.ofNat 2250934832, Int.negSucc 1489298578, Int.ofNat 359406734,
    Int.ofNat 784612484, Int.negSucc 1624346039, Int.ofNat 1862060335, Int.negSucc 1272647419, Int.ofNat 181572806, Int.ofNat 911923336, Int.negSucc 1451008484, Int.ofNat 1125026203,
    Int.negSucc 281737597, Int.negSucc 573914318, Int.ofNat 955469484, Int.negSucc 651566184, Int.ofNat 51333761, Int.ofNat 406791379, Int.negSucc 516625206, Int.ofNat 225546315,
    Int.ofNat 130722934, Int.negSucc 239149993, Int.ofNat 172097055, Int.negSucc 19810545, Int.negSucc 135453857, Int.ofNat 157840950, Int.negSucc 18349558, Int.negSucc 113810380,
    Int.ofNat 94302892, Int.ofNat 14118062, Int.negSucc 67974982, Int.ofNat 34281153, Int.ofNat 15625535, Int.negSucc 26562920, Int.ofNat 8045553, Int.ofNat 7681693,
    Int.negSucc 8331801, Int.ofNat 1764130, Int.ofNat 2562264, Int.negSucc 2598772, Int.ofNat 864844, Int.ofNat 379813, Int.negSucc 652544, Int.ofNat 421062,
    Int.negSucc 148722, Int.ofNat 2602, Int.ofNat 37519, Int.negSucc 31717, Int.ofNat 17575, Int.negSucc 7706, Int.ofNat 2844, Int.negSucc 909
]
]

private def st_HH_bxc3_p7 : List (List Int) := [
  [
    Int.negSucc 1478883174761, Int.ofNat 2718182374840, Int.negSucc 2092775271623, Int.ofNat 1318528816505, Int.negSucc 669518238666, Int.ofNat 338180794176, Int.negSucc 362378291441, Int.ofNat 628391927198,
    Int.negSucc 942575039702, Int.ofNat 1128594641404, Int.negSucc 1101302046356, Int.ofNat 884472322091, Int.negSucc 575215774682, Int.ofNat 282843114083, Int.negSucc 78775527512, Int.negSucc 21400660914,
    Int.ofNat 44212845944, Int.negSucc 30178914118, Int.ofNat 10767940732, Int.ofNat 364949278, Int.negSucc 2944215715, Int.ofNat 1773292063, Int.negSucc 321241779, Int.negSucc 457933700,
    Int.ofNat 983746335, Int.negSucc 1547992507, Int.ofNat 1874319089, Int.negSucc 1738872735, Int.ofNat 1033130883, Int.negSucc 89048643, Int.negSucc 792215492, Int.ofNat 1367122466,
    Int.negSucc 1433369736, Int.ofNat 1058129114, Int.negSucc 291771025, Int.negSucc 531795702, Int.ofNat 1046436744, Int.negSucc 1078355483, Int.ofNat 556131091, Int.ofNat 159530590,
    Int.negSucc 672782287, Int.ofNat 769047421, Int.negSucc 382374645, Int.negSucc 140352922, Int.ofNat 441398967, Int.negSucc 432285870, Int.ofNat 130475379, Int.ofNat 187788322,
    Int.negSucc 264613313, Int.ofNat 155964611, Int.ofNat 22196500, Int.negSucc 158593700, Int.ofNat 151401769, Int.negSucc 4542534, Int.negSucc 123022105, Int.ofNat 100232411,
    Int.ofNat 14374081, Int.negSucc 76213417, Int.ofNat 42222055, Int.ofNat 16222756, Int.negSucc 32916837, Int.ofNat 11938684, Int.ofNat 9106076, Int.negSucc 11546523,
    Int.ofNat 3056983, Int.ofNat 3451597, Int.negSucc 3903341, Int.ofNat 1350326, Int.ofNat 679311, Int.negSucc 1152690, Int.ofNat 721832, Int.negSucc 196959,
    Int.negSucc 84261, Int.ofNat 146043, Int.negSucc 110510, Int.ofNat 61267, Int.negSucc 27736, Int.ofNat 10715, Int.negSucc 3614, Int.ofNat 1079
],
  [
    Int.ofNat 290097398446, Int.negSucc 567490239282, Int.ofNat 535851022398, Int.negSucc 500510099465, Int.ofNat 475581886654, Int.negSucc 464734711142, Int.ofNat 458428633475, Int.negSucc 439398407237,
    Int.ofNat 393170316250, Int.negSucc 316933090244, Int.ofNat 221851698994, Int.negSucc 127422330674, Int.ofNat 52160295384, Int.negSucc 5594147235, Int.negSucc 13730426920, Int.ofNat 14998655533,
    Int.negSucc 8880099765, Int.ofNat 2957408781, Int.negSucc 60763308, Int.negSucc 273241452, Int.negSucc 409360732, Int.ofNat 1009986311, Int.negSucc 1281512636, Int.ofNat 1274488700,
    Int.negSucc 1127700898, Int.ofNat 771287254, Int.negSucc 235891329, Int.negSucc 377292441, Int.ofNat 899669011, Int.negSucc 1123684062, Int.ofNat 1032217311, Int.negSucc 611767769,
    Int.ofNat 23477084, Int.ofNat 536027800, Int.negSucc 893950961, Int.ofNat 857963837, Int.negSucc 484230629, Int.negSucc 74610689, Int.ofNat 564237261, Int.negSucc 703285101,
    Int.ofNat 488545502, Int.negSucc 47249912, Int.negSucc 368143249, Int.ofNat 481813253, Int.negSucc 306719575, Int.negSucc 132355, Int.ofNat 261176724, Int.negSucc 277026183,
    Int.ofNat 104046644, Int.ofNat 67920345, Int.negSucc 162608197, Int.ofNat 123340503, Int.ofNat 16411256, Int.negSucc 121780634, Int.ofNat 92272912, Int.ofNat 16739926,
    Int.negSucc 76213417, Int.ofNat 44099339, Int.ofNat 14868025, Int.negSucc 34512439, Int.ofNat 14510171, Int.ofNat 8390822, Int.negSucc 12737339, Int.ofNat 4359868,
    Int.ofNat 3157093, Int.negSucc 4366186, Int.ofNat 1854101, Int.ofNat 495447, Int.negSucc 1225048, Int.ofNat 859026, Int.negSucc 286195, Int.negSucc 56700,
    Int.ofNat 152232, Int.negSucc 124871, Int.ofNat 72394, Int.negSucc 33867, Int.ofNat 13442, Int.negSucc 4643, Int.ofNat 1416, Int.negSucc 385
],
  [
    Int.negSucc 96711080602, Int.ofNat 191081557811, Int.negSucc 184330835152, Int.ofNat 173908334496, Int.negSucc 160204304230, Int.ofNat 143118087697, Int.negSucc 122151651003, Int.ofNat 97459152695,
    Int.negSucc 70434249903, Int.ofNat 43970724893, Int.negSucc 21430362813, Int.ofNat 5446142100, Int.ofNat 3263813298, Int.negSucc 5939687595, Int.ofNat 5041871764, Int.negSucc 3041422165,
    Int.ofNat 1484110600, Int.negSucc 863574893, Int.ofNat 855561059, Int.negSucc 1042439369, Int.ofNat 1072088692, Int.negSucc 925367221, Int.ofNat 618047090, Int.negSucc 233217466,
    Int.negSucc 175759047, Int.ofNat 571615067, Int.negSucc 825531559, Int.ofNat 911800247, Int.negSucc 744820789, Int.ofNat 398061968, Int.ofNat 41583532, Int.negSucc 460198022,
    Int.ofNat 685070539, Int.negSucc 690318812, Int.ofNat 430906197, Int.negSucc 26025871, Int.negSucc 340238928, Int.ofNat 550460882, Int.negSucc 467316698, Int.ofNat 180727927,
    Int.ofNat 146834816, Int.negSucc 372101042, Int.ofNat 341734009, Int.negSucc 130391137, Int.negSucc 101656307, Int.ofNat 249244128, Int.negSucc 199403459, Int.ofNat 28046834,
    Int.ofNat 107755011, Int.negSucc 154225714, Int.ofNat 85375480, Int.ofNat 41486865, Int.negSucc 117288709, Int.ofNat 77044529, Int.ofNat 23194042, Int.negSucc 74380694,
    Int.ofNat 42222055, Int.ofNat 14868025, Int.negSucc 35034347, Int.ofNat 15877032, Int.ofNat 7841262, Int.negSucc 13522104, Int.ofNat 5400199, Int.ofNat 2834153,
    Int.negSucc 4714659, Int.ofNat 2308974, Int.ofNat 295342, Int.negSucc 1269249, Int.ofNat 984076, Int.negSucc 377116, Int.negSucc 23830, Int.ofNat 155018,
    Int.negSucc 138229, Int.ofNat 83703, Int.negSucc 40412, Int.ofNat 16464, Int.negSucc 5818, Int.ofNat 1812, Int.negSucc 502, Int.ofNat 124
],
  [
    Int.ofNat 20421659930, Int.negSucc 40043570114, Int.ofNat 37687227771, Int.negSucc 33943458479, Int.ofNat 29027937121, Int.negSucc 23262784980, Int.ofNat 17038722179, Int.negSucc 10909767448,
    Int.ofNat 5461458731, Int.negSucc 1268314944, Int.negSucc 1389101308, Int.ofNat 2526441399, Int.negSucc 2554376122, Int.ofNat 1982652265, Int.negSucc 1329702289, Int.ofNat 843528574,
    Int.negSucc 592546860, Int.ofNat 464175451, Int.negSucc 349805054, Int.ofNat 192242076, Int.ofNat 17090993, Int.negSucc 218273138, Int.ofNat 400531673, Int.negSucc 500729602,
    Int.ofNat 524382033, Int.negSucc 436912840, Int.ofNat 253114191, Int.negSucc 14052904, Int.negSucc 241301342, Int.ofNat 413498633, Int.negSucc 476998727, Int.ofNat 385459342,
    Int.negSucc 169376097, Int.negSucc 89923520, Int.ofNat 322616042, Int.negSucc 408514496, Int.ofNat 329437172, Int.negSucc 118208850, Int.negSucc 144974956, Int.ofNat 304564097,
    Int.negSucc 308137220, Int.ofNat 159152064, Int.ofNat 69209206, Int.negSucc 216772661, Int.ofNat 224377898, Int.negSucc 113867949, Int.negSucc 60748467, Int.ofNat 156215390,
    Int.negSucc 129417295, Int.ofNat 41430288, Int.ofNat 64418395, Int.negSucc 107140339, Int.ofNat 56071728, Int.ofNat 31955206, Int.negSucc 70368994, Int.ofNat 36805831,
    Int.ofNat 16222756, Int.negSucc 34512439, Int.ofNat 15877032, Int.ofNat 7636464, Int.negSucc 13908995, Int.ofNat 6069811, Int.ofNat 2563676, Int.negSucc 4952223,
    Int.ofNat 2681149, Int.ofNat 104276, Int.negSucc 1290398, Int.ofNat 1091664, Int.negSucc 464111, Int.ofNat 11800, Int.ofNat 154716, Int.negSucc 150152,
    Int.ofNat 94784, Int.negSucc 47153, Int.ofNat 19692, Int.negSucc 7114, Int.ofNat 2261, Int.negSucc 639, Int.ofNat 161, Int.negSucc 36
],
  [
    Int.negSucc 2293896769, Int.ofNat 4408854329, Int.negSucc 3919244525, Int.ofNat 3148782346, Int.negSucc 2212907898, Int.ofNat 1197095039, Int.negSucc 249436424, Int.negSucc 537521887,
    Int.ofNat 1055801868, Int.negSucc 1291231800, Int.ofNat 1257837655, Int.negSucc 1048603573, Int.ofNat 758564542, Int.negSucc 473008899, Int.ofNat 241107276, Int.negSucc 53259067,
    Int.negSucc 90957301, Int.ofNat 231956878, Int.negSucc 342739609, Int.ofNat 438373239, Int.negSucc 472662212, Int.ofNat 454395533, Int.negSucc 365727853, Int.ofNat 217857438,
    Int.negSucc 39001306, Int.negSucc 159465759, Int.ofNat 310993884, Int.negSucc 407047909, Int.ofNat 395341689, Int.negSucc 287503485, Int.ofNat 109077100, Int.ofNat 105156125,
    Int.negSucc 264071962, Int.ofNat 341749016, Int.negSucc 289879053, Int.ofNat 132216375, Int.ofNat 55356412, Int.negSucc 219051936, Int.ofNat 262466335, Int.negSucc 185179511,
    Int.ofNat 35892367, Int.ofNat 125205990, Int.negSucc 190590796, Int.ofNat 145157779, Int.negSucc 34673493, Int.negSucc 90470153, Int.ofNat 134307574, Int.negSucc 84347942,
    Int.negSucc 1973433, Int.ofNat 79168280, Int.negSucc 89937860, Int.ofNat 31830917, Int.ofNat 40531236, Int.negSucc 63710237, Int.ofNat 28493799, Int.ofNat 18508638,
    Int.negSucc 32916837, Int.ofNat 14510171, Int.ofNat 7841262, Int.negSucc 13908995, Int.ofNat 6300720, Int.ofNat 2410478, Int.negSucc 5088512, Int.ofNat 2944168,
    Int.negSucc 53197, Int.negSucc 1295968, Int.ofNat 1178007, Int.negSucc 541623, Int.ofNat 47135, Int.ofNat 152026, Int.negSucc 160334, Int.ofNat 105216,
    Int.negSucc 53827, Int.ofNat 23012, Int.negSucc 8489, Int.ofNat 2751, Int.negSucc 791, Int.ofNat 203, Int.negSucc 47, Int.ofNat 9
],
  [
    Int.negSucc 15305690, Int.ofNat 54130280, Int.negSucc 106480207, Int.ofNat 189724602, Int.negSucc 271681793, Int.ofNat 347817512, Int.negSucc 384538432, Int.ofNat 387217109,
    Int.negSucc 336402921, Int.ofNat 258590972, Int.negSucc 151069989, Int.ofNat 50627084, Int.ofNat 46053723, Int.negSucc 114626458, Int.ofNat 168441867, Int.negSucc 198260789,
    Int.ofNat 212609819, Int.negSucc 208114854, Int.ofNat 179418538, Int.negSucc 134110671, Int.ofNat 62080681, Int.ofNat 12527019, Int.negSucc 95782826, Int.ofNat 157263259,
    Int.negSucc 195169964, Int.ofNat 193153018, Int.negSucc 145261671, Int.ofNat 68414114, Int.ofNat 35492251, Int.negSucc 122695161, Int.ofNat 180360340, Int.negSucc 181520890,
    Int.ofNat 119261123, Int.negSucc 23312386, Int.negSucc 88867802, Int.ofNat 160192017, Int.negSucc 165569671, Int.ofNat 106854526, Int.ofNat 5843407, Int.negSucc 103383582,
    Int.ofNat 147862903, Int.negSucc 121991963, Int.ofNat 26802372, Int.ofNat 67643826, Int.negSucc 114763349, Int.ofNat 102779989, Int.negSucc 24012443, Int.negSucc 53278314,
    Int.ofNat 81651310, Int.negSucc 66281255, Int.ofNat 7613559, Int.ofNat 46352716, Int.negSucc 54168065, Int.ofNat 18327918, Int.ofNat 20985311, Int.negSucc 30187590,
    Int.ofNat 11938684, Int.ofNat 8390822, Int.negSucc 13522104, Int.ofNat 6069811, Int.ofNat 2410478, Int.negSucc 5132711, Int.ofNat 3080149, Int.negSucc 156686,
    Int.negSucc 1293979, Int.ofNat 1240774, Int.negSucc 604630, Int.ofNat 78943, Int.ofNat 147932, Int.negSucc 168608, Int.ofNat 114592, Int.negSucc 60147,
    Int.ofNat 26282, Int.negSucc 9889, Int.ofNat 3264, Int.negSucc 956, Int.ofNat 250, Int.negSucc 58, Int.ofNat 12, Int.negSucc 2
],
  [
    Int.negSucc 47547902, Int.ofNat 98285099, Int.negSucc 96168623, Int.ofNat 101900465, Int.negSucc 105249395, Int.ofNat 118369796, Int.negSucc 130808545, Int.ofNat 150439167,
    Int.negSucc 166125401, Int.ofNat 180352419, Int.negSucc 184585067, Int.ofNat 177835649, Int.negSucc 159133016, Int.ofNat 125139687, Int.negSucc 83912810, Int.ofNat 28401491,
    Int.ofNat 25959063, Int.negSucc 88829547, Int.ofNat 139524290, Int.negSucc 185737390, Int.ofNat 207666690, Int.negSucc 208180566, Int.ofNat 179702998, Int.negSucc 121286526,
    Int.ofNat 46754598, Int.ofNat 44563863, Int.negSucc 121031151, Int.ofNat 179957495, Int.negSucc 194793585, Int.ofNat 163671191, Int.negSucc 94265716, Int.negSucc 6146363,
    Int.ofNat 95197883, Int.negSucc 158437694, Int.ofNat 165047842, Int.negSucc 112212379, Int.ofNat 26903092, Int.ofNat 70635407, Int.negSucc 127694980, Int.ofNat 126820857,
    Int.negSucc 73729238, Int.negSucc 14024026, Int.ofNat 80561484, Int.negSucc 98090441, Int.ofNat 66125617, Int.ofNat 3277286, Int.negSucc 57646158, Int.ofNat 67847965,
    Int.negSucc 39015357, Int.negSucc 13001164, Int.ofNat 47475584, Int.negSucc 42064751, Int.ofNat 7655992, Int.ofNat 22787045, Int.negSucc 26310756, Int.ofNat 8475106,
    Int.ofNat 9106076, Int.negSucc 12737339, Int.ofNat 5400199, Int.ofNat 2563676, Int.negSucc 5088512, Int.ofNat 3080149, Int.negSucc 192745, Int.negSucc 1291099,
    Int.ofNat 1278756, Int.negSucc 649041, Int.ofNat 104194, Int.ofNat 143545, Int.negSucc 174932, Int.ofNat 122552, Int.negSucc 65818, Int.ofNat 29343,
    Int.negSucc 11248, Int.ofNat 3779, Int.negSucc 1125, Int.ofNat 299, Int.negSucc 71, Int.ofNat 15, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.ofNat 38629301, Int.negSucc 79992872, Int.ofNat 76924444, Int.negSucc 79256634, Int.ofNat 75355849, Int.negSucc 76373843, Int.ofNat 70056788, Int.negSucc 67425166,
    Int.ofNat 56034691, Int.negSucc 46795357, Int.ofNat 28477850, Int.negSucc 11565770, Int.negSucc 12104243, Int.ofNat 33857496, Int.negSucc 57091282, Int.ofNat 77077302,
    Int.negSucc 91120172, Int.ofNat 100266733, Int.negSucc 96023883, Int.ofNat 86090766, Int.negSucc 59880956, Int.ofNat 30435688, Int.ofNat 8492378, Int.negSucc 43701566,
    Int.ofNat 72016079, Int.negSucc 88368554, Int.ofNat 82124866, Int.negSucc 62543063, Int.ofNat 22189956, Int.ofNat 19743782, Int.negSucc 57349411, Int.ofNat 79088905,
    Int.negSucc 70903749, Int.ofNat 44450938, Int.ofNat 2304740, Int.negSucc 45658036, Int.ofNat 67811654, Int.negSucc 66828034, Int.ofNat 30758987, Int.ofNat 13952216,
    Int.negSucc 49283380, Int.ofNat 63926191, Int.negSucc 39203044, Int.negSucc 1330146, Int.ofNat 35982012, Int.negSucc 56251607, Int.ofNat 37163174, Int.negSucc 1065183,
    Int.negSucc 26988956, Int.ofNat 43156263, Int.negSucc 28425288, Int.negSucc 2055415, Int.ofNat 23155231, Int.negSucc 21406769, Int.ofNat 4553084, Int.ofNat 9736839,
    Int.negSucc 11546523, Int.ofNat 4359868, Int.ofNat 2834153, Int.negSucc 4952223, Int.ofNat 2944168, Int.negSucc 156686, Int.negSucc 1291099, Int.ofNat 1291458,
    Int.negSucc 671985, Int.ofNat 120422, Int.ofNat 139920, Int.negSucc 179353, Int.ofNat 128792, Int.negSucc 70563, Int.ofNat 32036, Int.negSucc 12494,
    Int.ofNat 4268, Int.negSucc 1292, Int.ofNat 349, Int.negSucc 84, Int.ofNat 18, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_bxc3_p8 : List (List Int) := [
  [
    Int.ofNat 43836553, Int.negSucc 88915265, Int.ofNat 88979826, Int.negSucc 91317878, Int.ofNat 92449558, Int.negSucc 95188207, Int.ofNat 96637900, Int.negSucc 98452886,
    Int.ofNat 98759311, Int.negSucc 97476841, Int.ofNat 94298685, Int.negSucc 87012393, Int.ofNat 77560222, Int.negSucc 61689136, Int.ofNat 44166872, Int.negSucc 19499810,
    Int.negSucc 4771520, Int.ofNat 33789968, Int.negSucc 58498971, Int.ofNat 81682436, Int.negSucc 95673460, Int.ofNat 99709094, Int.negSucc 91702830, Int.ofNat 68460766,
    Int.negSucc 36701904, Int.negSucc 5691028, Int.ofNat 44848335, Int.negSucc 78709148, Int.ofNat 95290468, Int.negSucc 90117211, Int.ofNat 65052389, Int.negSucc 20148868,
    Int.negSucc 26913849, Int.ofNat 67903296, Int.negSucc 86465787, Int.ofNat 75215688, Int.negSucc 40935577, Int.negSucc 9393330, Int.ofNat 51750707, Int.negSucc 70985486,
    Int.ofNat 60791536, Int.negSucc 23021026, Int.negSucc 20156565, Int.ofNat 48966675, Int.negSucc 51781349, Int.ofNat 26328145, Int.ofNat 8470191, Int.negSucc 32014616,
    Int.ofNat 34098642, Int.negSucc 14847877, Int.negSucc 9491130, Int.ofNat 21652361, Int.negSucc 15788917, Int.ofNat 675060, Int.ofNat 10023454, Int.negSucc 9966263,
    Int.ofNat 3056983, Int.ofNat 3157093, Int.negSucc 4714659, Int.ofNat 2681149, Int.negSucc 53197, Int.negSucc 1293979, Int.ofNat 1278756, Int.negSucc 671985,
    Int.ofNat 126017, Int.ofNat 137883, Int.negSucc 181955, Int.ofNat 133081, Int.negSucc 74142, Int.ofNat 34210, Int.negSucc 13556, Int.ofNat 4704,
    Int.negSucc 1446, Int.ofNat 397, Int.negSucc 97, Int.ofNat 21, Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 36666264, Int.ofNat 75282613, Int.negSucc 72906724, Int.ofNat 74299168, Int.negSucc 71161562, Int.ofNat 71373164, Int.negSucc 66731038, Int.ofNat 64682436,
    Int.negSucc 57541586, Int.ofNat 51900676, Int.negSucc 41395465, Int.ofNat 31118648, Int.negSucc 17222641, Int.ofNat 2499384, Int.ofNat 13066144, Int.negSucc 29740498,
    Int.ofNat 42933376, Int.negSucc 56299071, Int.ofNat 61409844, Int.negSucc 64717114, Int.ofNat 57093568, Int.negSucc 45905652, Int.ofNat 26371986, Int.negSucc 3736957,
    Int.negSucc 18300696, Int.ofNat 39655487, Int.negSucc 49379599, Int.ofNat 53321009, Int.negSucc 41934825, Int.ofNat 23419088, Int.ofNat 15255, Int.negSucc 24712753,
    Int.ofNat 37012850, Int.negSucc 41783250, Int.ofNat 29870257, Int.negSucc 9147163, Int.negSucc 10634866, Int.ofNat 29242998, Int.negSucc 30028349, Int.ofNat 20491700,
    Int.negSucc 4297580, Int.negSucc 16009148, Int.ofNat 21669031, Int.negSucc 17072616, Int.ofNat 5881566, Int.ofNat 13321144, Int.negSucc 18525307, Int.ofNat 13089178,
    Int.negSucc 3120538, Int.negSucc 13777317, Int.ofNat 18295017, Int.negSucc 9958521, Int.negSucc 2662984, Int.ofNat 9762887, Int.negSucc 8058854, Int.ofNat 1630400,
    Int.ofNat 3451597, Int.negSucc 4366186, Int.ofNat 2308974, Int.ofNat 104276, Int.negSucc 1295968, Int.ofNat 1240774, Int.negSucc 649041, Int.ofNat 120422,
    Int.ofNat 137883, Int.negSucc 182812, Int.ofNat 135264, Int.negSucc 76367, Int.ofNat 35737, Int.negSucc 14367, Int.ofNat 5059, Int.negSucc 1578,
    Int.ofNat 439, Int.negSucc 109, Int.ofNat 24, Int.negSucc 5, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 12020436, Int.ofNat 23792617, Int.negSucc 24779871, Int.ofNat 25188225, Int.negSucc 26828724, Int.ofNat 27638971, Int.negSucc 29638785, Int.ofNat 30384059,
    Int.negSucc 32172538, Int.ofNat 32133338, Int.negSucc 32818160, Int.ofNat 31056585, Int.negSucc 29510213, Int.ofNat 25100219, Int.negSucc 20328458, Int.ofNat 12892970,
    Int.negSucc 4773277, Int.negSucc 4725770, Int.ofNat 14521309, Int.negSucc 23163695, Int.ofNat 30738397, Int.negSucc 34069263, Int.ofNat 34467875, Int.negSucc 28842861,
    Int.ofNat 19473870, Int.negSucc 5930913, Int.negSucc 9234729, Int.ofNat 22609026, Int.negSucc 32579399, Int.ofNat 34465154, Int.negSucc 28965084, Int.ofNat 15573335,
    Int.ofNat 2393992, Int.negSucc 19080760, Int.ofNat 30760758, Int.negSucc 31835951, Int.ofNat 22100384, Int.negSucc 5402903, Int.negSucc 13733735, Int.ofNat 25856245,
    Int.negSucc 26780667, Int.ofNat 17036316, Int.ofNat 753049, Int.negSucc 16089274, Int.ofNat 21948035, Int.negSucc 18297454, Int.ofNat 4488091, Int.ofNat 8998540,
    Int.negSucc 14694504, Int.ofNat 13560513, Int.negSucc 4526695, Int.negSucc 5058818, Int.ofNat 8862843, Int.negSucc 5942515, Int.ofNat 234350, Int.ofNat 3636998,
    Int.negSucc 3903341, Int.ofNat 1854101, Int.ofNat 295342, Int.negSucc 1290398, Int.ofNat 1178007, Int.negSucc 604630, Int.ofNat 104194, Int.ofNat 139920,
    Int.negSucc 181955, Int.ofNat 135264, Int.negSucc 77123, Int.ofNat 36525, Int.negSucc 14877, Int.ofNat 5310, Int.negSucc 1680, Int.ofNat 474,
    Int.negSucc 120, Int.ofNat 27, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 23148648, Int.negSucc 47219802, Int.ofNat 46339631, Int.negSucc 47197624, Int.ofNat 46158038, Int.negSucc 46525364, Int.ofNat 44841993, Int.negSucc 43991968,
    Int.ofNat 40970621, Int.negSucc 37984316, Int.ofNat 32907536, Int.negSucc 26961272, Int.ofNat 19457355, Int.negSucc 10352957, Int.ofNat 938987, Int.ofNat 10202495,
    Int.negSucc 19609754, Int.ofNat 29858643, Int.negSucc 35948122, Int.ofNat 40967490, Int.negSucc 40169880, Int.ofNat 36169358, Int.negSucc 27092792, Int.ofNat 14089595,
    Int.negSucc 109599, Int.negSucc 15618532, Int.ofNat 26305595, Int.negSucc 34129014, Int.ofNat 33369515, Int.negSucc 26211476, Int.ofNat 13833616, Int.ofNat 2988848,
    Int.negSucc 16032700, Int.ofNat 26131986, Int.negSucc 26743748, Int.ofNat 19009239, Int.negSucc 7183879, Int.negSucc 8448693, Int.ofNat 17533911, Int.negSucc 20033657,
    Int.ofNat 15123210, Int.negSucc 2594610, Int.negSucc 7399828, Int.ofNat 13104346, Int.negSucc 12628320, Int.ofNat 3153671, Int.ofNat 4746222, Int.negSucc 8848124,
    Int.ofNat 8258558, Int.negSucc 81900, Int.negSucc 6282500, Int.ofNat 7369116, Int.negSucc 3784600, Int.negSucc 982028, Int.ofNat 3649440, Int.negSucc 3334829,
    Int.ofNat 1350326, Int.ofNat 495447, Int.negSucc 1269249, Int.ofNat 1091664, Int.negSucc 541623, Int.ofNat 78943, Int.ofNat 143545, Int.negSucc 179353,
    Int.ofNat 133081, Int.negSucc 76367, Int.ofNat 36525, Int.negSucc 15051, Int.ofNat 5441, Int.negSucc 1744, Int.ofNat 499, Int.negSucc 128,
    Int.ofNat 29, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 2710665, Int.ofNat 6092718, Int.negSucc 5174160, Int.ofNat 5590576, Int.negSucc 4400292, Int.ofNat 4515632, Int.negSucc 3024554, Int.ofNat 2771634,
    Int.negSucc 997645, Int.ofNat 332987, Int.ofNat 1586982, Int.negSucc 2610989, Int.ofNat 4350580, Int.negSucc 5506477, Int.ofNat 6538634, Int.negSucc 7394127,
    Int.ofNat 7128044, Int.negSucc 7153115, Int.ofNat 5283722, Int.negSucc 4153800, Int.ofNat 1135766, Int.ofNat 859945, Int.negSucc 3582086, Int.ofNat 5366403,
    Int.negSucc 5923888, Int.ofNat 6140092, Int.negSucc 3763714, Int.ofNat 1989546, Int.ofNat 1554536, Int.negSucc 3866114, Int.ofNat 5036453, Int.negSucc 5431087,
    Int.ofNat 2615446, Int.negSucc 383497, Int.negSucc 3079231, Int.ofNat 5295995, Int.negSucc 4424763, Int.ofNat 3456782, Int.ofNat 716845, Int.negSucc 3735459,
    Int.ofNat 4446707, Int.negSucc 4698352, Int.ofNat 799272, Int.ofNat 2954577, Int.negSucc 4293201, Int.ofNat 6265751, Int.negSucc 3186026, Int.negSucc 888528,
    Int.ofNat 2953912, Int.negSucc 6322159, Int.ofNat 5457667, Int.negSucc 1777264, Int.negSucc 1897285, Int.ofNat 3455234, Int.negSucc 2684865, Int.ofNat 836259,
    Int.ofNat 679311, Int.negSucc 1225048, Int.ofNat 984076, Int.negSucc 464111, Int.ofNat 47135, Int.ofNat 147932, Int.negSucc 174932, Int.ofNat 128792,
    Int.negSucc 74142, Int.ofNat 35737, Int.negSucc 14877, Int.ofNat 5441, Int.negSucc 1766, Int.ofNat 512, Int.negSucc 133, Int.ofNat 31,
    Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 10678233, Int.ofNat 21409695, Int.negSucc 21429254, Int.ofNat 21506392, Int.negSucc 21506006, Int.ofNat 21416422, Int.negSucc 21164350, Int.ofNat 20584375,
    Int.negSucc 19730115, Int.ofNat 18247762, Int.negSucc 16393680, Int.ofNat 13630201, Int.negSucc 10493931, Int.ofNat 6333365, Int.negSucc 2012180, Int.negSucc 3089061,
    Int.ofNat 7827287, Int.negSucc 12603388, Int.ofNat 16219026, Int.negSucc 18730482, Int.ofNat 19323638, Int.negSucc 17779044, Int.ofNat 14204412, Int.negSucc 8416930,
    Int.ofNat 1719057, Int.ofNat 5673353, Int.negSucc 11743592, Int.ofNat 15893925, Int.negSucc 16755995, Int.ofNat 14009338, Int.negSucc 8343861, Int.ofNat 502169,
    Int.ofNat 6932728, Int.negSucc 12464962, Int.ofNat 14058569, Int.negSucc 11253330, Int.ofNat 5110078, Int.ofNat 2592204, Int.negSucc 8688761, Int.ofNat 11167012,
    Int.negSucc 9045676, Int.ofNat 3369600, Int.ofNat 3097202, Int.negSucc 7540376, Int.ofNat 7864424, Int.negSucc 4498012, Int.negSucc 609581, Int.ofNat 4580565,
    Int.negSucc 5379635, Int.ofNat 3392699, Int.negSucc 101442, Int.negSucc 2437488, Int.ofNat 3057897, Int.negSucc 1992508, Int.ofNat 351471, Int.ofNat 824516,
    Int.negSucc 1152690, Int.ofNat 859026, Int.negSucc 377116, Int.ofNat 11800, Int.ofNat 152026, Int.negSucc 168608, Int.ofNat 122552, Int.negSucc 70563,
    Int.ofNat 34210, Int.negSucc 14367, Int.ofNat 5310, Int.negSucc 1744, Int.ofNat 512, Int.negSucc 135, Int.ofNat 32, Int.negSucc 6,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 6600945, Int.negSucc 13573943, Int.ofNat 13137783, Int.negSucc 13414866, Int.ofNat 12861317, Int.negSucc 12924941, Int.ofNat 12130541, Int.negSucc 11785539,
    Int.ofNat 10588903, Int.negSucc 9604206, Int.ofNat 7871137, Int.negSucc 6070559, Int.ofNat 3800827, Int.negSucc 1210818, Int.negSucc 1332632, Int.ofNat 4315120,
    Int.negSucc 6526983, Int.ofNat 9056721, Int.negSucc 10086311, Int.ofNat 11052738, Int.negSucc 10187398, Int.ofNat 8776131, Int.negSucc 6045451, Int.ofNat 2524515,
    Int.ofNat 870511, Int.negSucc 4727900, Int.ofNat 6775282, Int.negSucc 8410349, Int.ofNat 7670503, Int.negSucc 5711765, Int.ofNat 2829629, Int.ofNat 1121266,
    Int.negSucc 3543872, Int.ofNat 5691682, Int.negSucc 5507378, Int.ofNat 3672288, Int.negSucc 1566715, Int.negSucc 1786772, Int.ofNat 3167502, Int.negSucc 3584614,
    Int.ofNat 2946529, Int.negSucc 369431, Int.negSucc 975593, Int.ofNat 1755915, Int.negSucc 1927174, Int.negSucc 368730, Int.ofNat 1379971, Int.negSucc 1638645,
    Int.ofNat 1462322, Int.ofNat 1110397, Int.negSucc 2587990, Int.ofNat 2497137, Int.negSucc 1306831, Int.negSucc 68225, Int.ofNat 914666, Int.negSucc 1050780,
    Int.ofNat 721832, Int.negSucc 286195, Int.negSucc 23830, Int.ofNat 154716, Int.negSucc 160334, Int.ofNat 114592, Int.negSucc 65818, Int.ofNat 32036,
    Int.negSucc 13556, Int.ofNat 5059, Int.negSucc 1680, Int.ofNat 499, Int.negSucc 133, Int.ofNat 32, Int.negSucc 6, Int.ofNat 1,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 1807490, Int.negSucc 3375794, Int.ofNat 3644476, Int.negSucc 3430468, Int.ofNat 3707106, Int.negSucc 3491456, Int.ofNat 3723890, Int.negSucc 3459974,
    Int.ofNat 3562842, Int.negSucc 3190747, Int.ofNat 3053658, Int.negSucc 2517703, Int.ofNat 2036575, Int.negSucc 1320434, Int.ofNat 461772, Int.ofNat 360879,
    Int.negSucc 1471067, Int.ofNat 2193727, Int.negSucc 3204231, Int.ofNat 3504905, Int.negSucc 3891794, Int.ofNat 3472777, Int.negSucc 2804888, Int.ofNat 1658087,
    Int.negSucc 37990, Int.negSucc 1318263, Int.ofNat 2958962, Int.negSucc 3589299, Int.ofNat 3873470, Int.negSucc 3100632, Int.ofNat 1449678, Int.ofNat 269367,
    Int.negSucc 2489662, Int.ofNat 3543512, Int.negSucc 3815812, Int.ofNat 2962042, Int.negSucc 650631, Int.negSucc 1217049, Int.ofNat 3165011, Int.negSucc 3674286,
    Int.ofNat 2352489, Int.negSucc 764033, Int.negSucc 1701736, Int.ofNat 3241980, Int.negSucc 2784691, Int.ofNat 2242799, Int.negSucc 220292, Int.negSucc 1549365,
    Int.ofNat 1801372, Int.negSucc 2393462, Int.ofNat 1839993, Int.negSucc 679034, Int.negSucc 395476, Int.ofNat 941545, Int.negSucc 922210, Int.ofNat 579091,
    Int.negSucc 196959, Int.negSucc 56700, Int.ofNat 155018, Int.negSucc 150152, Int.ofNat 105216, Int.negSucc 60147, Int.ofNat 29343, Int.negSucc 12494,
    Int.ofNat 4704, Int.negSucc 1578, Int.ofNat 474, Int.negSucc 128, Int.ofNat 31, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

private def st_HH_bxc3_p9 : List (List Int) := [
  [
    Int.negSucc 4430622, Int.ofNat 8855883, Int.negSucc 8830589, Int.ofNat 8777799, Int.negSucc 8680785, Int.ofNat 8507185, Int.negSucc 8243914, Int.ofNat 7828609,
    Int.negSucc 7267142, Int.ofNat 6468630, Int.negSucc 5479633, Int.ofNat 4193706, Int.negSucc 2725368, Int.ofNat 979131, Int.ofNat 838761, Int.negSucc 2779515,
    Int.ofNat 4546468, Int.negSucc 6127156, Int.ofNat 7191653, Int.negSucc 7688489, Int.ofNat 7386314, Int.negSucc 6278191, Int.ofNat 4403883, Int.negSucc 1902724,
    Int.negSucc 820609, Int.ofNat 3472581, Int.negSucc 5432274, Int.ofNat 6445280, Int.negSucc 6108193, Int.ofNat 4527664, Int.negSucc 1961290, Int.negSucc 1022761,
    Int.ofNat 3576410, Int.negSucc 5133297, Int.ofNat 5052781, Int.negSucc 3510505, Int.ofNat 893321, Int.ofNat 1874889, Int.negSucc 3718436, Int.ofNat 4135243,
    Int.negSucc 2808234, Int.ofNat 513021, Int.ofNat 1738734, Int.negSucc 3074354, Int.ofNat 2717800, Int.negSucc 1243257, Int.negSucc 586716, Int.ofNat 1900135,
    Int.negSucc 1945607, Int.ofNat 1166358, Int.negSucc 153503, Int.negSucc 614987, Int.ofNat 905884, Int.negSucc 773850, Int.ofNat 438106, Int.negSucc 114546,
    Int.negSucc 84261, Int.ofNat 152232, Int.negSucc 138229, Int.ofNat 94784, Int.negSucc 53827, Int.ofNat 26282, Int.negSucc 11248, Int.ofNat 4268,
    Int.negSucc 1446, Int.ofNat 439, Int.negSucc 120, Int.ofNat 29, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 2089186, Int.negSucc 4282519, Int.ofNat 4149296, Int.negSucc 4214710, Int.ofNat 4036003, Int.negSucc 4026218, Int.ofNat 3764335, Int.negSucc 3620546,
    Int.ofNat 3227631, Int.negSucc 2882888, Int.ofNat 2322463, Int.negSucc 1731030, Int.ofNat 1011711, Int.negSucc 194237, Int.negSucc 591920, Int.ofNat 1500679,
    Int.negSucc 2158995, Int.ofNat 2894575, Int.negSucc 3165844, Int.ofNat 3399846, Int.negSucc 3084367, Int.ofNat 2598916, Int.negSucc 1736934, Int.ofNat 650294,
    Int.ofNat 368195, Int.negSucc 1503774, Int.ofNat 2076669, Int.negSucc 2517556, Int.ofNat 2255670, Int.negSucc 1646010, Int.ofNat 789783, Int.ofNat 362402,
    Int.negSucc 1040254, Int.ofNat 1640257, Int.negSucc 1560367, Int.ofNat 1018972, Int.negSucc 424571, Int.negSucc 531344, Int.ofNat 898259, Int.negSucc 1009628,
    Int.ofNat 829189, Int.negSucc 94558, Int.negSucc 260490, Int.ofNat 465128, Int.negSucc 497682, Int.negSucc 199655, Int.ofNat 496669, Int.negSucc 592409,
    Int.ofNat 552595, Int.ofNat 239833, Int.negSucc 725143, Int.ofNat 816571, Int.negSucc 615441, Int.ofNat 306074, Int.negSucc 43138, Int.negSucc 104734,
    Int.ofNat 146043, Int.negSucc 124871, Int.ofNat 83703, Int.negSucc 47153, Int.ofNat 23012, Int.negSucc 9889, Int.ofNat 3779, Int.negSucc 1292,
    Int.ofNat 397, Int.negSucc 109, Int.ofNat 27, Int.negSucc 6, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 625540, Int.negSucc 1161874, Int.ofNat 1246704, Int.negSucc 1153076, Int.ofNat 1224623, Int.negSucc 1119013, Int.ofNat 1158484, Int.negSucc 1027878,
    Int.ofNat 1007468, Int.negSucc 837417, Int.ofNat 725761, Int.negSucc 508166, Int.ofNat 283740, Int.negSucc 29241, Int.negSucc 297110, Int.ofNat 545147,
    Int.negSucc 904736, Int.ofNat 1064729, Int.negSucc 1321772, Int.ofNat 1293877, Int.negSucc 1282793, Int.ofNat 1007719, Int.negSucc 637226, Int.ofNat 179708,
    Int.ofNat 430317, Int.negSucc 838616, Int.ofNat 1310901, Int.negSucc 1365350, Int.ofNat 1267476, Int.negSucc 844845, Int.ofNat 127902, Int.ofNat 481424,
    Int.negSucc 1201740, Int.ofNat 1422612, Int.negSucc 1311505, Int.ofNat 863945, Int.ofNat 69858, Int.negSucc 709488, Int.ofNat 1283849, Int.negSucc 1323148,
    Int.ofNat 684050, Int.negSucc 56409, Int.negSucc 792762, Int.ofNat 1274436, Int.negSucc 988951, Int.ofNat 762801, Int.negSucc 88818, Int.negSucc 477246,
    Int.ofNat 489933, Int.negSucc 737212, Int.ofNat 688534, Int.negSucc 457962, Int.ofNat 189225, Int.ofNat 14415, Int.negSucc 117246, Int.ofNat 136549,
    Int.negSucc 110510, Int.ofNat 72394, Int.negSucc 40412, Int.ofNat 19692, Int.negSucc 8489, Int.ofNat 3264, Int.negSucc 1125, Int.ofNat 349,
    Int.negSucc 97, Int.ofNat 24, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1505644, Int.ofNat 2976673, Int.negSucc 2987979, Int.ofNat 2926087, Int.negSucc 2898416, Int.ofNat 2786708, Int.negSucc 2686423, Int.ofNat 2488160,
    Int.negSucc 2270199, Int.ofNat 1945187, Int.negSucc 1568645, Int.ofNat 1094064, Int.negSucc 550041, Int.negSucc 48352, Int.ofNat 699935, Int.negSucc 1315837,
    Int.ofNat 1917841, Int.negSucc 2356760, Int.ofNat 2669393, Int.negSucc 2701386, Int.ofNat 2497424, Int.negSucc 1990313, Int.ofNat 1230146, Int.negSucc 318968,
    Int.negSucc 688344, Int.ofNat 1535833, Int.negSucc 2174346, Int.ofNat 2367590, Int.negSucc 2102660, Int.ofNat 1412646, Int.negSucc 358199, Int.negSucc 694343,
    Int.ofNat 1612980, Int.negSucc 2034520, Int.ofNat 1842389, Int.negSucc 1168142, Int.ofNat 47613, Int.ofNat 939627, Int.negSucc 1579074, Int.ofNat 1631176,
    Int.negSucc 941077, Int.ofNat 40447, Int.ofNat 861612, Int.negSucc 1367256, Int.ofNat 1096195, Int.negSucc 568671, Int.negSucc 152337, Int.ofNat 692246,
    Int.negSucc 672320, Int.ofNat 539760, Int.negSucc 311854, Int.ofNat 92083, Int.ofNat 56789, Int.negSucc 121829, Int.ofNat 124229, Int.negSucc 95671,
    Int.ofNat 61267, Int.negSucc 33867, Int.ofNat 16464, Int.negSucc 7114, Int.ofNat 2751, Int.negSucc 956, Int.ofNat 299, Int.negSucc 84,
    Int.ofNat 21, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1017996, Int.negSucc 2039459, Int.ofNat 2016876, Int.negSucc 1998040, Int.ofNat 1946615, Int.negSucc 1889756, Int.ofNat 1788640, Int.negSucc 1668485,
    Int.ofNat 1490977, Int.negSucc 1280293, Int.ofNat 1004917, Int.negSucc 689003, Int.ofNat 317739, Int.ofNat 84415, Int.negSucc 504161, Int.ofNat 919098,
    Int.negSucc 1281094, Int.ofNat 1577608, Int.negSucc 1733443, Int.ofNat 1759948, Int.negSucc 1585147, Int.ofNat 1258409, Int.negSucc 758677, Int.ofNat 171400,
    Int.ofNat 437049, Int.negSucc 981541, Int.ofNat 1327603, Int.negSucc 1457248, Int.ofNat 1263698, Int.negSucc 842615, Int.ofNat 230382, Int.ofNat 412798,
    Int.negSucc 901459, Int.ofNat 1160776, Int.negSucc 1033124, Int.ofNat 635897, Int.negSucc 50066, Int.negSucc 528534, Int.ofNat 839328, Int.negSucc 863303,
    Int.ofNat 520955, Int.negSucc 4942, Int.negSucc 426229, Int.ofNat 665210, Int.negSucc 539420, Int.ofNat 180845, Int.ofNat 168026, Int.negSucc 409518,
    Int.ofNat 388133, Int.negSucc 185478, Int.ofNat 17019, Int.ofNat 84161, Int.negSucc 119303, Int.ofNat 109849, Int.negSucc 80916, Int.ofNat 50691,
    Int.negSucc 27736, Int.ofNat 13442, Int.negSucc 5818, Int.ofNat 2261, Int.negSucc 791, Int.ofNat 250, Int.negSucc 71, Int.ofNat 18,
    Int.negSucc 4, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 275248, Int.ofNat 566104, Int.negSucc 544142, Int.ofNat 552190, Int.negSucc 521785, Int.ofNat 517678, Int.negSucc 474255, Int.ofNat 450790,
    Int.negSucc 389093, Int.ofNat 338616, Int.negSucc 255891, Int.ofNat 174372, Int.negSucc 74861, Int.negSucc 32347, Int.ofNat 133059, Int.negSucc 245925,
    Int.ofNat 320196, Int.negSucc 403772, Int.ofNat 419531, Int.negSucc 434468, Int.ofNat 373247, Int.negSucc 298697, Int.ofNat 177302, Int.negSucc 36589,
    Int.negSucc 86019, Int.ofNat 219769, Int.negSucc 270132, Int.ofNat 310360, Int.negSucc 257670, Int.ofNat 174050, Int.negSucc 69158, Int.negSucc 66566,
    Int.ofNat 127699, Int.negSucc 187884, Int.ofNat 161339, Int.negSucc 90272, Int.ofNat 29994, Int.ofNat 77812, Int.negSucc 98295, Int.ofNat 101565,
    Int.negSucc 81576, Int.negSucc 5459, Int.ofNat 24739, Int.negSucc 32982, Int.ofNat 31911, Int.ofNat 68052, Int.negSucc 90737, Int.ofNat 91743,
    Int.negSucc 84107, Int.negSucc 35845, Int.ofNat 97997, Int.negSucc 111063, Int.ofNat 94334, Int.negSucc 66783, Int.ofNat 40970, Int.negSucc 22186,
    Int.ofNat 10715, Int.negSucc 4643, Int.ofNat 1812, Int.negSucc 639, Int.ofNat 203, Int.negSucc 58, Int.ofNat 15, Int.negSucc 3,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 153376, Int.ofNat 293463, Int.negSucc 304051, Int.ofNat 287987, Int.negSucc 293845, Int.ofNat 273083, Int.negSucc 270095, Int.ofNat 241403,
    Int.negSucc 223913, Int.ofNat 183894, Int.negSucc 146342, Int.ofNat 93536, Int.negSucc 33709, Int.negSucc 28291, Int.ofNat 104556, Int.negSucc 163978,
    Int.ofNat 238471, Int.negSucc 274820, Int.ofNat 317348, Int.negSucc 307316, Int.ofNat 286373, Int.negSucc 218418, Int.ofNat 123927, Int.negSucc 16727,
    Int.negSucc 115389, Int.ofNat 206381, Int.negSucc 293666, Int.ofNat 301437, Int.negSucc 264162, Int.ofNat 167350, Int.negSucc 13460, Int.negSucc 118537,
    Int.ofNat 255671, Int.negSucc 299186, Int.ofNat 265159, Int.negSucc 167687, Int.negSucc 15750, Int.ofNat 147828, Int.negSucc 250194, Int.ofNat 254220,
    Int.negSucc 130116, Int.ofNat 1721, Int.ofNat 153080, Int.negSucc 242104, Int.ofNat 190235, Int.negSucc 139409, Int.ofNat 23581, Int.ofNat 71440,
    Int.negSucc 68362, Int.ofNat 100686, Int.negSucc 98817, Int.ofNat 78630, Int.negSucc 53735, Int.ofNat 32320, Int.negSucc 17324, Int.ofNat 8334,
    Int.negSucc 3614, Int.ofNat 1416, Int.negSucc 502, Int.ofNat 161, Int.negSucc 47, Int.ofNat 12, Int.negSucc 2, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 252235, Int.negSucc 496859, Int.ofNat 499001, Int.negSucc 485455, Int.ofNat 479326, Int.negSucc 456336, Int.ofNat 436202, Int.negSucc 398072,
    Int.ofNat 356521, Int.negSucc 297330, Int.ofNat 228118, Int.negSucc 145327, Int.ofNat 48279, Int.ofNat 52132, Int.negSucc 164920, Int.ofNat 263573,
    Int.negSucc 363414, Int.ofNat 427205, Int.negSucc 472364, Int.ofNat 464458, Int.negSucc 417695, Int.ofNat 320357, Int.negSucc 179400, Int.ofNat 21104,
    Int.ofNat 155177, Int.negSucc 292262, Int.ofNat 394720, Int.negSucc 413808, Int.ofNat 353698, Int.negSucc 224962, Int.ofNat 31729, Int.ofNat 148294,
    Int.negSucc 305420, Int.ofNat 368441, Int.negSucc 321663, Int.ofNat 197565, Int.ofNat 8190, Int.negSucc 178468, Int.ofNat 285956, Int.negSucc 290345,
    Int.ofNat 157635, Int.ofNat 2394, Int.negSucc 162832, Int.ofNat 254874, Int.negSucc 202016, Int.ofNat 115102, Int.ofNat 6656, Int.negSucc 101378,
    Int.ofNat 95103, Int.negSucc 84323, Int.ofNat 63590, Int.negSucc 42114, Int.ofNat 24868, Int.negSucc 13197, Int.ofNat 6324, Int.negSucc 2743,
    Int.ofNat 1079, Int.negSucc 385, Int.ofNat 124, Int.negSucc 36, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
]
]

def st_HH_bxc3_M : List (List Int) := st_HH_bxc3_p0 ++ st_HH_bxc3_p1 ++ st_HH_bxc3_p2 ++ st_HH_bxc3_p3 ++ st_HH_bxc3_p4 ++ st_HH_bxc3_p5 ++ st_HH_bxc3_p6 ++ st_HH_bxc3_p7 ++ st_HH_bxc3_p8 ++ st_HH_bxc3_p9
def st_HH_bxc3 : List (List Int) × Nat := (st_HH_bxc3_M, 14752063397821579)
private def bx_HH_3_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 49187654560437564673, Int.negSucc 90477706098831886599, Int.ofNat 69330270602999984839, Int.negSucc 41513767846160287901, Int.ofNat 14987443428380872316, Int.ofNat 3915307575252658508, Int.negSucc 12500785083734260275, Int.ofNat 11986376953161206660,
    Int.negSucc 6175408658831859811, Int.negSucc 605988665567812658, Int.ofNat 5266876005146693839, Int.negSucc 6718462496134181161, Int.ofNat 5582885026112372039, Int.negSucc 3285943463117342383, Int.ofNat 1137501359676572109, Int.ofNat 179813983585876781,
    Int.negSucc 631050308607798557, Int.ofNat 544957338308406364, Int.negSucc 290706685045912410, Int.ofNat 91381514793202264, Int.negSucc 3262693990189367, Int.negSucc 10796631864566455, Int.ofNat 1994563640652661, Int.ofNat 3013210649359539,
    Int.negSucc 1489895538839503, Int.negSucc 961550762538232, Int.ofNat 1254352906634675, Int.negSucc 232810081022589, Int.negSucc 410773375248278, Int.ofNat 254578607992389, Int.ofNat 90162768085393, Int.negSucc 99831684590284,
    Int.negSucc 151709988805149, Int.ofNat 300943557393027, Int.negSucc 158662541607437, Int.negSucc 141334700550660, Int.ofNat 326751673260916, Int.negSucc 249371399836675, Int.negSucc 13164539390870, Int.ofNat 239292529817642,
    Int.negSucc 253401918655969, Int.ofNat 68838345546642, Int.ofNat 141773568367536, Int.negSucc 202824569386252, Int.ofNat 85640937828375, Int.ofNat 79106466530124, Int.negSucc 140952443319745, Int.ofNat 68280275177429,
    Int.ofNat 46710318015599, Int.negSucc 91799204094686, Int.ofNat 41796670579473, Int.ofNat 32356659408862, Int.negSucc 55128839586512, Int.ofNat 20549481807479, Int.ofNat 23182492697952, Int.negSucc 32254637997776,
    Int.ofNat 6874361391077, Int.ofNat 18187431071100, Int.negSucc 16995124485618, Int.negSucc 1737235507954, Int.ofNat 12691982607927, Int.negSucc 6304736147817, Int.negSucc 4662892932523, Int.ofNat 6674516595709,
    Int.negSucc 1040133024905, Int.negSucc 3216685705202, Int.ofNat 2756954223212, Int.negSucc 281066638264, Int.negSucc 1602772333131, Int.ofNat 1969162801630, Int.negSucc 547901545894, Int.negSucc 303815282004,
    Int.ofNat 581640101226, Int.negSucc 782002071915, Int.ofNat 336800440535, Int.negSucc 298581495937, Int.ofNat 77436560111, Int.negSucc 56675997480, Int.ofNat 9953590350, Int.negSucc 6425657505
],
  [
    Int.negSucc 90477706098831886599, Int.ofNat 166007953974224635358, Int.negSucc 126045510607094143522, Int.ofNat 73669804371848518449, Int.negSucc 24078100228787907521, Int.negSucc 10719495501556235837, Int.ofNat 25750387502382874585, Int.negSucc 23552382630151073702,
    Int.ofNat 11569180616596502984, Int.ofNat 1853525571267741981, Int.negSucc 10847132313713452738, Int.ofNat 13456633309755572333, Int.negSucc 11024906419679062141, Int.ofNat 6400849802707976367, Int.negSucc 2150259829663440439, Int.negSucc 419528793122478237,
    Int.ofNat 1274074192638541640, Int.negSucc 1080099081922474685, Int.ofNat 568805363732243966, Int.negSucc 175134744088620283, Int.ofNat 3923978039793832, Int.ofNat 21736073794682848, Int.negSucc 3676868245583072, Int.negSucc 6104000806101216,
    Int.ofNat 2896988434651744, Int.ofNat 1979333986949836, Int.negSucc 2496009953463017, Int.ofNat 435471871152298, Int.ofNat 830273104688337, Int.negSucc 500814897359638, Int.negSucc 185429387940904, Int.ofNat 194976962480992,
    Int.ofNat 310526821081347, Int.negSucc 602229922432410, Int.ofNat 310472526699427, Int.ofNat 290437256108387, Int.negSucc 656001649322387, Int.ofNat 494512081077777, Int.ofNat 32939194513335, Int.negSucc 482611021869628,
    Int.ofNat 505526418540436, Int.negSucc 133104685011069, Int.negSucc 287222797994384, Int.ofNat 406081642940654, Int.negSucc 168525877228343, Int.negSucc 160948227359819, Int.ofNat 282707520049534, Int.negSucc 135307490809417,
    Int.negSucc 95527304874733, Int.ofNat 184350486141330, Int.negSucc 82921930963395, Int.negSucc 66115484471760, Int.ofNat 111261309555833, Int.negSucc 40251321065945, Int.negSucc 47658806195155, Int.ofNat 64847813182531,
    Int.negSucc 12869150681242, Int.negSucc 37621079022055, Int.ofNat 33423769178107, Int.ofNat 4986444330368, Int.negSucc 24756184505475, Int.ofNat 11470950154126, Int.ofNat 8626805209789, Int.negSucc 12671602594402,
    Int.ofNat 2940372691081, Int.ofNat 6334098771124, Int.negSucc 6324152688299, Int.ofNat 188897152330, Int.ofNat 3790174403685, Int.negSucc 3024733779775, Int.ofNat 1613546807312, Int.ofNat 551608660114,
    Int.negSucc 1615761299923, Int.ofNat 1041080603847, Int.negSucc 1074534230344, Int.ofNat 349498650691, Int.negSucc 277866888409, Int.ofNat 58755006614, Int.negSucc 40149879665, Int.ofNat 5890423443
],
  [
    Int.ofNat 69330270602999984839, Int.negSucc 126045510607094143522, Int.ofNat 92491466404811911224, Int.negSucc 49038398899551830468, Int.ofNat 8877561888410556061, Int.ofNat 17796312696739473438, Int.negSucc 27140384688900993528, Int.ofNat 21946867208352931663,
    Int.negSucc 9175078792486367663, Int.negSucc 3702678767836731508, Int.ofNat 11694062784142170715, Int.negSucc 13453086274628872269, Int.ofNat 10577788093304111081, Int.negSucc 5889221803925790790, Int.ofNat 1787832819650968889, Int.ofNat 587916901991885701,
    Int.negSucc 1303386260265596892, Int.ofNat 1048428274916442276, Int.negSucc 531137573545499576, Int.ofNat 153032430339433468, Int.ofNat 3318152913786422, Int.negSucc 21955208790341334, Int.ofNat 2723669344906046, Int.ofNat 6312241154381463,
    Int.negSucc 2642985461301879, Int.negSucc 2138821460601055, Int.ofNat 2449326501123292, Int.negSucc 342424493224759, Int.negSucc 854985563657697, Int.ofNat 474132992101012, Int.ofNat 203518598165474, Int.negSucc 183664781792754,
    Int.negSucc 328332692763842, Int.ofNat 601885469501755, Int.negSucc 291070166198969, Int.negSucc 310282948987658, Int.ofNat 659172091659872, Int.negSucc 480122776866979, Int.negSucc 52042844648777, Int.ofNat 490702680764185,
    Int.negSucc 498066178890475, Int.ofNat 118341344348532, Int.ofNat 296384906448209, Int.negSucc 402888745266317, Int.ofNat 158394833149922, Int.ofNat 168240341888646, Int.negSucc 281347479323177, Int.ofNat 128513000888385,
    Int.ofNat 100080177217673, Int.negSucc 183341155660570, Int.ofNat 78584021746686, Int.ofNat 68520833337710, Int.negSucc 109760291415220, Int.ofNat 38100470864940, Int.ofNat 48311265659765, Int.negSucc 63876736804390,
    Int.ofNat 11918921135645, Int.ofNat 37187018630961, Int.negSucc 33255636499643, Int.negSucc 4460571925799, Int.ofNat 25492040312917, Int.negSucc 12062210169155, Int.negSucc 9715181877119, Int.ofNat 13258772357789,
    Int.negSucc 1783301965974, Int.negSucc 6575902570087, Int.ofNat 5420799330989, Int.negSucc 411173170678, Int.negSucc 3252803944675, Int.ofNat 3906780275776, Int.negSucc 1044712485505, Int.negSucc 653113776787,
    Int.ofNat 1170078423893, Int.negSucc 1556590074385, Int.ofNat 664255179001, Int.negSucc 586540760648, Int.ofNat 151047545959, Int.negSucc 110264761080, Int.ofNat 19229429633, Int.negSucc 12388871546
],
  [
    Int.negSucc 41513767846160287901, Int.ofNat 73669804371848518449, Int.negSucc 49038398899551830468, Int.ofNat 17927201360914281674, Int.ofNat 9339255569357744432, Int.negSucc 25126674132480855673, Int.ofNat 27133905672920693993, Int.negSucc 18419438088318323454,
    Int.ofNat 5156794122549087191, Int.ofNat 6491112588296306065, Int.negSucc 12797213815071880890, Int.ofNat 13253674275057743308, Int.negSucc 9764262341228548561, Int.ofNat 5048548991376723722, Int.negSucc 1224954300246629512, Int.negSucc 831691337111353674,
    Int.ofNat 1331638114254111212, Int.negSucc 989246295249522059, Int.ofNat 469316936557020765, Int.negSucc 118876246566590178, Int.negSucc 13574785873183647, Int.ofNat 21679456311932336, Int.negSucc 1107100068790090, Int.negSucc 6570666441423644,
    Int.ofNat 2192733216736534, Int.ofNat 2386718943943850, Int.negSucc 2357825571357148, Int.ofNat 190708014501854, Int.ofNat 888598639354464, Int.negSucc 427814610337350, Int.negSucc 229282572867155, Int.ofNat 160663975969423,
    Int.ofNat 359623711787253, Int.negSucc 599971587489085, Int.ofNat 256815560905932, Int.ofNat 344736813700321, Int.negSucc 665437195315682, Int.ofNat 456068030466499, Int.ofNat 84035271230764, Int.negSucc 505484013369202,
    Int.ofNat 486908351719654, Int.negSucc 94350973531133, Int.negSucc 312043278452234, Int.ofNat 399663499996548, Int.negSucc 142565464175845, Int.negSucc 180492330136401, Int.ofNat 280980244353870, Int.negSucc 119076526701296,
    Int.negSucc 108521228064273, Int.ofNat 183473092040474, Int.negSucc 72847451403464, Int.negSucc 73501535968306, Int.ofNat 110091295614572, Int.negSucc 34286356648021, Int.negSucc 51435739812537, Int.ofNat 63524455199836,
    Int.negSucc 9259730844265, Int.negSucc 39206151219784, Int.ofNat 31987645365805, Int.ofNat 6977891001981, Int.negSucc 25009572446921, Int.ofNat 10316615000354, Int.ofNat 9443611097755, Int.negSucc 12419796882937,
    Int.ofNat 2320539099585, Int.ofNat 6555763426415, Int.negSucc 6137342706499, Int.negSucc 70016378286, Int.ofNat 3917173034463, Int.negSucc 2960731128785, Int.ofNat 1483264120095, Int.ofNat 613997136435,
    Int.negSucc 1640857863745, Int.ofNat 1027222432754, Int.negSucc 1048316681324, Int.ofNat 335813113809, Int.negSucc 265333309473, Int.ofNat 55331159437, Int.negSucc 37640241471, Int.ofNat 5442112072
],
  [
    Int.ofNat 14987443428380872316, Int.negSucc 24078100228787907521, Int.ofNat 8877561888410556061, Int.ofNat 9339255569357744432, Int.negSucc 23412844731635796949, Int.ofNat 28473102758877243175, Int.negSucc 23786766666819727419, Int.ofNat 12528105115336528747,
    Int.ofNat 166377711244118407, Int.negSucc 9687348080377054202, Int.ofNat 13722831290170601888, Int.negSucc 12625917690853417997, Int.ofNat 8526506772383856185, Int.negSucc 3918612256006886394, Int.ofNat 527781320689238018, Int.ofNat 1099235384892033846,
    Int.negSucc 1332927814916503465, Int.ofNat 896253949440485138, Int.negSucc 386075898765010929, Int.ofNat 76786368903085403, Int.ofNat 24401508345564799, Int.negSucc 20174110818285111, Int.negSucc 1128620121460678, Int.ofNat 6742654191624066,
    Int.negSucc 1523312288130942, Int.negSucc 2684888515172297, Int.ofNat 2195940624649215, Int.ofNat 18289307965419, Int.negSucc 921255844890469, Int.ofNat 358490108078086, Int.ofNat 262366456796152, Int.negSucc 126673851019747,
    Int.negSucc 399642276838078, Int.ofNat 592539273967089, Int.negSucc 207713542564609, Int.negSucc 389333185235225, Int.ofNat 668449693057053, Int.negSucc 419354739038888, Int.negSucc 127954848109491, Int.ofNat 521692917724869,
    Int.negSucc 467231200902620, Int.ofNat 59881468970101, Int.ofNat 331671654557330, Int.negSucc 391064711712150, Int.ofNat 118838753822675, Int.ofNat 196476722457294, Int.negSucc 277342100838279, Int.ofNat 103651204776589,
    Int.ofNat 118989528389033, Int.negSucc 181157046885418, Int.ofNat 63165544066159, Int.ofNat 79281936103477, Int.negSucc 107497877223665, Int.ofNat 28957431123783, Int.ofNat 53745199651313, Int.negSucc 61576227224302,
    Int.ofNat 6415495791736, Int.ofNat 39357933168333, Int.negSucc 30866806729552, Int.negSucc 7358735543395, Int.ofNat 25658976512835, Int.negSucc 10367791306302, Int.negSucc 10815330839213, Int.ofNat 12919578453114,
    Int.negSucc 893822576473, Int.negSucc 6966266345752, Int.ofNat 5119627521684, Int.ofNat 39029026677, Int.negSucc 3380335477785, Int.ofNat 3800958149064, Int.negSucc 891509845567, Int.negSucc 785118931034,
    Int.ofNat 1187296144573, Int.negSucc 1532239066888, Int.ofNat 636225071476, Int.negSucc 555221425774, Int.ofNat 139975889866, Int.negSucc 101393602587, Int.ofNat 17310620119, Int.negSucc 11085930101
],
  [
    Int.ofNat 3915307575252658508, Int.negSucc 10719495501556235837, Int.ofNat 17796312696739473438, Int.negSucc 25126674132480855673, Int.ofNat 28473102758877243175, Int.negSucc 25425811680628000049, Int.ofNat 16503907243893551042, Int.negSucc 4731927015138982982,
    Int.negSucc 5950932475307704283, Int.ofNat 12516203067819187612, Int.negSucc 13972641659262426408, Int.ofNat 11364101723135290326, Int.negSucc 6861827196279704693, Int.ofNat 2587402698547610440, Int.ofNat 208716454295919127, Int.negSucc 1327880439939551403,
    Int.ofNat 1280892755391224035, Int.negSucc 766457609096229698, Int.ofNat 287213029770931935, Int.negSucc 32459950332784761, Int.negSucc 32966881817457750, Int.ofNat 16816574699165578, Int.ofNat 3786857205738850, Int.negSucc 6639308557366299,
    Int.ofNat 621476098937140, Int.ofNat 2981799409988675, Int.negSucc 1941952060105191, Int.negSucc 271098869874395, Int.ofNat 937198753656273, Int.negSucc 264556361828851, Int.negSucc 293971100746866, Int.ofNat 75243494210167,
    Int.ofNat 449525352410608, Int.negSucc 576707498486240, Int.ofNat 141301153940954, Int.ofNat 444869754914225, Int.negSucc 668772923516089, Int.ofNat 369970242232278, Int.ofNat 183092919311160, Int.negSucc 540281588014651,
    Int.ofNat 440727206844177, Int.negSucc 16409231535040, Int.negSucc 354990533755306, Int.ofNat 379865090625882, Int.negSucc 89152606524077, Int.negSucc 215708406106264, Int.ofNat 272908460207722, Int.negSucc 85346175277695,
    Int.negSucc 132255249036107, Int.ofNat 178916032095749, Int.negSucc 52012332764352, Int.negSucc 86886902343978, Int.ofNat 106220179846903, Int.negSucc 22117067827268, Int.negSucc 58141936727211, Int.ofNat 60082294919139,
    Int.negSucc 2050147959077, Int.negSucc 41822453151103, Int.ofNat 28765806144307, Int.ofNat 10810147492990, Int.negSucc 25210176164448, Int.ofNat 7924857141203, Int.ofNat 10946022049976, Int.negSucc 11789859850382,
    Int.ofNat 1077673799656, Int.ofNat 6925821893994, Int.negSucc 5712779350594, Int.negSucc 577476855866, Int.ofNat 4138462982839, Int.negSucc 2816451381989, Int.ofNat 1221202572661, Int.ofNat 731112966865,
    Int.negSucc 1682364537959, Int.ofNat 997026757516, Int.negSucc 995504916939, Int.ofNat 309346490790, Int.negSucc 241447634568, Int.ofNat 48958937632, Int.negSucc 33009078780, Int.ofNat 4632959803
],
  [
    Int.negSucc 12500785083734260275, Int.ofNat 25750387502382874585, Int.negSucc 27140384688900993528, Int.ofNat 27133905672920693993, Int.negSucc 23786766666819727419, Int.ofNat 16503907243893551042, Int.negSucc 6541862778912213197, Int.negSucc 3511066112664367913,
    Int.ofNat 10946459013092975028, Int.negSucc 14143853182574122049, Int.ofNat 13146780617828653244, Int.negSucc 9393729298588544491, Int.ofNat 4869548845472322899, Int.negSucc 1199172390400877232, Int.negSucc 870534085913319782, Int.ofNat 1456627485257135481,
    Int.negSucc 1157483180277965432, Int.ofNat 603995206610987462, Int.negSucc 182187660219609558, Int.negSucc 7471502567543461, Int.ofNat 36720639603552384, Int.negSucc 11423220574666873, Int.negSucc 6459502679763377, Int.ofNat 6054527864058477,
    Int.ofNat 481085205068010, Int.negSucc 3197574146980763, Int.ofNat 1570383263137086, Int.ofNat 551465384587913, Int.negSucc 920087539882337, Int.ofNat 146219443525820, Int.ofNat 318999766135988, Int.negSucc 6755068252412,
    Int.negSucc 501509619446891, Int.ofNat 545838637835323, Int.negSucc 57481593535129, Int.negSucc 505058053443374, Int.ofNat 658046982962338, Int.negSucc 304237733251422, Int.negSucc 247724825773560, Int.ofNat 554722954588076,
    Int.negSucc 401747156342668, Int.negSucc 37157279883493, Int.ofNat 378847169100297, Int.negSucc 360153324824798, Int.ofNat 51159947375840, Int.ofNat 236705729871938, Int.negSucc 263172293139521, Int.ofNat 60548682516607,
    Int.ofNat 146516841657101, Int.negSucc 172968994204627, Int.ofNat 36585250622186, Int.ofNat 94794927535953, Int.negSucc 101270008520135, Int.ofNat 13451571069621, Int.ofNat 61356251757462, Int.negSucc 56476973699927,
    Int.negSucc 2683142428820, Int.ofNat 42061087037051, Int.negSucc 26329513570578, Int.negSucc 11932971332273, Int.ofNat 25418535650186, Int.negSucc 7404168501841, Int.negSucc 12405227370793, Int.ofNat 12136376211025,
    Int.ofNat 568340059806, Int.negSucc 7488608895771, Int.ofNat 4551195798210, Int.ofNat 774196364993, Int.negSucc 3544965957647, Int.ofNat 3589562467167, Int.negSucc 638112392077, Int.negSucc 989595488120,
    Int.ofNat 1205762380035, Int.negSucc 1485193887366, Int.ofNat 589760188589, Int.negSucc 504950940283, Int.ofNat 122845129789, Int.negSucc 87858631432, Int.ofNat 14469211284, Int.negSucc 9174848929
],
  [
    Int.ofNat 11986376953161206660, Int.negSucc 23552382630151073702, Int.ofNat 21946867208352931663, Int.negSucc 18419438088318323454, Int.ofNat 12528105115336528747, Int.negSucc 4731927015138982982, Int.negSucc 3511066112664367913, Int.ofNat 10258063092294035496,
    Int.negSucc 13925522777740019885, Int.ofNat 13983084137642973089, Int.negSucc 11122567328871079873, Int.ofNat 6849248029122746501, Int.negSucc 2764548742185871064, Int.negSucc 61866346707301566, Int.ofNat 1346916401006496005, Int.negSucc 1442660077685409663,
    Int.ofNat 961155650898918528, Int.negSucc 422235660840339390, Int.ofNat 83390793378088293, Int.ofNat 36668986453476904, Int.negSucc 34152397219594774, Int.ofNat 4479391189646789, Int.ofNat 8553515870845764, Int.negSucc 4828720413497241,
    Int.negSucc 1691549403822669, Int.ofNat 3243230943925253, Int.negSucc 1076789091281651, Int.negSucc 824536826100933, Int.ofNat 850360337714396, Int.negSucc 8193470928508, Int.negSucc 324566003102513, Int.negSucc 83564773967163,
    Int.ofNat 553136672302059, Int.negSucc 495975130138647, Int.negSucc 44151203343521, Int.ofNat 567531796599505, Int.negSucc 635302870150764, Int.ofNat 223088327302132, Int.ofNat 318718291075291, Int.negSucc 563977331179130,
    Int.ofNat 351945171673441, Int.ofNat 97824084383442, Int.negSucc 401132825889778, Int.ofNat 334141292245726, Int.negSucc 7762735429067, Int.negSucc 257619371508312, Int.ofNat 249931454030940, Int.negSucc 33045434665360,
    Int.negSucc 161444958626261, Int.ofNat 165455020948617, Int.negSucc 19880662155482, Int.negSucc 103105168125428, Int.ofNat 96834407946942, Int.negSucc 3706547795842, Int.negSucc 65911775034938, Int.ofNat 53096179189727,
    Int.ofNat 8507501405599, Int.negSucc 44311544850235, Int.ofNat 23180213899204, Int.ofNat 16072660973068, Int.negSucc 24757295881405, Int.ofNat 4204487007992, Int.ofNat 12837042506060, Int.negSucc 10554281999848,
    Int.negSucc 762168554106, Int.ofNat 7293470116001, Int.negSucc 4961615235979, Int.negSucc 1302506266838, Int.ofNat 4386877638913, Int.negSucc 2563681506723, Int.ofNat 828703319351, Int.ofNat 886933370143,
    Int.negSucc 1723664404563, Int.ofNat 946396440411, Int.negSucc 916025759068, Int.ofNat 271993286086, Int.negSucc 208519294396, Int.ofNat 40514060865, Int.negSucc 26956480126, Int.ofNat 3614368232
]
]

private def bx_HH_3_r0_e0_p1 : List (List Int) := [
  [
    Int.negSucc 6175408658831859811, Int.ofNat 11569180616596502984, Int.negSucc 9175078792486367663, Int.ofNat 5156794122549087191, Int.ofNat 166377711244118407, Int.negSucc 5950932475307704283, Int.ofNat 10946459013092975028, Int.negSucc 13925522777740019885,
    Int.ofNat 14205852427773295422, Int.negSucc 11963776722342724262, Int.ofNat 8153095341864494633, Int.negSucc 4074990197970684339, Int.ofNat 838065459571461526, Int.ofNat 1014693455933474266, Int.negSucc 1560930951402373831, Int.ofNat 1276605801873599326,
    Int.negSucc 711047497908247187, Int.ofNat 242562618220057365, Int.negSucc 3724741827569888, Int.negSucc 50776888577216170, Int.ofNat 25454281261211844, Int.ofNat 2812083788813306, Int.negSucc 9421174553491024, Int.ofNat 2936464519594171,
    Int.ofNat 2835404350982904, Int.negSucc 3025441259469278, Int.ofNat 475215017360805, Int.ofNat 1051096718031333, Int.negSucc 716001701089230, Int.negSucc 137383466326536, Int.ofNat 301413128760302, Int.ofNat 191435858451845,
    Int.negSucc 591724384859403, Int.ofNat 419141209668079, Int.ofNat 161475714910960, Int.negSucc 623288386804823, Int.ofNat 591071863932294, Int.negSucc 123747243289736, Int.negSucc 392710604967477, Int.ofNat 560686753669796,
    Int.negSucc 285931908619218, Int.negSucc 165731572150384, Int.ofNat 418233370410677, Int.negSucc 296116333354450, Int.negSucc 42983794585029, Int.ofNat 276791492676828, Int.negSucc 228997998402550, Int.negSucc 720144900422,
    Int.ofNat 175464824767472, Int.negSucc 152745523280230, Int.negSucc 1013175848179, Int.ofNat 110814643040208, Int.negSucc 87889425014229, Int.negSucc 8043207814777, Int.ofNat 68719568218554, Int.negSucc 47005429425676,
    Int.negSucc 14859107933815, Int.ofNat 43862999097669, Int.negSucc 19041764591903, Int.negSucc 17620472492684, Int.ofNat 24033915354261, Int.negSucc 3090064096722, Int.negSucc 14071540000711, Int.ofNat 10625352759896,
    Int.ofNat 2520437947477, Int.negSucc 7940856999973, Int.ofNat 3639501333363, Int.ofNat 1750904575803, Int.negSucc 3674792820577, Int.ofNat 3228588260835, Int.negSucc 293050904390, Int.negSucc 1241237376393,
    Int.ofNat 1211543511867, Int.negSucc 1407749085743, Int.ofNat 525965295612, Int.negSucc 438917003580, Int.ofNat 101524674835, Int.negSucc 71352921043, Int.ofNat 11157700407, Int.negSucc 6978741848
],
  [
    Int.negSucc 605988665567812658, Int.ofNat 1853525571267741981, Int.negSucc 3702678767836731508, Int.ofNat 6491112588296306065, Int.negSucc 9687348080377054202, Int.ofNat 12516203067819187612, Int.negSucc 14143853182574122049, Int.ofNat 13983084137642973089,
    Int.negSucc 11963776722342724262, Int.ofNat 8602855616835150165, Int.negSucc 4811538109373447935, Int.ofNat 1529226296545995151, Int.ofNat 628573693750234673, Int.negSucc 1538171830383507940, Int.ofNat 1496580598686567467, Int.negSucc 989388902488542120,
    Int.ofNat 444134059072147548, Int.negSucc 89377893272961837, Int.negSucc 46982320754033277, Int.ofNat 48954890911911318, Int.negSucc 12716808273182983, Int.negSucc 8806496739763827, Int.ofNat 8598745227493351, Int.negSucc 565562533680222,
    Int.negSucc 3678851330177152, Int.ofNat 2487970357166182, Int.ofNat 177530286410844, Int.negSucc 1177489927863907, Int.ofNat 510794570755005, Int.ofNat 272472689029983, Int.negSucc 236880849828277, Int.negSucc 314051874256120,
    Int.ofNat 610063010106117, Int.negSucc 313381166557952, Int.negSucc 289428755454792, Int.ofNat 665725202090096, Int.negSucc 524293727147411, Int.ofNat 10378604296776, Int.ofNat 462809658856246, Int.negSucc 542074008851282,
    Int.ofNat 206661506509405, Int.ofNat 235222187608787, Int.negSucc 425968018500076, Int.ofNat 248333447595362, Int.ofNat 96402323849346, Int.negSucc 290688563298094, Int.ofNat 201668560539244, Int.ofNat 35799301193366,
    Int.negSucc 186782521689563, Int.ofNat 136642286154224, Int.ofNat 22288964455787, Int.negSucc 116732815053435, Int.ofNat 78548584738483, Int.ofNat 19932545522313, Int.negSucc 71683956014331, Int.ofNat 40939280840291,
    Int.ofNat 21488705480362, Int.negSucc 44898584381195, Int.ofNat 14699735059155, Int.ofNat 21913431135260, Int.negSucc 22819908095276, Int.negSucc 792949759872, Int.ofNat 14606773713365, Int.negSucc 8447364165158,
    Int.negSucc 3082944774089, Int.ofNat 7431200994263, Int.negSucc 3786856257097, Int.negSucc 2175854822533, Int.ofNat 4560722778328, Int.negSucc 2171595487455, Int.ofNat 317866103667, Int.ofNat 1056465135355,
    Int.negSucc 1742165705602, Int.ofNat 871264581096, Int.negSucc 811287155591, Int.ofNat 226719619870, Int.negSucc 169828338340, Int.ofNat 31125284301, Int.negSucc 20354000208, Int.ofNat 2561375815
],
  [
    Int.ofNat 5266876005146693839, Int.negSucc 10847132313713452738, Int.ofNat 11694062784142170715, Int.negSucc 12797213815071880890, Int.ofNat 13722831290170601888, Int.negSucc 13972641659262426408, Int.ofNat 13146780617828653244, Int.negSucc 11122567328871079873,
    Int.ofNat 8153095341864494633, Int.negSucc 4811538109373447935, Int.ofNat 1786828953604255120, Int.ofNat 376010368221419612, Int.negSucc 1462483135625665792, Int.ofNat 1615621313197089277, Int.negSucc 1208141926327038660, Int.ofNat 645137878104947374,
    Int.negSucc 204791305224483278, Int.negSucc 17440171099685424, Int.ofNat 65441650264866689, Int.negSucc 34545856349444978, Int.negSucc 538343182041971, Int.ofNat 11947321003388878, Int.negSucc 6049883287365913, Int.negSucc 1867812394276895,
    Int.ofNat 3980479185050306, Int.negSucc 1637143877497599, Int.negSucc 793598158226533, Int.ofNat 1162184812812720, Int.negSucc 249942288516194, Int.negSucc 369420665817900, Int.ofNat 125455759774470, Int.ofNat 437322785529573,
    Int.negSucc 591535748319294, Int.ofNat 173825273606012, Int.ofNat 420650930141326, Int.negSucc 683682236668639, Int.ofNat 427235214483964, Int.ofNat 116358985738180, Int.negSucc 523554644923596, Int.ofNat 501575641589755,
    Int.negSucc 111040264415702, Int.negSucc 304601467884173, Int.ofNat 421042926122086, Int.negSucc 186783005885966, Int.negSucc 153238296813236, Int.ofNat 297844740014808, Int.negSucc 165119937958569, Int.negSucc 75104394688917,
    Int.ofNat 194372884447633, Int.negSucc 114344638069859, Int.negSucc 46620694065558, Int.ofNat 120742811325389, Int.negSucc 64235804914580, Int.negSucc 33554393980349, Int.ofNat 72220690771550, Int.negSucc 31758993908363,
    Int.negSucc 28654479130126, Int.ofNat 42791056399584, Int.negSucc 8674382873833, Int.negSucc 23343807889123, Int.ofNat 20627958219991, Int.ofNat 2431905350454, Int.negSucc 15182664672446, Int.ofNat 8098250118831,
    Int.ofNat 4753361173021, Int.negSucc 8038321666851, Int.ofNat 2329448267436, Int.ofNat 2872221162651, Int.negSucc 3674229085052, Int.ofNat 2675172172836, Int.ofNat 121985461398, Int.negSucc 1502368169118,
    Int.ofNat 1188393442584, Int.negSucc 1292983237112, Int.ofNat 447574692220, Int.negSucc 361941945510, Int.ofNat 78362187728, Int.negSucc 53881894509, Int.ofNat 7861864812, Int.negSucc 4832807110
],
  [
    Int.negSucc 6718462496134181161, Int.ofNat 13456633309755572333, Int.negSucc 13453086274628872269, Int.ofNat 13253674275057743308, Int.negSucc 12625917690853417997, Int.ofNat 11364101723135290326, Int.negSucc 9393729298588544491, Int.ofNat 6849248029122746501,
    Int.negSucc 4074990197970684339, Int.ofNat 1529226296545995151, Int.ofNat 376010368221419612, Int.negSucc 1424693784572114769, Int.ofNat 1661582814563292727, Int.negSucc 1342524746307640916, Int.ofNat 803378145049323250, Int.negSucc 320488488420171865,
    Int.ofNat 30022778319252048, Int.ofNat 69582668779596967, Int.negSucc 56485479226121918, Int.ofNat 14228578571433075, Int.ofNat 10529780403233945, Int.negSucc 11431039647060942, Int.ofNat 2319139137645272, Int.ofNat 3795464628239872,
    Int.negSucc 3582739448185779, Int.ofNat 578339419855446, Int.ofNat 1254195167299429, Int.negSucc 976135902045263, Int.negSucc 36207385898787, Int.ofNat 401920291888833, Int.ofNat 32033633954213, Int.negSucc 545339457512173,
    Int.ofNat 527720037630004, Int.negSucc 6657930660795, Int.negSucc 541636846712043, Int.ofNat 667606426187992, Int.negSucc 302060054256628, Int.negSucc 246591627975537, Int.ofNat 564182463027713, Int.negSucc 436301090772334,
    Int.ofNat 5117229140923, Int.ofNat 364998575544834, Int.negSucc 397916003738598, Int.ofNat 114779674819705, Int.ofNat 206544993372249, Int.negSucc 293328927997057, Int.ofNat 120592661690608, Int.ofNat 112287135747878,
    Int.negSucc 194957572393926, Int.ofNat 87459923192348, Int.ofNat 69306454334837, Int.negSucc 120186758357165, Int.ofNat 48876045256610, Int.ofNat 45679054142338, Int.negSucc 71351474519518, Int.ofNat 22598340858168,
    Int.ofNat 34801214463925, Int.negSucc 41393304336231, Int.ofNat 3297172250757, Int.ofNat 26879929625738, Int.negSucc 18523955888680, Int.negSucc 6663543676665, Int.ofNat 15520700288910, Int.negSucc 5282915618258,
    Int.negSucc 5604284115602, Int.ofNat 7058291316481, Int.negSucc 2133743707172, Int.negSucc 3071926069173, Int.ofNat 4531744985708, Int.negSucc 1621419466230, Int.negSucc 278925373754, Int.ofNat 1206663442564,
    Int.negSucc 1713084465045, Int.ofNat 769782560498, Int.negSucc 685470764834, Int.ofNat 177491285938, Int.negSucc 129294121103, Int.ofNat 21969398208, Int.negSucc 14065655670, Int.ofNat 1627746442
],
  [
    Int.ofNat 5582885026112372039, Int.negSucc 11024906419679062141, Int.ofNat 10577788093304111081, Int.negSucc 9764262341228548561, Int.ofNat 8526506772383856185, Int.negSucc 6861827196279704693, Int.ofNat 4869548845472322899, Int.negSucc 2764548742185871064,
    Int.ofNat 838065459571461526, Int.ofNat 628573693750234673, Int.negSucc 1462483135625665792, Int.ofNat 1661582814563292727, Int.negSucc 1387161517216564760, Int.ofNat 889448131300653566, Int.negSucc 405113437986884406, Int.ofNat 78010609169561826,
    Int.ofNat 63382615350357793, Int.negSucc 73416102452574462, Int.ofNat 31614150693210978, Int.ofNat 4252451857024206, Int.negSucc 14651133202213681, Int.ofNat 7646508911890050, Int.ofNat 1563368850284494, Int.negSucc 4690449978804790,
    Int.ofNat 2505963464540777, Int.ofNat 491107353315892, Int.negSucc 1451260794415294, Int.ofNat 636465254102335, Int.ofNat 291436930529344, Int.negSucc 343536141046072, Int.negSucc 221872815005898, Int.ofNat 613211509414531,
    Int.negSucc 406363973464132, Int.negSucc 182627021174669, Int.ofNat 638795280886522, Int.negSucc 608386673325508, Int.ofNat 147896920156218, Int.ofNat 373890544930822, Int.negSucc 578470542048985, Int.ofNat 343890575621687,
    Int.ofNat 109317143821518, Int.negSucc 412732335242094, Int.ofNat 355509404503600, Int.negSucc 32153448485516, Int.negSucc 255265447517426, Int.ofNat 276834170048184, Int.negSucc 68124792280432, Int.negSucc 148956577134234,
    Int.ofNat 188683314903658, Int.negSucc 55020060640953, Int.negSucc 92302964006452, Int.ofNat 116336252504595, Int.negSucc 29148806116608, Int.negSucc 58507275443319, Int.ofNat 67519063991442, Int.negSucc 10528456111674,
    Int.negSucc 41224266579026, Int.ofNat 36711328954938, Int.ofNat 4273989084471, Int.negSucc 27412153813425, Int.ofNat 14478321447883, Int.ofNat 8571105644773, Int.negSucc 14937714533051, Int.ofNat 4409760778360,
    Int.ofNat 6874506114929, Int.negSucc 7450999443886, Int.ofNat 641078703160, Int.ofNat 3966555127154, Int.negSucc 3439588311046, Int.ofNat 1908253709733, Int.ofNat 566398489923, Int.negSucc 1724561831149,
    Int.ofNat 1121647752269, Int.negSucc 1138137337080, Int.ofNat 359531394650, Int.negSucc 280369371096, Int.ofNat 55852440820, Int.negSucc 37420685161, Int.ofNat 4993170333, Int.negSucc 3006251238
],
  [
    Int.negSucc 3285943463117342383, Int.ofNat 6400849802707976367, Int.negSucc 5889221803925790790, Int.ofNat 5048548991376723722, Int.negSucc 3918612256006886394, Int.ofNat 2587402698547610440, Int.negSucc 1199172390400877232, Int.negSucc 61866346707301566,
    Int.ofNat 1014693455933474266, Int.negSucc 1538171830383507940, Int.ofNat 1615621313197089277, Int.negSucc 1342524746307640916, Int.ofNat 889448131300653566, Int.negSucc 436018827018705204, Int.ofNat 107860268936958902, Int.ofNat 54308354249621894,
    Int.negSucc 83547255397350167, Int.ofNat 47157870198081568, Int.negSucc 4706443019722806, Int.negSucc 14991600730940393, Int.ofNat 12566214636153451, Int.negSucc 2165609902776270, Int.negSucc 4410111166370094, Int.ofNat 4287253122634455,
    Int.negSucc 991960782125437, Int.negSucc 1321128224443468, Int.ofNat 1321283429200864, Int.negSucc 201603579847646, Int.negSucc 456207983819534, Int.ofNat 189516259253561, Int.ofNat 414732694138455, Int.negSucc 616755389818586,
    Int.ofNat 229280588659054, Int.ofNat 373399980012170, Int.negSucc 691904959235869, Int.ofNat 499298416794745, Int.ofNat 25365685162148, Int.negSucc 482170264366414, Int.ofNat 554708788509038, Int.negSucc 224674110504487,
    Int.negSucc 221869644118211, Int.ofNat 437054846963979, Int.negSucc 289179178951004, Int.negSucc 55669121093139, Int.ofNat 290814343881441, Int.negSucc 243424753267192, Int.ofNat 9516814599542, Int.ofNat 177855163114028,
    Int.negSucc 171473443270605, Int.ofNat 18646956928648, Int.ofNat 110431969489768, Int.negSucc 105326956500731, Int.ofNat 8527538807091, Int.ofNat 67566119072463, Int.negSucc 60689514668042, Int.negSucc 1127476720842,
    Int.ofNat 44924025549627, Int.negSucc 31814724196548, Int.negSucc 9969755218558, Int.ofNat 28955387055585, Int.negSucc 11327303997040, Int.negSucc 12450304853243, Int.ofNat 14715278701862, Int.negSucc 1128206923405,
    Int.negSucc 7828176657274, Int.ofNat 5907504717385, Int.negSucc 57824694255, Int.negSucc 3802791803061, Int.ofNat 4168515323811, Int.negSucc 924726109539, Int.negSucc 901693752191, Int.ofNat 1300508388313,
    Int.negSucc 1615347049367, Int.ofNat 644503159245, Int.negSucc 546373256836, Int.ofNat 128902653325, Int.negSucc 90933802271, Int.ofNat 14043278132, Int.negSucc 8771127374, Int.ofNat 910715491
],
  [
    Int.ofNat 1137501359676572109, Int.negSucc 2150259829663440439, Int.ofNat 1787832819650968889, Int.negSucc 1224954300246629512, Int.ofNat 527781320689238018, Int.ofNat 208716454295919127, Int.negSucc 870534085913319782, Int.ofNat 1346916401006496005,
    Int.negSucc 1560930951402373831, Int.ofNat 1496580598686567467, Int.negSucc 1208141926327038660, Int.ofNat 803378145049323250, Int.negSucc 405113437986884406, Int.ofNat 107860268936958902, Int.ofNat 50190373190847900, Int.negSucc 87875911920172700,
    Int.ofNat 57572847058481278, Int.negSucc 13126069457918245, Int.negSucc 13271578311082660, Int.ofNat 16070586042623751, Int.negSucc 6314239163907001, Int.negSucc 2862645156338811, Int.ofNat 5376424274390832, Int.negSucc 2758451935536071,
    Int.negSucc 531909765126431, Int.ofNat 1693994343205569, Int.negSucc 891498472117383, Int.negSucc 219363944759338, Int.ofNat 473028284397761, Int.ofNat 46885542176474, Int.negSucc 571257196270495, Int.ofNat 535441271632847,
    Int.negSucc 4113354470387, Int.negSucc 545518297618124, Int.ofNat 686932918479860, Int.negSucc 341971862549102, Int.negSucc 206522325818644, Int.ofNat 559875959620270, Int.negSucc 490379752569905, Int.ofNat 85031098079270,
    Int.ofNat 324379054998770, Int.negSucc 434074382872004, Int.ofNat 202999604866873, Int.ofNat 143193430510339, Int.negSucc 310738702477942, Int.ofNat 195570439366747, Int.ofNat 50932575392521, Int.negSucc 199017712289807,
    Int.ofNat 145564425728451, Int.ofNat 19771171315880, Int.negSucc 124536181498091, Int.ofNat 90360613310972, Int.ofNat 14074462776690, Int.negSucc 75485043276843, Int.ofNat 50981716856016, Int.ofNat 14434744303411,
    Int.negSucc 48348091885886, Int.ofNat 24191694744649, Int.ofNat 17894876089260, Int.negSucc 27711274730718, Int.ofNat 5507088200970, Int.ofNat 14121164252736, Int.negSucc 12563726257440, Int.negSucc 242063343366,
    Int.ofNat 8303635041965, Int.negSucc 5896929051282, Int.negSucc 1271555459957, Int.ofNat 4786591250062, Int.negSucc 2889369869638, Int.ofNat 952996927298, Int.ofNat 979656325239, Int.negSucc 1855230744716,
    Int.ofNat 1003202363687, Int.negSucc 947772141150, Int.ofNat 268952927394, Int.negSucc 201426532304, Int.ofNat 36205442432, Int.negSucc 23549064724, Int.ofNat 2804409892, Int.negSucc 1648374011
],
  [
    Int.ofNat 179813983585876781, Int.negSucc 419528793122478237, Int.ofNat 587916901991885701, Int.negSucc 831691337111353674, Int.ofNat 1099235384892033846, Int.negSucc 1327880439939551403, Int.ofNat 1456627485257135481, Int.negSucc 1442660077685409663,
    Int.ofNat 1276605801873599326, Int.negSucc 989388902488542120, Int.ofNat 645137878104947374, Int.negSucc 320488488420171865, Int.ofNat 78010609169561826, Int.ofNat 54308354249621894, Int.negSucc 87875911920172700, Int.ofNat 61198663192746381,
    Int.negSucc 18141143242877519, Int.negSucc 11184597753324028, Int.ofNat 18002066814032079, Int.negSucc 9865140306705697, Int.negSucc 687047203120342, Int.ofNat 5628165722755618, Int.negSucc 4343806389495623, Int.ofNat 690875881189164,
    Int.ofNat 1605299547140519, Int.negSucc 1522497900358402, Int.ofNat 291013581835145, Int.ofNat 505928812419466, Int.negSucc 323083240351627, Int.negSucc 314621559000080, Int.ofNat 642725367884762, Int.negSucc 360625912876602,
    Int.negSucc 243639222888245, Int.ofNat 666571126112275, Int.negSucc 608091721266271, Int.ofNat 141916319075343, Int.ofNat 376084282672460, Int.negSucc 589575777191215, Int.ofNat 379765944783407, Int.ofNat 67803410161190,
    Int.negSucc 403556562451157, Int.ofNat 395608205455527, Int.negSucc 96756574490223, Int.negSucc 222932756042614, Int.ofNat 307479755790298, Int.negSucc 130904800151936, Int.negSucc 110575231556800, Int.ofNat 206043373852390,
    Int.negSucc 107660018885613, Int.negSucc 58524645136077, Int.ofNat 130197013248394, Int.negSucc 67276975719419, Int.negSucc 36123214889628, Int.ofNat 77315205055681, Int.negSucc 37376977147235, Int.negSucc 26411428036963,
    Int.ofNat 47363263159937, Int.negSucc 15544521535985, Int.negSucc 22498058195371, Int.ofNat 26015911963449, Int.negSucc 1566401567567, Int.negSucc 16597704892878, Int.ofNat 11471969244678, Int.ofNat 3508984476462,
    Int.negSucc 9065178530880, Int.ofNat 3845155993894, Int.ofNat 2208376581787, Int.negSucc 4140842575233, Int.ofNat 3379245904418, Int.negSucc 139706301883, Int.negSucc 1463339286594, Int.ofNat 1305151269133,
    Int.negSucc 1438896765340, Int.ofNat 503688198860, Int.negSucc 405172736244, Int.ofNat 85456456132, Int.negSucc 58166900348, Int.ofNat 7970363125, Int.negSucc 4840234169, Int.ofNat 436876019
]
]

private def bx_HH_3_r0_e0_p2 : List (List Int) := [
  [
    Int.negSucc 631050308607798557, Int.ofNat 1274074192638541640, Int.negSucc 1303386260265596892, Int.ofNat 1331638114254111212, Int.negSucc 1332927814916503465, Int.ofNat 1280892755391224035, Int.negSucc 1157483180277965432, Int.ofNat 961155650898918528,
    Int.negSucc 711047497908247187, Int.ofNat 444134059072147548, Int.negSucc 204791305224483278, Int.ofNat 30022778319252048, Int.ofNat 63382615350357793, Int.negSucc 83547255397350167, Int.ofNat 57572847058481278, Int.negSucc 18141143242877519,
    Int.negSucc 10286460078459730, Int.ofNat 18764998239354929, Int.negSucc 12172030438900717, Int.ofNat 1316022344871839, Int.ofNat 5305740358188985, Int.negSucc 5474616003749726, Int.ofNat 2010090291504613, Int.ofNat 1121399762270108,
    Int.negSucc 1915268378593660, Int.ofNat 905422764022345, Int.ofNat 278747708331386, Int.negSucc 560528845974211, Int.ofNat 33447728280147, Int.ofNat 546441718850469, Int.negSucc 594259373208756, Int.ofNat 106555179323327,
    Int.ofNat 477385257555649, Int.negSucc 711178524153590, Int.ofNat 455467562434154, Int.ofNat 79817853424639, Int.negSucc 511310699263044, Int.ofNat 561368525340924, Int.negSucc 230887968088691, Int.negSucc 216246789318639,
    Int.ofNat 447305853234146, Int.negSucc 321830484837516, Int.negSucc 17907881382462, Int.ofNat 284206103864009, Int.negSucc 279365535697029, Int.ofNat 56218776917714, Int.ofNat 160806979959149, Int.negSucc 198087325267088,
    Int.ofNat 62886919794554, Int.ofNat 92584548499760, Int.negSucc 127161880673093, Int.ofNat 41442899152729, Int.ofNat 55783745692584, Int.negSucc 75839881651637, Int.ofNat 22168763219170, Int.ofNat 37545718932640,
    Int.negSucc 45437313358838, Int.ofNat 5807136493252, Int.ofNat 28643264063252, Int.negSucc 22389667113479, Int.negSucc 5146316013110, Int.ofNat 17327321009846, Int.negSucc 7699204635825, Int.negSucc 5131860432784,
    Int.ofNat 8382425241363, Int.negSucc 3295339409897, Int.negSucc 3086555134759, Int.ofNat 5048726173040, Int.negSucc 2006766279928, Int.negSucc 99738983791, Int.ofNat 1289268661885, Int.negSucc 1850066831775,
    Int.ofNat 836230890714, Int.negSucc 735363094075, Int.ofNat 184176222787, Int.negSucc 132025365125, Int.ofNat 20912134601, Int.negSucc 13160753131, Int.ofNat 1355662372, Int.negSucc 775550584
],
  [
    Int.ofNat 544957338308406364, Int.negSucc 1080099081922474685, Int.ofNat 1048428274916442276, Int.negSucc 989246295249522059, Int.ofNat 896253949440485138, Int.negSucc 766457609096229698, Int.ofNat 603995206610987462, Int.negSucc 422235660840339390,
    Int.ofNat 242562618220057365, Int.negSucc 89377893272961837, Int.negSucc 17440171099685424, Int.ofNat 69582668779596967, Int.negSucc 73416102452574462, Int.ofNat 47157870198081568, Int.negSucc 13126069457918245, Int.negSucc 11184597753324028,
    Int.ofNat 18764998239354929, Int.negSucc 12959252210209663, Int.ofNat 2491866018935998, Int.ofNat 4852982469790894, Int.negSucc 6119557882017595, Int.ofNat 3117194243377049, Int.ofNat 453295985791529, Int.negSucc 2039808411053113,
    Int.ofNat 1461314881642009, Int.negSucc 118327604726372, Int.negSucc 611110485855043, Int.ofNat 360565861277991, Int.ofNat 309471368119618, Int.negSucc 660942718442234, Int.ofNat 408119213470286, Int.ofNat 192480993324381,
    Int.negSucc 652506074626704, Int.ofNat 655944364841248, Int.negSucc 235858131817692, Int.negSucc 300039457700518, Int.ofNat 590106803524142, Int.negSucc 468311893440144, Int.ofNat 52348970189906, Int.ofNat 346036772755175,
    Int.negSucc 445790040658708, Int.ofNat 214061382190508, Int.ofNat 134114506919881, Int.negSucc 320219325089894, Int.ofNat 224575273264372, Int.ofNat 25600983192482, Int.negSucc 199029527968905, Int.ofNat 172708885285720,
    Int.negSucc 10769394296664, Int.negSucc 120581396309187, Int.ofNat 113831685457344, Int.negSucc 9882269408618, Int.negSucc 72210224367895, Int.ofNat 67167285818424, Int.negSucc 3781243640782, Int.negSucc 46078650314202,
    Int.ofNat 38295096748683, Int.ofNat 5250026512320, Int.negSucc 30276486776539, Int.ofNat 16852636010537, Int.ofNat 9024795265319, Int.negSucc 17267315023426, Int.ofNat 5676051453031, Int.ofNat 7593207937335,
    Int.negSucc 8606048275159, Int.ofNat 1022022362849, Int.ofNat 4231180359468, Int.negSucc 3882982550198, Int.ofNat 2167842338105, Int.ofNat 624591655638, Int.negSucc 1863414223276, Int.ofNat 1203058250278,
    Int.negSucc 1191184823629, Int.ofNat 360772107260, Int.negSucc 274721335390, Int.ofNat 50626783986, Int.negSucc 33142771507, Int.ofNat 3906680584, Int.negSucc 2299679801, Int.ofNat 172712197
],
  [
    Int.negSucc 290706685045912410, Int.ofNat 568805363732243966, Int.negSucc 531137573545499576, Int.ofNat 469316936557020765, Int.negSucc 386075898765010929, Int.ofNat 287213029770931935, Int.negSucc 182187660219609558, Int.ofNat 83390793378088293,
    Int.negSucc 3724741827569888, Int.negSucc 46982320754033277, Int.ofNat 65441650264866689, Int.negSucc 56485479226121918, Int.ofNat 31614150693210978, Int.negSucc 4706443019722806, Int.negSucc 13271578311082660, Int.ofNat 18002066814032079,
    Int.negSucc 12172030438900717, Int.ofNat 2491866018935998, Int.ofNat 4650635647766476, Int.negSucc 6388935882297165, Int.ofNat 3830320365737217, Int.negSucc 153734301237577, Int.negSucc 1974866305100512, Int.ofNat 1866457207029159,
    Int.negSucc 554219474112218, Int.negSucc 503826485875651, Int.ofNat 591870359180393, Int.ofNat 19096765787612, Int.negSucc 586753909407132, Int.ofNat 604269766124998, Int.negSucc 110652603207674, Int.negSucc 475078043181474,
    Int.ofNat 723600173673984, Int.negSucc 496541705130766, Int.negSucc 22524348836728, Int.ofNat 481000822019245, Int.negSucc 590772682806756, Int.ofNat 314290601917086, Int.ofNat 133425908893425, Int.negSucc 433384306868035,
    Int.ofNat 391216312244163, Int.negSucc 81382257792735, Int.negSucc 234164358138816, Int.ofNat 319969662651366, Int.negSucc 145753143860656, Int.negSucc 103809703548190, Int.ofNat 215172943776216, Int.negSucc 129993234364362,
    Int.negSucc 40986721603641, Int.ofNat 135813494536865, Int.negSucc 89524177526899, Int.negSucc 20571070789016, Int.ofNat 80973023362964, Int.negSucc 53890963305205, Int.negSucc 13482735192952, Int.ofNat 50551133234838,
    Int.negSucc 29855393607930, Int.negSucc 14644037540585, Int.ofNat 32044028916177, Int.negSucc 11065568898029, Int.negSucc 14813635472733, Int.ofNat 16394064537569, Int.negSucc 882609630454, Int.negSucc 8985760359439,
    Int.ofNat 6636954073140, Int.ofNat 62089617620, Int.negSucc 4349965491150, Int.ofNat 4525192645231, Int.negSucc 879872728469, Int.negSucc 1092947122102, Int.ofNat 1429753406298, Int.negSucc 1689110496649,
    Int.ofNat 637357773612, Int.negSucc 521940089964, Int.ofNat 112926621494, Int.negSucc 77267557312, Int.ofNat 10461585156, Int.negSucc 6351239377, Int.ofNat 541848749, Int.negSucc 300847353
],
  [
    Int.ofNat 91381514793202264, Int.negSucc 175134744088620283, Int.ofNat 153032430339433468, Int.negSucc 118876246566590178, Int.ofNat 76786368903085403, Int.negSucc 32459950332784761, Int.negSucc 7471502567543461, Int.ofNat 36668986453476904,
    Int.negSucc 50776888577216170, Int.ofNat 48954890911911318, Int.negSucc 34545856349444978, Int.ofNat 14228578571433075, Int.ofNat 4252451857024206, Int.negSucc 14991600730940393, Int.ofNat 16070586042623751, Int.negSucc 9865140306705697,
    Int.ofNat 1316022344871839, Int.ofNat 4852982469790894, Int.negSucc 6388935882297165, Int.ofNat 4075841676289491, Int.negSucc 507876459063965, Int.negSucc 1858680045912432, Int.ofNat 2106179947100678, Int.negSucc 927997847670970,
    Int.negSucc 316397888036598, Int.ofNat 706857075244308, Int.negSucc 249086696242014, Int.negSucc 425183651113692, Int.ofNat 685654011193652, Int.negSucc 365431562870157, Int.negSucc 239489472113597, Int.ofNat 676885831513731,
    Int.negSucc 664579384473181, Int.ofNat 248967352562677, Int.ofNat 281664382555843, Int.negSucc 592281458027961, Int.ofNat 506751693473063, Int.negSucc 115999065045461, Int.negSucc 301812828708308, Int.ofNat 465016958917055,
    Int.negSucc 287389118574823, Int.negSucc 60495985294701, Int.ofNat 306122472824496, Int.negSucc 283209979578107, Int.ofNat 51210987091826, Int.ofNat 169971418247231, Int.negSucc 209275257418711, Int.ofNat 74605183650880,
    Int.ofNat 88908129041296, Int.negSucc 138411482158547, Int.ofNat 57533241940027, Int.ofNat 50293213258392, Int.negSucc 83744033315806, Int.ofNat 35087971591886, Int.ofNat 31032788539231, Int.negSucc 51436974886377,
    Int.ofNat 17339506142297, Int.ofNat 24797212572564, Int.negSucc 29165927542642, Int.ofNat 2557077383411, Int.ofNat 17262685295998, Int.negSucc 13156520512590, Int.negSucc 1692284807390, Int.ofNat 9741654709791,
    Int.negSucc 6061340469110, Int.negSucc 2020509208800, Int.ofNat 5448390276090, Int.negSucc 2950718822911, Int.ofNat 680687693810, Int.ofNat 1227102821230, Int.negSucc 2016713376731, Int.ofNat 1002169216639,
    Int.negSucc 899392221958, Int.ofNat 231460316327, Int.negSucc 166557746366, Int.ofNat 26035175264, Int.negSucc 16346801470, Int.ofNat 1587781164, Int.negSucc 903435487, Int.ofNat 52799418
],
  [
    Int.negSucc 3262693990189367, Int.ofNat 3923978039793832, Int.ofNat 3318152913786422, Int.negSucc 13574785873183647, Int.ofNat 24401508345564799, Int.negSucc 32966881817457750, Int.ofNat 36720639603552384, Int.negSucc 34152397219594774,
    Int.ofNat 25454281261211844, Int.negSucc 12716808273182983, Int.negSucc 538343182041971, Int.ofNat 10529780403233945, Int.negSucc 14651133202213681, Int.ofNat 12566214636153451, Int.negSucc 6314239163907001, Int.negSucc 687047203120342,
    Int.ofNat 5305740358188985, Int.negSucc 6119557882017595, Int.ofNat 3830320365737217, Int.negSucc 507876459063965, Int.negSucc 1807475270354610, Int.ofNat 2211364351959005, Int.negSucc 1171095315710158, Int.negSucc 134802743736417,
    Int.ofNat 740040673195710, Int.negSucc 452669980111768, Int.negSucc 235390171619684, Int.ofNat 676877263612712, Int.negSucc 546207849527590, Int.negSucc 1858722938371, Int.ofNat 549481746568788, Int.negSucc 735617021724445,
    Int.ofNat 469523576796796, Int.ofNat 48265312249581, Int.negSucc 492633978284438, Int.ofNat 603191076517164, Int.negSucc 339401419843770, Int.negSucc 100918206770644, Int.ofNat 423933920874683, Int.negSucc 426357371161978,
    Int.ofNat 141597663743578, Int.ofNat 193659699197193, Int.negSucc 334915926981309, Int.ofNat 207334355002047, Int.ofNat 49938823382103, Int.negSucc 213792784563751, Int.ofNat 175782542529897, Int.negSucc 9451014306061,
    Int.negSucc 125305818486540, Int.ofNat 123647721987393, Int.negSucc 17816393268462, Int.negSucc 73203781178444, Int.ofNat 75417261984817, Int.negSucc 12744555470380, Int.negSucc 43926697842712, Int.ofNat 45820726588625,
    Int.negSucc 3990222862931, Int.negSucc 30145848768898, Int.ofNat 24758467388696, Int.ofNat 3886018287296, Int.negSucc 19789608139801, Int.ofNat 10490057456185, Int.ofNat 6134573098984, Int.negSucc 10303412066942,
    Int.ofNat 3145061659808, Int.ofNat 3426472450832, Int.negSucc 4617753107333, Int.ofNat 3173157584584, Int.ofNat 287459789746, Int.negSucc 1835709735730, Int.ofNat 1368699999337, Int.negSucc 1390109060865,
    Int.ofNat 433976258252, Int.negSucc 331202349742, Int.ofNat 60182328519, Int.negSucc 39214117938, Int.ofNat 4349736631, Int.negSucc 2540538680, Int.ofNat 167942939, Int.negSucc 90257919
],
  [
    Int.negSucc 10796631864566455, Int.ofNat 21736073794682848, Int.negSucc 21955208790341334, Int.ofNat 21679456311932336, Int.negSucc 20174110818285111, Int.ofNat 16816574699165578, Int.negSucc 11423220574666873, Int.ofNat 4479391189646789,
    Int.ofNat 2812083788813306, Int.negSucc 8806496739763827, Int.ofNat 11947321003388878, Int.negSucc 11431039647060942, Int.ofNat 7646508911890050, Int.negSucc 2165609902776270, Int.negSucc 2862645156338811, Int.ofNat 5628165722755618,
    Int.negSucc 5474616003749726, Int.ofNat 3117194243377049, Int.negSucc 153734301237577, Int.negSucc 1858680045912432, Int.ofNat 2211364351959005, Int.negSucc 1252603898632002, Int.negSucc 26699230804250, Int.ofNat 733859533986307,
    Int.negSucc 581287251682724, Int.negSucc 73487600608007, Int.ofNat 619795798930662, Int.negSucc 655418968082511, Int.ofNat 200842592228592, Int.ofNat 390216434437690, Int.negSucc 728661671304313, Int.ofNat 625299915531801,
    Int.negSucc 174652925739414, Int.negSucc 334158438395646, Int.ofNat 608091302713245, Int.negSucc 504719996061865, Int.ofNat 115579869424279, Int.ofNat 296614632640189, Int.negSucc 473096599440589, Int.ofNat 320229134747257,
    Int.ofNat 22619416604762, Int.negSucc 292941639306842, Int.ofNat 312634213683950, Int.negSucc 104207770106752, Int.negSucc 140210439983536, Int.ofNat 225901960090695, Int.negSucc 120431009480585, Int.negSucc 53517523164624,
    Int.ofNat 144365935830236, Int.negSucc 94538247375658, Int.negSucc 21207359326308, Int.ofNat 86855431004777, Int.negSucc 60490484966551, Int.negSucc 9947484946803, Int.ofNat 52723633746270, Int.negSucc 36914620348275,
    Int.negSucc 9791413628246, Int.ofNat 34884472309978, Int.negSucc 17430800971540, Int.negSucc 12543965168621, Int.ofNat 19464031685628, Int.negSucc 4656788958889, Int.negSucc 8399855621302, Int.ofNat 8792603459259,
    Int.negSucc 1770751557306, Int.negSucc 4409067598690, Int.ofNat 5371628195408, Int.negSucc 1486476167066, Int.negSucc 792508576870, Int.ofNat 1540505780532, Int.negSucc 1889398898198, Int.ofNat 738866754361,
    Int.negSucc 605251468869, Int.ofNat 129051020509, Int.negSucc 87642008041, Int.ofNat 11146484094, Int.negSucc 6695859560, Int.ofNat 501600984, Int.negSucc 275158369, Int.ofNat 11101382
],
  [
    Int.ofNat 1994563640652661, Int.negSucc 3676868245583072, Int.ofNat 2723669344906046, Int.negSucc 1107100068790090, Int.negSucc 1128620121460678, Int.ofNat 3786857205738850, Int.negSucc 6459502679763377, Int.ofNat 8553515870845764,
    Int.negSucc 9421174553491024, Int.ofNat 8598745227493351, Int.negSucc 6049883287365913, Int.ofNat 2319139137645272, Int.ofNat 1563368850284494, Int.negSucc 4410111166370094, Int.ofNat 5376424274390832, Int.negSucc 4343806389495623,
    Int.ofNat 2010090291504613, Int.ofNat 453295985791529, Int.negSucc 1974866305100512, Int.ofNat 2106179947100678, Int.negSucc 1171095315710158, Int.negSucc 26699230804250, Int.ofNat 725074324516409, Int.negSucc 641165719321110,
    Int.ofNat 33611930425685, Int.ofNat 556239782403476, Int.negSucc 705411660733707, Int.ofNat 351024769511102, Int.ofNat 238018702362561, Int.negSucc 674948017220821, Int.ofNat 714040183334666, Int.negSucc 360320774728869,
    Int.negSucc 160120967968091, Int.ofNat 546375275810364, Int.negSucc 597980822725338, Int.ofNat 307684216543785, Int.ofNat 128043780232428, Int.negSucc 435031878288543, Int.ofNat 436984040460168, Int.negSucc 159433362522173,
    Int.negSucc 180316992634824, Int.ofNat 342203863554826, Int.negSucc 240548992381264, Int.negSucc 13822336323934, Int.ofNat 207491194612703, Int.negSucc 204562383662374, Int.ofNat 48221474087250, Int.ofNat 108862514449837,
    Int.negSucc 143252385328868, Int.ofNat 52687738348874, Int.ofNat 58368951651320, Int.negSucc 89379185853838, Int.ofNat 36323776696679, Int.ofNat 32113868925266, Int.negSucc 54413917165506, Int.ofNat 21951344863809,
    Int.ofNat 22934436883913, Int.negSucc 32960359895375, Int.ofNat 7586102094720, Int.ofNat 17018077368661, Int.negSucc 17029096466395, Int.ofNat 897571661996, Int.ofNat 10690012466422, Int.negSucc 8093710712276,
    Int.negSucc 1186736656081, Int.ofNat 5734010524787, Int.negSucc 3687837651817, Int.ofNat 1241114715661, Int.ofNat 1222263038269, Int.negSucc 2169545920482, Int.ofNat 1128208291486, Int.negSucc 1010290807119,
    Int.ofNat 256113335879, Int.negSucc 182300997997, Int.ofNat 26722933049, Int.negSucc 16549196363, Int.ofNat 1408387351, Int.negSucc 789438356, Int.ofNat 35885354, Int.negSucc 18621508
],
  [
    Int.ofNat 3013210649359539, Int.negSucc 6104000806101216, Int.ofNat 6312241154381463, Int.negSucc 6570666441423644, Int.ofNat 6742654191624066, Int.negSucc 6639308557366299, Int.ofNat 6054527864058477, Int.negSucc 4828720413497241,
    Int.ofNat 2936464519594171, Int.negSucc 565562533680222, Int.negSucc 1867812394276895, Int.ofNat 3795464628239872, Int.negSucc 4690449978804790, Int.ofNat 4287253122634455, Int.negSucc 2758451935536071, Int.ofNat 690875881189164,
    Int.ofNat 1121399762270108, Int.negSucc 2039808411053113, Int.ofNat 1866457207029159, Int.negSucc 927997847670970, Int.negSucc 134802743736417, Int.ofNat 733859533986307, Int.negSucc 641165719321110, Int.ofNat 72460722247353,
    Int.ofNat 516334458231480, Int.negSucc 723828360828273, Int.ofNat 446152326483268, Int.ofNat 113302068514447, Int.negSucc 605278883060775, Int.ofNat 751336178623425, Int.negSucc 497935026810215, Int.ofNat 4927485575005,
    Int.ofNat 448700609006308, Int.negSucc 626065008233811, Int.ofNat 453644146717223, Int.negSucc 48361674202697, Int.negSucc 338302188528810, Int.ofNat 480308841424250, Int.negSucc 313539563996901, Int.negSucc 27991960844789,
    Int.ofNat 298519890947112, Int.negSucc 325261248926883, Int.ofNat 126144299461742, Int.ofNat 125022093006440, Int.negSucc 235580463652756, Int.ofNat 148036763389363, Int.ofNat 29467854833950, Int.negSucc 143143585018978,
    Int.ofNat 118619163450628, Int.negSucc 4014381792716, Int.negSucc 83716805975502, Int.ofNat 77345747691010, Int.negSucc 9089577175391, Int.negSucc 47612188059409, Int.ofNat 48583346165677, Int.negSucc 5975278728507,
    Int.negSucc 31363869069355, Int.ofNat 28960553619412, Int.ofNat 1526537301025, Int.negSucc 21722513784630, Int.ofNat 13553179593184, Int.ofNat 5340266721798, Int.negSucc 11590310657335, Int.ofNat 4645167257750,
    Int.ofNat 2982527617934, Int.negSucc 5255594089554, Int.ofNat 3873996259033, Int.ofNat 125795701320, Int.negSucc 1895957606210, Int.ofNat 1510517310543, Int.negSucc 1525061576855, Int.ofNat 468640148398,
    Int.negSucc 352254582748, Int.ofNat 59919666232, Int.negSucc 38364445393, Int.ofNat 3720884023, Int.negSucc 2133824347, Int.ofNat 109457557, Int.negSucc 57748489, Int.ofNat 1204422
]
]

private def bx_HH_3_r0_e0_p3 : List (List Int) := [
  [
    Int.negSucc 1489895538839503, Int.ofNat 2896988434651744, Int.negSucc 2642985461301879, Int.ofNat 2192733216736534, Int.negSucc 1523312288130942, Int.ofNat 621476098937140, Int.ofNat 481085205068010, Int.negSucc 1691549403822669,
    Int.ofNat 2835404350982904, Int.negSucc 3678851330177152, Int.ofNat 3980479185050306, Int.negSucc 3582739448185779, Int.ofNat 2505963464540777, Int.negSucc 991960782125437, Int.negSucc 531909765126431, Int.ofNat 1605299547140519,
    Int.negSucc 1915268378593660, Int.ofNat 1461314881642009, Int.negSucc 554219474112218, Int.negSucc 316397888036598, Int.ofNat 740040673195710, Int.negSucc 581287251682724, Int.ofNat 33611930425685, Int.ofNat 516334458231480,
    Int.negSucc 729498440855123, Int.ofNat 491672221195122, Int.ofNat 35126795992545, Int.negSucc 544638853433824, Int.ofNat 762118149952078, Int.negSucc 589813234677272, Int.ofNat 141793518664210, Int.ofNat 342021793780164,
    Int.negSucc 613646822893178, Int.ofNat 549820771790699, Int.negSucc 207181508527820, Int.negSucc 212737660903608, Int.ofNat 465805498549645, Int.negSucc 419638895471411, Int.ofNat 129328291718381, Int.ofNat 201524777573014,
    Int.negSucc 351246833282028, Int.ofNat 245505361014253, Int.ofNat 6034742486984, Int.negSucc 207303023571224, Int.ofNat 219521590494685, Int.negSucc 69093243102502, Int.negSucc 97368700116919, Int.ofNat 152489750581403,
    Int.negSucc 76586308782951, Int.negSucc 42286288116451, Int.ofNat 95794611213834, Int.negSucc 55723768943984, Int.negSucc 18946079500621, Int.ofNat 57141741318560, Int.negSucc 36679678006048, Int.negSucc 11481126961749,
    Int.ofNat 37283082312523, Int.negSucc 19688792412590, Int.negSucc 12512355668951, Int.ofNat 21706429448655, Int.negSucc 6655030605597, Int.negSucc 8582760727544, Int.ofNat 10432152987823, Int.negSucc 2773468167336,
    Int.negSucc 4744822765269, Int.ofNat 6049453274714, Int.negSucc 1812504845906, Int.negSucc 739615715690, Int.ofNat 1690624759036, Int.negSucc 2045913910697, Int.ofNat 785877223925, Int.negSucc 630367414662,
    Int.ofNat 125549848520, Int.negSucc 83404105406, Int.ofNat 9255743984, Int.negSucc 5438472576, Int.ofNat 315455657, Int.negSucc 169311800, Int.ofNat 3964558, Int.negSucc 1981746
],
  [
    Int.negSucc 961550762538232, Int.ofNat 1979333986949836, Int.negSucc 2138821460601055, Int.ofNat 2386718943943850, Int.negSucc 2684888515172297, Int.ofNat 2981799409988675, Int.negSucc 3197574146980763, Int.ofNat 3243230943925253,
    Int.negSucc 3025441259469278, Int.ofNat 2487970357166182, Int.negSucc 1637143877497599, Int.ofNat 578339419855446, Int.ofNat 491107353315892, Int.negSucc 1321128224443468, Int.ofNat 1693994343205569, Int.negSucc 1522497900358402,
    Int.ofNat 905422764022345, Int.negSucc 118327604726372, Int.negSucc 503826485875651, Int.ofNat 706857075244308, Int.negSucc 452669980111768, Int.negSucc 73487600608007, Int.ofNat 556239782403476, Int.negSucc 723828360828273,
    Int.ofNat 491672221195122, Int.ofNat 10211866545489, Int.negSucc 510442511635758, Int.ofNat 759516605367365, Int.negSucc 643999781269445, Int.ofNat 237964069971397, Int.ofNat 247532995955735, Int.negSucc 579929553050070,
    Int.ofNat 604549842514209, Int.negSucc 330453870513550, Int.negSucc 84632394008170, Int.ofNat 413115130650421, Int.negSucc 476236344907345, Int.ofNat 262053355912079, Int.ofNat 78774334767998, Int.negSucc 323730499306579,
    Int.ofNat 324908241011855, Int.negSucc 116120814330388, Int.negSucc 132603348872816, Int.ofNat 244177543057250, Int.negSucc 160193310669816, Int.negSucc 20971391603492, Int.ofNat 145076373277727, Int.negSucc 132531300082483,
    Int.ofNat 21231144101700, Int.ofNat 80417089226117, Int.negSucc 90166796772718, Int.ofNat 23350128531266, Int.ofNat 43002196791937, Int.negSucc 55642496816583, Int.ofNat 18084293596650, Int.ofNat 26299380319596,
    Int.negSucc 34881439976858, Int.ofNat 7994053416686, Int.ofNat 18655594622920, Int.negSucc 19339873080893, Int.ofNat 1437503522704, Int.ofNat 12063093053636, Int.negSucc 9341552246932, Int.negSucc 1136537791047,
    Int.ofNat 6291123158703, Int.negSucc 4172892088559, Int.ofNat 1405243898886, Int.ofNat 1380648097120, Int.negSucc 2357004027977, Int.ofNat 1195822515721, Int.negSucc 1039731349643, Int.ofNat 245430894740,
    Int.negSucc 169933479662, Int.ofNat 21685988029, Int.negSucc 13078294205, Int.ofNat 859991758, Int.negSucc 469878839, Int.ofNat 12369422, Int.negSucc 6262318, Int.ofNat 0
],
  [
    Int.ofNat 1254352906634675, Int.negSucc 2496009953463017, Int.ofNat 2449326501123292, Int.negSucc 2357825571357148, Int.ofNat 2195940624649215, Int.negSucc 1941952060105191, Int.ofNat 1570383263137086, Int.negSucc 1076789091281651,
    Int.ofNat 475215017360805, Int.ofNat 177530286410844, Int.negSucc 793598158226533, Int.ofNat 1254195167299429, Int.negSucc 1451260794415294, Int.ofNat 1321283429200864, Int.negSucc 891498472117383, Int.ofNat 291013581835145,
    Int.ofNat 278747708331386, Int.negSucc 611110485855043, Int.ofNat 591870359180393, Int.negSucc 249086696242014, Int.negSucc 235390171619684, Int.ofNat 619795798930662, Int.negSucc 705411660733707, Int.ofNat 446152326483268,
    Int.ofNat 35126795992545, Int.negSucc 510442511635758, Int.ofNat 755612121782811, Int.negSucc 668302991983534, Int.ofNat 296446243348534, Int.ofNat 178749504309951, Int.negSucc 539784500520345, Int.ofNat 629938605520870,
    Int.negSucc 418743945911522, Int.ofNat 27713016849502, Int.ofNat 339560404092747, Int.negSucc 492454768688733, Int.ofNat 360901488314685, Int.negSucc 44631679474556, Int.negSucc 256055823557052, Int.ofNat 359302922601127,
    Int.negSucc 221490780171908, Int.negSucc 33465120622741, Int.ofNat 220498050455817, Int.negSucc 223343699034597, Int.ofNat 68868786710172, Int.ofNat 100501025757244, Int.negSucc 157999085159849, Int.ofNat 86614628679261,
    Int.ofNat 34324310648611, Int.negSucc 99121972236053, Int.ofNat 67261130866409, Int.ofNat 9555149470062, Int.negSucc 56923303225549, Int.ofNat 45388013396255, Int.ofNat 1256376223664, Int.negSucc 35556460404253,
    Int.ofNat 29111061373723, Int.ofNat 3792363113628, Int.negSucc 24294220538598, Int.ofNat 14410628135005, Int.ofNat 6429538617123, Int.negSucc 13000406534772, Int.ofNat 5109721195612, Int.ofNat 3429974453947,
    Int.negSucc 5930898662735, Int.ofNat 4170268944015, Int.ofNat 291108860790, Int.negSucc 2143439568998, Int.ofNat 1622674177639, Int.negSucc 1568641201156, Int.ofNat 446451645003, Int.negSucc 324100559035,
    Int.ofNat 47860644801, Int.negSucc 29686576140, Int.ofNat 2219934433, Int.negSucc 1235667454, Int.ofNat 36632520, Int.negSucc 18786956, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 232810081022589, Int.ofNat 435471871152298, Int.negSucc 342424493224759, Int.ofNat 190708014501854, Int.ofNat 18289307965419, Int.negSucc 271098869874395, Int.ofNat 551465384587913, Int.negSucc 824536826100933,
    Int.ofNat 1051096718031333, Int.negSucc 1177489927863907, Int.ofNat 1162184812812720, Int.negSucc 976135902045263, Int.ofNat 636465254102335, Int.negSucc 201603579847646, Int.negSucc 219363944759338, Int.ofNat 505928812419466,
    Int.negSucc 560528845974211, Int.ofNat 360565861277991, Int.ofNat 19096765787612, Int.negSucc 425183651113692, Int.ofNat 676877263612712, Int.negSucc 655418968082511, Int.ofNat 351024769511102, Int.ofNat 113302068514447,
    Int.negSucc 544638853433824, Int.ofNat 759516605367365, Int.negSucc 668302991983534, Int.ofNat 317356870578803, Int.ofNat 142548965288791, Int.negSucc 511760045221392, Int.ofNat 638563550338530, Int.negSucc 478411668539445,
    Int.ofNat 115241551718723, Int.ofNat 266998041611025, Int.negSucc 482407759419762, Int.ofNat 428968507501004, Int.negSucc 152808558252662, Int.negSucc 171484214592385, Int.ofNat 355150641451361, Int.negSucc 300687137049817,
    Int.ofNat 69609012916340, Int.ofNat 164164785579876, Int.negSucc 250147230746821, Int.ofNat 152494732420349, Int.ofNat 31169481252635, Int.negSucc 152050606461727, Int.ofNat 137227540146693, Int.negSucc 26139634316100,
    Int.negSucc 79376181394095, Int.ofNat 97893769341683, Int.negSucc 33654693485538, Int.negSucc 39959582966595, Int.ofNat 60918628755033, Int.negSucc 27101521992440, Int.negSucc 20888971566557, Int.ofNat 39467049663260,
    Int.negSucc 16612343343555, Int.negSucc 16366250613495, Int.ofNat 23415506529054, Int.negSucc 5800589385151, Int.negSucc 10440611500865, Int.ofNat 11500547923156, Int.negSucc 2451392477469, Int.negSucc 5692984081793,
    Int.ofNat 6591867795293, Int.negSucc 1684089079148, Int.negSucc 1081974606240, Int.ofNat 1897374936494, Int.negSucc 2137228181449, Int.ofNat 752608228061, Int.negSucc 577473396856, Int.ofNat 99467993258,
    Int.negSucc 63617319172, Int.ofNat 5430392556, Int.negSucc 3082028991, Int.ofNat 103113761, Int.negSucc 53577616, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 410773375248278, Int.ofNat 830273104688337, Int.negSucc 854985563657697, Int.ofNat 888598639354464, Int.negSucc 921255844890469, Int.ofNat 937198753656273, Int.negSucc 920087539882337, Int.ofNat 850360337714396,
    Int.negSucc 716001701089230, Int.ofNat 510794570755005, Int.negSucc 249942288516194, Int.negSucc 36207385898787, Int.ofNat 291436930529344, Int.negSucc 456207983819534, Int.ofNat 473028284397761, Int.negSucc 323083240351627,
    Int.ofNat 33447728280147, Int.ofNat 309471368119618, Int.negSucc 586753909407132, Int.ofNat 685654011193652, Int.negSucc 546207849527590, Int.ofNat 200842592228592, Int.ofNat 238018702362561, Int.negSucc 605278883060775,
    Int.ofNat 762118149952078, Int.negSucc 643999781269445, Int.ofNat 296446243348534, Int.ofNat 142548965288791, Int.negSucc 503059354030225, Int.ofNat 640556186942467, Int.negSucc 509770961506593, Int.ofNat 174142026077812,
    Int.ofNat 210195497027937, Int.negSucc 461272783172895, Int.ofNat 468184009358318, Int.negSucc 238192527788399, Int.negSucc 89438053255356, Int.ofNat 326041250039190, Int.negSucc 347857900039964, Int.ofNat 161620256692266,
    Int.ofNat 92284267603134, Int.negSucc 244036305474092, Int.ofNat 212995873424692, Int.negSucc 46702972895402, Int.negSucc 118011307603829, Int.ofNat 164135861093679, Int.negSucc 84094818900459, Int.negSucc 37817296461191,
    Int.ofNat 104093100206115, Int.negSucc 73928499306848, Int.negSucc 7179679380061, Int.ofNat 59623378891541, Int.negSucc 50247002335123, Int.ofNat 3712443421104, Int.ofNat 34540662051515, Int.negSucc 33457024731144,
    Int.ofNat 2191434454573, Int.ofNat 22752923579601, Int.negSucc 19375723070231, Int.negSucc 1082849607500, Int.ofNat 14215050405861, Int.negSucc 9464194835892, Int.negSucc 2377784677510, Int.ofNat 7305657427988,
    Int.negSucc 4239646083494, Int.ofNat 982672869532, Int.ofNat 1756253230827, Int.negSucc 2568691009754, Int.ofNat 1168134455173, Int.negSucc 958302372401, Int.ofNat 194526125864, Int.negSucc 128690501324,
    Int.ofNat 12596544537, Int.negSucc 7296811278, Int.ofNat 276197576, Int.negSucc 145424959, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 254578607992389, Int.negSucc 500814897359638, Int.ofNat 474132992101012, Int.negSucc 427814610337350, Int.ofNat 358490108078086, Int.negSucc 264556361828851, Int.ofNat 146219443525820, Int.negSucc 8193470928508,
    Int.negSucc 137383466326536, Int.ofNat 272472689029983, Int.negSucc 369420665817900, Int.ofNat 401920291888833, Int.negSucc 343536141046072, Int.ofNat 189516259253561, Int.ofNat 46885542176474, Int.negSucc 314621559000080,
    Int.ofNat 546441718850469, Int.negSucc 660942718442234, Int.ofNat 604269766124998, Int.negSucc 365431562870157, Int.negSucc 1858722938371, Int.ofNat 390216434437690, Int.negSucc 674948017220821, Int.ofNat 751336178623425,
    Int.negSucc 589813234677272, Int.ofNat 237964069971397, Int.ofNat 178749504309951, Int.negSucc 511760045221392, Int.ofNat 640556186942467, Int.negSucc 518240217957195, Int.ofNat 203243666864852, Int.ofNat 171880616588517,
    Int.negSucc 440746406375645, Int.ofNat 485897385406501, Int.negSucc 298694607926648, Int.negSucc 17129142589935, Int.ofNat 286039935613240, Int.negSucc 367045179726683, Int.ofNat 233998330564154, Int.ofNat 15312367924715,
    Int.negSucc 214350580600110, Int.ofNat 246601979799477, Int.negSucc 118591675694362, Int.negSucc 63044827319153, Int.ofNat 165339648336596, Int.negSucc 130947013490742, Int.ofNat 14299531200250, Int.ofNat 85972317492071,
    Int.negSucc 100441049720728, Int.ofNat 34309323863868, Int.ofNat 41134358305560, Int.negSucc 63604387726237, Int.ofNat 30812740424798, Int.ofNat 17691961079745, Int.negSucc 40162029126982, Int.ofNat 22998351977544,
    Int.ofNat 11492630811816, Int.negSucc 26960643783575, Int.ofNat 11908581542177, Int.ofNat 10140794637401, Int.negSucc 14351905940781, Int.ofNat 3884164606198, Int.ofNat 5122089190089, Int.negSucc 6520478040008,
    Int.ofNat 3825562050969, Int.ofNat 898759856250, Int.negSucc 2588613827755, Int.ofNat 1651593955624, Int.negSucc 1474126977834, Int.ofNat 357520790081, Int.negSucc 245628648425, Int.ofNat 27721116115,
    Int.negSucc 16408661932, Int.ofNat 704780023, Int.negSucc 376099033, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 90162768085393, Int.negSucc 185429387940904, Int.ofNat 203518598165474, Int.negSucc 229282572867155, Int.ofNat 262366456796152, Int.negSucc 293971100746866, Int.ofNat 318999766135988, Int.negSucc 324566003102513,
    Int.ofNat 301413128760302, Int.negSucc 236880849828277, Int.ofNat 125455759774470, Int.ofNat 32033633954213, Int.negSucc 221872815005898, Int.ofNat 414732694138455, Int.negSucc 571257196270495, Int.ofNat 642725367884762,
    Int.negSucc 594259373208756, Int.ofNat 408119213470286, Int.negSucc 110652603207674, Int.negSucc 239489472113597, Int.ofNat 549481746568788, Int.negSucc 728661671304313, Int.ofNat 714040183334666, Int.negSucc 497935026810215,
    Int.ofNat 141793518664210, Int.ofNat 247532995955735, Int.negSucc 539784500520345, Int.ofNat 638563550338530, Int.negSucc 509770961506593, Int.ofNat 203243666864852, Int.ofNat 157345845220929, Int.negSucc 428300300502008,
    Int.ofNat 494773193769234, Int.negSucc 336439384535897, Int.ofNat 39131970773122, Int.ofNat 246301808287508, Int.negSucc 371314860948847, Int.ofNat 285251883919636, Int.negSucc 56058718937581, Int.negSucc 171767395199110,
    Int.ofNat 259969236212336, Int.negSucc 176304397126123, Int.negSucc 807874347695, Int.ofNat 144785594474313, Int.negSucc 162765021216922, Int.ofNat 66798896716922, Int.ofNat 52658672371314, Int.negSucc 108614676178391,
    Int.ofNat 72880041555742, Int.ofNat 9861027892383, Int.negSucc 63969632102322, Int.ofNat 53754223626010, Int.negSucc 4908653962555, Int.negSucc 35122807843077, Int.ofNat 37390390496630, Int.negSucc 6220931308867,
    Int.negSucc 23680188350292, Int.ofNat 22964547635399, Int.negSucc 825003859742, Int.negSucc 13990546844887, Int.ofNat 11191012557447, Int.negSucc 206066003182, Int.negSucc 7244472366865, Int.ofNat 6708843348076,
    Int.negSucc 877803911751, Int.negSucc 1879036368668, Int.ofNat 2087043971461, Int.negSucc 2086301179191, Int.ofNat 616250311044, Int.negSucc 441976987578, Int.ofNat 57894832364, Int.negSucc 35065436419,
    Int.ofNat 1714964722, Int.negSucc 927710948, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 99831684590284, Int.ofNat 194976962480992, Int.negSucc 183664781792754, Int.ofNat 160663975969423, Int.negSucc 126673851019747, Int.ofNat 75243494210167, Int.negSucc 6755068252412, Int.negSucc 83564773967163,
    Int.ofNat 191435858451845, Int.negSucc 314051874256120, Int.ofNat 437322785529573, Int.negSucc 545339457512173, Int.ofNat 613211509414531, Int.negSucc 616755389818586, Int.ofNat 535441271632847, Int.negSucc 360625912876602,
    Int.ofNat 106555179323327, Int.ofNat 192480993324381, Int.negSucc 475078043181474, Int.ofNat 676885831513731, Int.negSucc 735617021724445, Int.ofNat 625299915531801, Int.negSucc 360320774728869, Int.ofNat 4927485575005,
    Int.ofNat 342021793780164, Int.negSucc 579929553050070, Int.ofNat 629938605520870, Int.negSucc 478411668539445, Int.ofNat 174142026077812, Int.ofNat 171880616588517, Int.negSucc 428300300502008, Int.ofNat 498423211957844,
    Int.negSucc 354626797657416, Int.ofNat 71678091773671, Int.ofNat 215488797505769, Int.negSucc 368940712637338, Int.ofNat 318498331973347, Int.negSucc 111432091609440, Int.negSucc 126806363476961, Int.ofNat 258410794963114,
    Int.negSucc 217753332045371, Int.ofNat 55789459877502, Int.ofNat 110758318305950, Int.negSucc 176038185600009, Int.ofNat 112166899865648, Int.ofNat 12668782234748, Int.negSucc 100100625035823, Int.ofNat 98879574418302,
    Int.negSucc 26393734676494, Int.negSucc 49476190620661, Int.ofNat 67470275745736, Int.negSucc 28862635879315, Int.negSucc 20462470038136, Int.ofNat 41634816434001, Int.negSucc 24105431052421, Int.negSucc 10312872848049,
    Int.ofNat 27127708817674, Int.negSucc 14931599314864, Int.negSucc 7206122499349, Int.ofNat 16250633493599, Int.negSucc 7459665519929, Int.negSucc 5182467323791, Int.ofNat 8468013069731, Int.negSucc 3488731156621,
    Int.negSucc 200006566254, Int.ofNat 2267151186964, Int.negSucc 2682825105266, Int.ofNat 993029630065, Int.negSucc 748689834475, Int.ofNat 114757538481, Int.negSucc 71237983643, Int.ofNat 3983143872,
    Int.negSucc 2184609653, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 151709988805149, Int.ofNat 310526821081347, Int.negSucc 328332692763842, Int.ofNat 359623711787253, Int.negSucc 399642276838078, Int.ofNat 449525352410608, Int.negSucc 501509619446891, Int.ofNat 553136672302059,
    Int.negSucc 591724384859403, Int.ofNat 610063010106117, Int.negSucc 591535748319294, Int.ofNat 527720037630004, Int.negSucc 406363973464132, Int.ofNat 229280588659054, Int.negSucc 4113354470387, Int.negSucc 243639222888245,
    Int.ofNat 477385257555649, Int.negSucc 652506074626704, Int.ofNat 723600173673984, Int.negSucc 664579384473181, Int.ofNat 469523576796796, Int.negSucc 174652925739414, Int.negSucc 160120967968091, Int.ofNat 448700609006308,
    Int.negSucc 613646822893178, Int.ofNat 604549842514209, Int.negSucc 418743945911522, Int.ofNat 115241551718723, Int.ofNat 210195497027937, Int.negSucc 440746406375645, Int.ofNat 494773193769234, Int.negSucc 354626797657416,
    Int.ofNat 81363858590816, Int.ofNat 199123750314367, Int.negSucc 362608703836916, Int.ofNat 337538824530220, Int.negSucc 149571326174823, Int.negSucc 87841239295486, Int.ofNat 245655214845292, Int.negSucc 244058575343230,
    Int.ofNat 102937701520987, Int.ofNat 72082460456582, Int.negSucc 171918755533477, Int.ofNat 145801083505723, Int.negSucc 29812384787888, Int.negSucc 79429842659647, Int.ofNat 110757249712404, Int.negSucc 59999493175429,
    Int.negSucc 22933056698588, Int.ofNat 69244381424815, Int.negSucc 51189228162688, Int.ofNat 304907561303, Int.ofNat 37118673378075, Int.negSucc 37253596360866, Int.ofNat 7568568871748, Int.ofNat 22655929345186,
    Int.negSucc 26236983358708, Int.ofNat 4291762182280, Int.ofNat 15841361951677, Int.negSucc 14123764364175, Int.ofNat 117243801795, Int.ofNat 7888328034185, Int.negSucc 6397604283280, Int.ofNat 2443627336717,
    Int.ofNat 1910201598422, Int.negSucc 3063149825735, Int.ofNat 1488592937160, Int.negSucc 1191402770317, Int.ofNat 215861563410, Int.negSucc 137614561841, Int.ofNat 8837600466, Int.negSucc 4915371719,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 300943557393027, Int.negSucc 602229922432410, Int.ofNat 601885469501755, Int.negSucc 599971587489085, Int.ofNat 592539273967089, Int.negSucc 576707498486240, Int.ofNat 545838637835323, Int.negSucc 495975130138647,
    Int.ofNat 419141209668079, Int.negSucc 313381166557952, Int.ofNat 173825273606012, Int.negSucc 6657930660795, Int.negSucc 182627021174669, Int.ofNat 373399980012170, Int.negSucc 545518297618124, Int.ofNat 666571126112275,
    Int.negSucc 711178524153590, Int.ofNat 655944364841248, Int.negSucc 496541705130766, Int.ofNat 248967352562677, Int.ofNat 48265312249581, Int.negSucc 334158438395646, Int.ofNat 546375275810364, Int.negSucc 626065008233811,
    Int.ofNat 549820771790699, Int.negSucc 330453870513550, Int.ofNat 27713016849502, Int.ofNat 266998041611025, Int.negSucc 461272783172895, Int.ofNat 485897385406501, Int.negSucc 336439384535897, Int.ofNat 71678091773671,
    Int.ofNat 199123750314367, Int.negSucc 358840756641100, Int.ofNat 345761808532454, Int.negSucc 174163681631996, Int.negSucc 59617280316170, Int.ofNat 230385457380930, Int.negSucc 258357804359272, Int.ofNat 141309245568812,
    Int.ofNat 35159496594479, Int.negSucc 158732652945494, Int.ofNat 166924888248153, Int.negSucc 70284607370733, Int.negSucc 51637410072803, Int.ofNat 112629411212734, Int.negSucc 86583860177237, Int.ofNat 7856387074647,
    Int.ofNat 59768848390335, Int.negSucc 67929200556399, Int.ofNat 23349012473088, Int.ofNat 26546243518810, Int.negSucc 43575395528703, Int.ofNat 23793243901879, Int.ofNat 11396510106720, Int.negSucc 29981557782133,
    Int.ofNat 16633899010299, Int.ofNat 8691331385702, Int.negSucc 17366413007739, Int.ofNat 7722298225866, Int.ofNat 4280117092529, Int.negSucc 8600092548749, Int.ofNat 5657844967812, Int.ofNat 731106751545,
    Int.negSucc 2953395147481, Int.ofNat 2059589999881, Int.negSucc 1775311381427, Int.ofNat 385157929170, Int.negSucc 252789501074, Int.ofNat 18746425231, Int.negSucc 10575496730, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 158662541607437, Int.ofNat 310472526699427, Int.negSucc 291070166198969, Int.ofNat 256815560905932, Int.negSucc 207713542564609, Int.ofNat 141301153940954, Int.negSucc 57481593535129, Int.negSucc 44151203343521,
    Int.ofNat 161475714910960, Int.negSucc 289428755454792, Int.ofNat 420650930141326, Int.negSucc 541636846712043, Int.ofNat 638795280886522, Int.negSucc 691904959235869, Int.ofNat 686932918479860, Int.negSucc 608091721266271,
    Int.ofNat 455467562434154, Int.negSucc 235858131817692, Int.negSucc 22524348836728, Int.ofNat 281664382555843, Int.negSucc 492633978284438, Int.ofNat 608091302713245, Int.negSucc 597980822725338, Int.ofNat 453644146717223,
    Int.negSucc 207181508527820, Int.negSucc 84632394008170, Int.ofNat 339560404092747, Int.negSucc 482407759419762, Int.ofNat 468184009358318, Int.negSucc 298694607926648, Int.ofNat 39131970773122, Int.ofNat 215488797505769,
    Int.negSucc 362608703836916, Int.ofNat 345761808532454, Int.negSucc 183363307504551, Int.negSucc 44675744955625, Int.ofNat 221265384587026, Int.negSucc 265096301279874, Int.ofNat 168299557218979, Int.ofNat 4302217771482,
    Int.negSucc 144596864753316, Int.ofNat 178137531787588, Int.negSucc 102423862581879, Int.negSucc 21932773345242, Int.ofNat 107373129149712, Int.negSucc 105057239402898, Int.ofNat 35593993265516, Int.ofNat 42758791563504,
    Int.negSucc 75035648194933, Int.ofNat 44716736827485, Int.ofNat 11164564926950, Int.negSucc 42999121145738, Int.ofNat 35371577467331, Int.negSucc 3025806059565, Int.negSucc 25293809935148, Int.ofNat 25798362687333,
    Int.negSucc 3447602241947, Int.negSucc 15392628986057, Int.ofNat 15290015498667, Int.negSucc 2016383121651, Int.negSucc 8860071124243, Int.ofNat 8633656229010, Int.negSucc 1430998204091, Int.negSucc 2067022247483,
    Int.ofNat 2595200773345, Int.negSucc 2465045759892, Int.ofNat 651376901804, Int.negSucc 441503933726, Int.ofNat 38044215911, Int.negSucc 21773081503, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 141334700550660, Int.ofNat 290437256108387, Int.negSucc 310282948987658, Int.ofNat 344736813700321, Int.negSucc 389333185235225, Int.ofNat 444869754914225, Int.negSucc 505058053443374, Int.ofNat 567531796599505,
    Int.negSucc 623288386804823, Int.ofNat 665725202090096, Int.negSucc 683682236668639, Int.ofNat 667606426187992, Int.negSucc 608386673325508, Int.ofNat 499298416794745, Int.negSucc 341971862549102, Int.ofNat 141916319075343,
    Int.ofNat 79817853424639, Int.negSucc 300039457700518, Int.ofNat 481000822019245, Int.negSucc 592281458027961, Int.ofNat 603191076517164, Int.negSucc 504719996061865, Int.ofNat 307684216543785, Int.negSucc 48361674202697,
    Int.negSucc 212737660903608, Int.ofNat 413115130650421, Int.negSucc 492454768688733, Int.ofNat 428968507501004, Int.negSucc 238192527788399, Int.negSucc 17129142589935, Int.ofNat 246301808287508, Int.negSucc 368940712637338,
    Int.ofNat 337538824530220, Int.negSucc 174163681631996, Int.negSucc 44675744955625, Int.ofNat 218904190685535, Int.negSucc 267792250177961, Int.ofNat 181714156556239, Int.negSucc 17317024155426, Int.negSucc 131472250509598,
    Int.ofNat 182919513508169, Int.negSucc 123759919437474, Int.ofNat 4963212664433, Int.ofNat 95601386091455, Int.negSucc 115869952026446, Int.ofNat 58396286322452, Int.ofNat 22671467058800, Int.negSucc 72173566322273,
    Int.ofNat 61155726285655, Int.negSucc 8116807777949, Int.negSucc 36297770948703, Int.ofNat 42684251879064, Int.negSucc 17438997203128, Int.negSucc 15124174431786, Int.ofNat 29545060799212, Int.negSucc 16476629389973,
    Int.negSucc 8374917362830, Int.ofNat 19868156002911, Int.negSucc 9525165432053, Int.negSucc 6194700844963, Int.ofNat 10315139391238, Int.negSucc 4459297806369, Int.negSucc 210269035426, Int.ofNat 2903976040956,
    Int.negSucc 3164845138448, Int.ofNat 1042820590151, Int.negSucc 732880743705, Int.ofNat 73914476627, Int.negSucc 42924074963, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 326751673260916, Int.negSucc 656001649322387, Int.ofNat 659172091659872, Int.negSucc 665437195315682, Int.ofNat 668449693057053, Int.negSucc 668772923516089, Int.ofNat 658046982962338, Int.negSucc 635302870150764,
    Int.ofNat 591071863932294, Int.negSucc 524293727147411, Int.ofNat 427235214483964, Int.negSucc 302060054256628, Int.ofNat 147896920156218, Int.ofNat 25365685162148, Int.negSucc 206522325818644, Int.ofNat 376084282672460,
    Int.negSucc 511310699263044, Int.ofNat 590106803524142, Int.negSucc 590772682806756, Int.ofNat 506751693473063, Int.negSucc 339401419843770, Int.ofNat 115579869424279, Int.ofNat 128043780232428, Int.negSucc 338302188528810,
    Int.ofNat 465805498549645, Int.negSucc 476236344907345, Int.ofNat 360901488314685, Int.negSucc 152808558252662, Int.negSucc 89438053255356, Int.ofNat 286039935613240, Int.negSucc 371314860948847, Int.ofNat 318498331973347,
    Int.negSucc 149571326174823, Int.negSucc 59617280316170, Int.ofNat 221265384587026, Int.negSucc 267792250177961, Int.ofNat 185108406961320, Int.negSucc 28160276663963, Int.negSucc 120161607183765, Int.ofNat 184001674649068,
    Int.negSucc 137848575065206, Int.ofNat 26223616433178, Int.ofNat 80377225358895, Int.negSucc 120285349256423, Int.ofNat 77778163424369, Int.ofNat 2697197663404, Int.negSucc 63752633746775, Int.ofNat 71417282477120,
    Int.negSucc 28327595089697, Int.negSucc 24892904054198, Int.ofNat 46725306686860, Int.negSucc 30056825437990, Int.negSucc 3537940241895, Int.ofNat 28001402055188, Int.negSucc 26170401111750, Int.ofNat 1667467493306,
    Int.ofNat 19267888628605, Int.negSucc 16098921660141, Int.negSucc 437570530222, Int.ofNat 9753289231148, Int.negSucc 7847752685063, Int.ofNat 2594487459612, Int.ofNat 2725688645205, Int.negSucc 3708453415829,
    Int.ofNat 1577381386187, Int.negSucc 1155526470415, Int.ofNat 137563053723, Int.negSucc 81078808263, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 249371399836675, Int.ofNat 494512081077777, Int.negSucc 480122776866979, Int.ofNat 456068030466499, Int.negSucc 419354739038888, Int.ofNat 369970242232278, Int.negSucc 304237733251422, Int.ofNat 223088327302132,
    Int.negSucc 123747243289736, Int.ofNat 10378604296776, Int.ofNat 116358985738180, Int.negSucc 246591627975537, Int.ofNat 373890544930822, Int.negSucc 482170264366414, Int.ofNat 559875959620270, Int.negSucc 589575777191215,
    Int.ofNat 561368525340924, Int.negSucc 468311893440144, Int.ofNat 314290601917086, Int.negSucc 115999065045461, Int.negSucc 100918206770644, Int.ofNat 296614632640189, Int.negSucc 435031878288543, Int.ofNat 480308841424250,
    Int.negSucc 419638895471411, Int.ofNat 262053355912079, Int.negSucc 44631679474556, Int.negSucc 171484214592385, Int.ofNat 326041250039190, Int.negSucc 367045179726683, Int.ofNat 285251883919636, Int.negSucc 111432091609440,
    Int.negSucc 87841239295486, Int.ofNat 230385457380930, Int.negSucc 265096301279874, Int.ofNat 181714156556239, Int.negSucc 28160276663963, Int.negSucc 115305316666007, Int.ofNat 183678508667445, Int.negSucc 147798682400159,
    Int.ofNat 40919261113868, Int.ofNat 67852978495884, Int.negSucc 120615900783797, Int.ofNat 93425427262550, Int.negSucc 15247868182951, Int.negSucc 54828351414463, Int.ofNat 76452402999969, Int.negSucc 45039494159404,
    Int.negSucc 11076913612834, Int.ofNat 47024099649725, Int.negSucc 40015794345033, Int.ofNat 7204312870530, Int.ofNat 22755160292149, Int.negSucc 30497166720744, Int.ofNat 11989104424624, Int.ofNat 13264796621896,
    Int.negSucc 19796167532904, Int.ofNat 7422602849967, Int.ofNat 6521034431506, Int.negSucc 10716167922493, Int.ofNat 6019858328317, Int.ofNat 1780765929527, Int.negSucc 3870041156650, Int.ofNat 2247800464374,
    Int.negSucc 1728823731653, Int.ofNat 245382744479, Int.negSucc 146818382531, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 13164539390870, Int.ofNat 32939194513335, Int.negSucc 52042844648777, Int.ofNat 84035271230764, Int.negSucc 127954848109491, Int.ofNat 183092919311160, Int.negSucc 247724825773560, Int.ofNat 318718291075291,
    Int.negSucc 392710604967477, Int.ofNat 462809658856246, Int.negSucc 523554644923596, Int.ofNat 564182463027713, Int.negSucc 578470542048985, Int.ofNat 554708788509038, Int.negSucc 490379752569905, Int.ofNat 379765944783407,
    Int.negSucc 230887968088691, Int.ofNat 52348970189906, Int.ofNat 133425908893425, Int.negSucc 301812828708308, Int.ofNat 423933920874683, Int.negSucc 473096599440589, Int.ofNat 436984040460168, Int.negSucc 313539563996901,
    Int.ofNat 129328291718381, Int.ofNat 78774334767998, Int.negSucc 256055823557052, Int.ofNat 355150641451361, Int.negSucc 347857900039964, Int.ofNat 233998330564154, Int.negSucc 56058718937581, Int.negSucc 126806363476961,
    Int.ofNat 245655214845292, Int.negSucc 258357804359272, Int.ofNat 168299557218979, Int.negSucc 17317024155426, Int.negSucc 120161607183765, Int.ofNat 183678508667445, Int.negSucc 151799884345966, Int.ofNat 48563414149521,
    Int.ofNat 61629211263633, Int.negSucc 119552017474471, Int.ofNat 102905334986672, Int.negSucc 29619832832439, Int.negSucc 46889786826755, Int.ofNat 78095198413805, Int.negSucc 55878987693793, Int.ofNat 2511224718104,
    Int.ofNat 42638091804840, Int.negSucc 46744711954023, Int.ofNat 17258664470256, Int.ofNat 15482886749769, Int.negSucc 30363993027994, Int.ofNat 20485476260878, Int.ofNat 3814647845244, Int.negSucc 19715351823576,
    Int.ofNat 15407867743581, Int.ofNat 984174351844, Int.negSucc 12008855333344, Int.ofNat 9438992352877, Int.negSucc 141310142984, Int.negSucc 3404304031269, Int.ofNat 3004402803098, Int.negSucc 2450913023370,
    Int.ofNat 419733641873, Int.negSucc 255000348607, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 239292529817642, Int.negSucc 482611021869628, Int.ofNat 490702680764185, Int.negSucc 505484013369202, Int.ofNat 521692917724869, Int.negSucc 540281588014651, Int.ofNat 554722954588076, Int.negSucc 563977331179130,
    Int.ofNat 560686753669796, Int.negSucc 542074008851282, Int.ofNat 501575641589755, Int.negSucc 436301090772334, Int.ofNat 343890575621687, Int.negSucc 224674110504487, Int.ofNat 85031098079270, Int.ofNat 67803410161190,
    Int.negSucc 216246789318639, Int.ofNat 346036772755175, Int.negSucc 433384306868035, Int.ofNat 465016958917055, Int.negSucc 426357371161978, Int.ofNat 320229134747257, Int.negSucc 159433362522173, Int.negSucc 27991960844789,
    Int.ofNat 201524777573014, Int.negSucc 323730499306579, Int.ofNat 359302922601127, Int.negSucc 300687137049817, Int.ofNat 161620256692266, Int.ofNat 15312367924715, Int.negSucc 171767395199110, Int.ofNat 258410794963114,
    Int.negSucc 244058575343230, Int.ofNat 141309245568812, Int.ofNat 4302217771482, Int.negSucc 131472250509598, Int.ofNat 184001674649068, Int.negSucc 147798682400159, Int.ofNat 48563414149521, Int.ofNat 60157872296374,
    Int.negSucc 118790398928924, Int.ofNat 106108898044066, Int.negSucc 39248686107673, Int.negSucc 38951657130711, Int.ofNat 77778749711533, Int.negSucc 62419232146628, Int.ofNat 14013468207868, Int.ofNat 34612612669278,
    Int.negSucc 50071196811601, Int.ofNat 27342094778007, Int.ofNat 7277180669848, Int.negSucc 28279235853656, Int.ofNat 26410898781036, Int.negSucc 5991726094648, Int.negSucc 16300367190362, Int.ofNat 21274657642565,
    Int.negSucc 5750060485297, Int.negSucc 10855212534649, Int.ofNat 12060397949424, Int.negSucc 3072664240566, Int.negSucc 2114229381642, Int.ofNat 3740390387742, Int.negSucc 3285704732454, Int.ofNat 688793668714,
    Int.negSucc 425000581013, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r0_e0_p5 : List (List Int) := [
  [
    Int.negSucc 253401918655969, Int.ofNat 505526418540436, Int.negSucc 498066178890475, Int.ofNat 486908351719654, Int.negSucc 467231200902620, Int.ofNat 440727206844177, Int.negSucc 401747156342668, Int.ofNat 351945171673441,
    Int.negSucc 285931908619218, Int.ofNat 206661506509405, Int.negSucc 111040264415702, Int.ofNat 5117229140923, Int.ofNat 109317143821518, Int.negSucc 221869644118211, Int.ofNat 324379054998770, Int.negSucc 403556562451157,
    Int.ofNat 447305853234146, Int.negSucc 445790040658708, Int.ofNat 391216312244163, Int.negSucc 287389118574823, Int.ofNat 141597663743578, Int.ofNat 22619416604762, Int.negSucc 180316992634824, Int.ofNat 298519890947112,
    Int.negSucc 351246833282028, Int.ofNat 324908241011855, Int.negSucc 221490780171908, Int.ofNat 69609012916340, Int.ofNat 92284267603134, Int.negSucc 214350580600110, Int.ofNat 259969236212336, Int.negSucc 217753332045371,
    Int.ofNat 102937701520987, Int.ofNat 35159496594479, Int.negSucc 144596864753316, Int.ofNat 182919513508169, Int.negSucc 137848575065206, Int.ofNat 40919261113868, Int.ofNat 61629211263633, Int.negSucc 118790398928924,
    Int.ofNat 106431461367634, Int.negSucc 43890388205476, Int.negSucc 31793751961335, Int.ofNat 76521329887305, Int.negSucc 67690591954500, Int.ofNat 22831954443962, Int.ofNat 26387141606649, Int.negSucc 50665412212945,
    Int.ofNat 36730796018182, Int.negSucc 1100084978990, Int.negSucc 26125973422441, Int.ofNat 30114553540678, Int.negSucc 13648360708739, Int.negSucc 10943568510528, Int.ofNat 23507036099898, Int.negSucc 12234225250894,
    Int.negSucc 6968291844122, Int.ofNat 13170277491390, Int.negSucc 6775762514909, Int.ofNat 69323439121, Int.ofNat 4287175365416, Int.negSucc 4153280075231, Int.ofNat 1084850028226, Int.negSucc 680000929620,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 68838345546642, Int.negSucc 133104685011069, Int.ofNat 118341344348532, Int.negSucc 94350973531133, Int.ofNat 59881468970101, Int.negSucc 16409231535040, Int.negSucc 37157279883493, Int.ofNat 97824084383442,
    Int.negSucc 165731572150384, Int.ofNat 235222187608787, Int.negSucc 304601467884173, Int.ofNat 364998575544834, Int.negSucc 412732335242094, Int.ofNat 437054846963979, Int.negSucc 434074382872004, Int.ofNat 395608205455527,
    Int.negSucc 321830484837516, Int.ofNat 214061382190508, Int.negSucc 81382257792735, Int.negSucc 60495985294701, Int.ofNat 193659699197193, Int.negSucc 292941639306842, Int.ofNat 342203863554826, Int.negSucc 325261248926883,
    Int.ofNat 245505361014253, Int.negSucc 116120814330388, Int.negSucc 33465120622741, Int.ofNat 164164785579876, Int.negSucc 244036305474092, Int.ofNat 246601979799477, Int.negSucc 176304397126123, Int.ofNat 55789459877502,
    Int.ofNat 72082460456582, Int.negSucc 158732652945494, Int.ofNat 178137531787588, Int.negSucc 123759919437474, Int.ofNat 26223616433178, Int.ofNat 67852978495884, Int.negSucc 119552017474471, Int.ofNat 106108898044066,
    Int.negSucc 43890388205476, Int.negSucc 28744968618342, Int.ofNat 75429140647357, Int.negSucc 72344066426678, Int.ofNat 28970226581221, Int.ofNat 21205419907726, Int.negSucc 49897285406834, Int.ofNat 43415722806753,
    Int.negSucc 8766757449973, Int.negSucc 23969553744951, Int.ofNat 32248891485583, Int.negSucc 18492872940949, Int.negSucc 5172272027583, Int.ofNat 22050082817530, Int.negSucc 17256409220263, Int.negSucc 889217225813,
    Int.ofNat 12396012902048, Int.negSucc 10720104233447, Int.ofNat 3025257223721, Int.ofNat 4427632627451, Int.negSucc 4929298391210, Int.ofNat 1640504920732, Int.negSucc 1044879477222, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 141773568367536, Int.negSucc 287222797994384, Int.ofNat 296384906448209, Int.negSucc 312043278452234, Int.ofNat 331671654557330, Int.negSucc 354990533755306, Int.ofNat 378847169100297, Int.negSucc 401132825889778,
    Int.ofNat 418233370410677, Int.negSucc 425968018500076, Int.ofNat 421042926122086, Int.negSucc 397916003738598, Int.ofNat 355509404503600, Int.negSucc 289179178951004, Int.ofNat 202999604866873, Int.negSucc 96756574490223,
    Int.negSucc 17907881382462, Int.ofNat 134114506919881, Int.negSucc 234164358138816, Int.ofNat 306122472824496, Int.negSucc 334915926981309, Int.ofNat 312634213683950, Int.negSucc 240548992381264, Int.ofNat 126144299461742,
    Int.ofNat 6034742486984, Int.negSucc 132603348872816, Int.ofNat 220498050455817, Int.negSucc 250147230746821, Int.ofNat 212995873424692, Int.negSucc 118591675694362, Int.negSucc 807874347695, Int.ofNat 110758318305950,
    Int.negSucc 171918755533477, Int.ofNat 166924888248153, Int.negSucc 102423862581879, Int.ofNat 4963212664433, Int.ofNat 80377225358895, Int.negSucc 120615900783797, Int.ofNat 102905334986672, Int.negSucc 39248686107673,
    Int.negSucc 31793751961335, Int.ofNat 75429140647357, Int.negSucc 74354776012330, Int.ofNat 32223295545175, Int.ofNat 19480520311649, Int.negSucc 49025112034043, Int.ofNat 46183281147087, Int.negSucc 14785589952704,
    Int.negSucc 20827461036398, Int.ofNat 33219131477291, Int.negSucc 21635095163159, Int.ofNat 30873069308, Int.ofNat 18318200562370, Int.negSucc 20291674640714, Int.ofNat 6090160141063, Int.ofNat 9870307603920,
    Int.negSucc 14165905546139, Int.ofNat 6429909371891, Int.ofNat 3932120438484, Int.negSucc 5458418598374, Int.ofNat 2382638099158, Int.negSucc 1542441133042, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 202824569386252, Int.ofNat 406081642940654, Int.negSucc 402888745266317, Int.ofNat 399663499996548, Int.negSucc 391064711712150, Int.ofNat 379865090625882, Int.negSucc 360153324824798, Int.ofNat 334141292245726,
    Int.negSucc 296116333354450, Int.ofNat 248333447595362, Int.negSucc 186783005885966, Int.ofNat 114779674819705, Int.negSucc 32153448485516, Int.negSucc 55669121093139, Int.ofNat 143193430510339, Int.negSucc 222932756042614,
    Int.ofNat 284206103864009, Int.negSucc 320219325089894, Int.ofNat 319969662651366, Int.negSucc 283209979578107, Int.ofNat 207334355002047, Int.negSucc 104207770106752, Int.negSucc 13822336323934, Int.ofNat 125022093006440,
    Int.negSucc 207303023571224, Int.ofNat 244177543057250, Int.negSucc 223343699034597, Int.ofNat 152494732420349, Int.negSucc 46702972895402, Int.negSucc 63044827319153, Int.ofNat 144785594474313, Int.negSucc 176038185600009,
    Int.ofNat 145801083505723, Int.negSucc 70284607370733, Int.negSucc 21932773345242, Int.ofNat 95601386091455, Int.negSucc 120285349256423, Int.ofNat 93425427262550, Int.negSucc 29619832832439, Int.negSucc 38951657130711,
    Int.ofNat 76521329887305, Int.negSucc 72344066426678, Int.ofNat 32223295545175, Int.ofNat 19309013703720, Int.negSucc 48585071562578, Int.ofNat 46127996687467, Int.negSucc 18635113071699, Int.negSucc 16466217016786,
    Int.ofNat 33237373801273, Int.negSucc 24661811567889, Int.ofNat 4370754422877, Int.ofNat 14409841185957, Int.negSucc 21586637485678, Int.ofNat 12359937578004, Int.ofNat 6202910303341, Int.negSucc 16357485568768,
    Int.ofNat 9815714228027, Int.ofNat 2615283334170, Int.negSucc 5583531996126, Int.ofNat 3324611301151, Int.negSucc 2188114165478, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 85640937828375, Int.negSucc 168525877228343, Int.ofNat 158394833149922, Int.negSucc 142565464175845, Int.ofNat 118838753822675, Int.negSucc 89152606524077, Int.ofNat 51159947375840, Int.negSucc 7762735429067,
    Int.negSucc 42983794585029, Int.ofNat 96402323849346, Int.negSucc 153238296813236, Int.ofNat 206544993372249, Int.negSucc 255265447517426, Int.ofNat 290814343881441, Int.negSucc 310738702477942, Int.ofNat 307479755790298,
    Int.negSucc 279365535697029, Int.ofNat 224575273264372, Int.negSucc 145753143860656, Int.ofNat 51210987091826, Int.ofNat 49938823382103, Int.negSucc 140210439983536, Int.ofNat 207491194612703, Int.negSucc 235580463652756,
    Int.ofNat 219521590494685, Int.negSucc 160193310669816, Int.ofNat 68868786710172, Int.ofNat 31169481252635, Int.negSucc 118011307603829, Int.ofNat 165339648336596, Int.negSucc 162765021216922, Int.ofNat 112166899865648,
    Int.negSucc 29812384787888, Int.negSucc 51637410072803, Int.ofNat 107373129149712, Int.negSucc 115869952026446, Int.ofNat 77778163424369, Int.negSucc 15247868182951, Int.negSucc 46889786826755, Int.ofNat 77778749711533,
    Int.negSucc 67690591954500, Int.ofNat 28970226581221, Int.ofNat 19480520311649, Int.negSucc 48585071562578, Int.ofNat 45689980954857, Int.negSucc 20406262809425, Int.negSucc 12328701228628, Int.ofNat 32672217186398,
    Int.negSucc 28169347821761, Int.ofNat 7887200186046, Int.ofNat 11966526205148, Int.negSucc 21854771088886, Int.ofNat 16623087963486, Int.ofNat 2254562244717, Int.negSucc 16777417549885, Int.ofNat 12694863399583,
    Int.ofNat 402470575759, Int.negSucc 5187065849838, Int.ofNat 4458001517453, Int.negSucc 2983792043834, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 79106466530124, Int.negSucc 160948227359819, Int.ofNat 168240341888646, Int.negSucc 180492330136401, Int.ofNat 196476722457294, Int.negSucc 215708406106264, Int.ofNat 236705729871938, Int.negSucc 257619371508312,
    Int.ofNat 276791492676828, Int.negSucc 290688563298094, Int.ofNat 297844740014808, Int.negSucc 293328927997057, Int.ofNat 276834170048184, Int.negSucc 243424753267192, Int.ofNat 195570439366747, Int.negSucc 130904800151936,
    Int.ofNat 56218776917714, Int.ofNat 25600983192482, Int.negSucc 103809703548190, Int.ofNat 169971418247231, Int.negSucc 213792784563751, Int.ofNat 225901960090695, Int.negSucc 204562383662374, Int.ofNat 148036763389363,
    Int.negSucc 69093243102502, Int.negSucc 20971391603492, Int.ofNat 100501025757244, Int.negSucc 152050606461727, Int.ofNat 164135861093679, Int.negSucc 130947013490742, Int.ofNat 66798896716922, Int.ofNat 12668782234748,
    Int.negSucc 79429842659647, Int.ofNat 112629411212734, Int.negSucc 105057239402898, Int.ofNat 58396286322452, Int.ofNat 2697197663404, Int.negSucc 54828351414463, Int.ofNat 78095198413805, Int.negSucc 62419232146628,
    Int.ofNat 22831954443962, Int.ofNat 21205419907726, Int.negSucc 49025112034043, Int.ofNat 46127996687467, Int.negSucc 20406262809425, Int.negSucc 10601381447496, Int.ofNat 32135606924305, Int.negSucc 31295758508229,
    Int.ofNat 10517774884284, Int.ofNat 11378565109336, Int.negSucc 21802180299063, Int.ofNat 18427267016680, Int.negSucc 1186432357244, Int.negSucc 15368783980266, Int.ofNat 14709822355455, Int.negSucc 2613575068252,
    Int.negSucc 4234373039375, Int.ofNat 5745868622495, Int.negSucc 3912082901916, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 140952443319745, Int.ofNat 282707520049534, Int.negSucc 281347479323177, Int.ofNat 280980244353870, Int.negSucc 277342100838279, Int.ofNat 272908460207722, Int.negSucc 263172293139521, Int.ofNat 249931454030940,
    Int.negSucc 228997998402550, Int.ofNat 201668560539244, Int.negSucc 165119937958569, Int.ofNat 120592661690608, Int.negSucc 68124792280432, Int.ofNat 9516814599542, Int.ofNat 50932575392521, Int.negSucc 110575231556800,
    Int.ofNat 160806979959149, Int.negSucc 199029527968905, Int.ofNat 215172943776216, Int.negSucc 209275257418711, Int.ofNat 175782542529897, Int.negSucc 120431009480585, Int.ofNat 48221474087250, Int.ofNat 29467854833950,
    Int.negSucc 97368700116919, Int.ofNat 145076373277727, Int.negSucc 157999085159849, Int.ofNat 137227540146693, Int.negSucc 84094818900459, Int.ofNat 14299531200250, Int.ofNat 52658672371314, Int.negSucc 100100625035823,
    Int.ofNat 110757249712404, Int.negSucc 86583860177237, Int.ofNat 35593993265516, Int.ofNat 22671467058800, Int.negSucc 63752633746775, Int.ofNat 76452402999969, Int.negSucc 55878987693793, Int.ofNat 14013468207868,
    Int.ofNat 26387141606649, Int.negSucc 49897285406834, Int.ofNat 46183281147087, Int.negSucc 18635113071699, Int.negSucc 12328701228628, Int.ofNat 32135606924305, Int.negSucc 32573200527172, Int.ofNat 11974292892760,
    Int.ofNat 11837830569706, Int.negSucc 21794391308864, Int.ofNat 18310357921758, Int.negSucc 3664405257870, Int.negSucc 12623494630025, Int.ofNat 15751382283801, Int.negSucc 6148076789874, Int.negSucc 2804932832550,
    Int.ofNat 7119880684396, Int.negSucc 4932626267633, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 68280275177429, Int.negSucc 135307490809417, Int.ofNat 128513000888385, Int.negSucc 119076526701296, Int.ofNat 103651204776589, Int.negSucc 85346175277695, Int.ofNat 60548682516607, Int.negSucc 33045434665360,
    Int.negSucc 720144900422, Int.ofNat 35799301193366, Int.negSucc 75104394688917, Int.ofNat 112287135747878, Int.negSucc 148956577134234, Int.ofNat 177855163114028, Int.negSucc 199017712289807, Int.ofNat 206043373852390,
    Int.negSucc 198087325267088, Int.ofNat 172708885285720, Int.negSucc 129993234364362, Int.ofNat 74605183650880, Int.negSucc 9451014306061, Int.negSucc 53517523164624, Int.ofNat 108862514449837, Int.negSucc 143143585018978,
    Int.ofNat 152489750581403, Int.negSucc 132531300082483, Int.ofNat 86614628679261, Int.negSucc 26139634316100, Int.negSucc 37817296461191, Int.ofNat 85972317492071, Int.negSucc 108614676178391, Int.ofNat 98879574418302,
    Int.negSucc 59999493175429, Int.ofNat 7856387074647, Int.ofNat 42758791563504, Int.negSucc 72173566322273, Int.ofNat 71417282477120, Int.negSucc 45039494159404, Int.ofNat 2511224718104, Int.ofNat 34612612669278,
    Int.negSucc 50665412212945, Int.ofNat 43415722806753, Int.negSucc 14785589952704, Int.negSucc 16466217016786, Int.ofNat 32672217186398, Int.negSucc 31295758508229, Int.ofNat 11974292892760, Int.ofNat 12170357033396,
    Int.negSucc 21843880808940, Int.ofNat 17454815276568, Int.negSucc 5122593132148, Int.negSucc 9473854892771, Int.ofNat 15989072006542, Int.negSucc 9748610005795, Int.negSucc 1097409039956, Int.ofNat 8483262092046,
    Int.negSucc 5982121218193, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r0_e0_p6 : List (List Int) := [
  [
    Int.ofNat 46710318015599, Int.negSucc 95527304874733, Int.ofNat 100080177217673, Int.negSucc 108521228064273, Int.ofNat 118989528389033, Int.negSucc 132255249036107, Int.ofNat 146516841657101, Int.negSucc 161444958626261,
    Int.ofNat 175464824767472, Int.negSucc 186782521689563, Int.ofNat 194372884447633, Int.negSucc 194957572393926, Int.ofNat 188683314903658, Int.negSucc 171473443270605, Int.ofNat 145564425728451, Int.negSucc 107660018885613,
    Int.ofNat 62886919794554, Int.negSucc 10769394296664, Int.negSucc 40986721603641, Int.ofNat 88908129041296, Int.negSucc 125305818486540, Int.ofNat 144365935830236, Int.negSucc 143252385328868, Int.ofNat 118619163450628,
    Int.negSucc 76586308782951, Int.ofNat 21231144101700, Int.ofNat 34324310648611, Int.negSucc 79376181394095, Int.ofNat 104093100206115, Int.negSucc 100441049720728, Int.ofNat 72880041555742, Int.negSucc 26393734676494,
    Int.negSucc 22933056698588, Int.ofNat 59768848390335, Int.negSucc 75035648194933, Int.ofNat 61155726285655, Int.negSucc 28327595089697, Int.negSucc 11076913612834, Int.ofNat 42638091804840, Int.negSucc 50071196811601,
    Int.ofNat 36730796018182, Int.negSucc 8766757449973, Int.negSucc 20827461036398, Int.ofNat 33237373801273, Int.negSucc 28169347821761, Int.ofNat 10517774884284, Int.ofNat 11837830569706, Int.negSucc 21843880808940,
    Int.ofNat 17012195932812, Int.negSucc 5755605169901, Int.negSucc 7002592037421, Int.ofNat 15791443007197, Int.negSucc 12871830982181, Int.ofNat 599219846340, Int.ofNat 9720404480469, Int.negSucc 6979141421226,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 91799204094686, Int.ofNat 184350486141330, Int.negSucc 183341155660570, Int.ofNat 183473092040474, Int.negSucc 181157046885418, Int.ofNat 178916032095749, Int.negSucc 172968994204627, Int.ofNat 165455020948617,
    Int.negSucc 152745523280230, Int.ofNat 136642286154224, Int.negSucc 114344638069859, Int.ofNat 87459923192348, Int.negSucc 55020060640953, Int.ofNat 18646956928648, Int.ofNat 19771171315880, Int.negSucc 58524645136077,
    Int.ofNat 92584548499760, Int.negSucc 120581396309187, Int.ofNat 135813494536865, Int.negSucc 138411482158547, Int.ofNat 123647721987393, Int.negSucc 94538247375658, Int.ofNat 52687738348874, Int.negSucc 4014381792716,
    Int.negSucc 42286288116451, Int.ofNat 80417089226117, Int.negSucc 99121972236053, Int.ofNat 97893769341683, Int.negSucc 73928499306848, Int.ofNat 34309323863868, Int.ofNat 9861027892383, Int.negSucc 49476190620661,
    Int.ofNat 69244381424815, Int.negSucc 67929200556399, Int.ofNat 44716736827485, Int.negSucc 8116807777949, Int.negSucc 24892904054198, Int.ofNat 47024099649725, Int.negSucc 46744711954023, Int.ofNat 27342094778007,
    Int.negSucc 1100084978990, Int.negSucc 23969553744951, Int.ofNat 33219131477291, Int.negSucc 24661811567889, Int.ofNat 7887200186046, Int.ofNat 11378565109336, Int.negSucc 21794391308864, Int.ofNat 17454815276568,
    Int.negSucc 5755605169901, Int.negSucc 6069874979987, Int.ofNat 15562573117866, Int.negSucc 14997844487840, Int.ofNat 1965481396521, Int.ofNat 10712282488681, Int.negSucc 7833730166682, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 41796670579473, Int.negSucc 82921930963395, Int.ofNat 78584021746686, Int.negSucc 72847451403464, Int.ofNat 63165544066159, Int.negSucc 52012332764352, Int.ofNat 36585250622186, Int.negSucc 19880662155482,
    Int.negSucc 1013175848179, Int.ofNat 22288964455787, Int.negSucc 46620694065558, Int.ofNat 69306454334837, Int.negSucc 92302964006452, Int.ofNat 110431969489768, Int.negSucc 124536181498091, Int.ofNat 130197013248394,
    Int.negSucc 127161880673093, Int.ofNat 113831685457344, Int.negSucc 89524177526899, Int.ofNat 57533241940027, Int.negSucc 17816393268462, Int.negSucc 21207359326308, Int.ofNat 58368951651320, Int.negSucc 83716805975502,
    Int.ofNat 95794611213834, Int.negSucc 90166796772718, Int.ofNat 67261130866409, Int.negSucc 33654693485538, Int.negSucc 7179679380061, Int.ofNat 41134358305560, Int.negSucc 63969632102322, Int.ofNat 67470275745736,
    Int.negSucc 51189228162688, Int.ofNat 23349012473088, Int.ofNat 11164564926950, Int.negSucc 36297770948703, Int.ofNat 46725306686860, Int.negSucc 40015794345033, Int.ofNat 17258664470256, Int.ofNat 7277180669848,
    Int.negSucc 26125973422441, Int.ofNat 32248891485583, Int.negSucc 21635095163159, Int.ofNat 4370754422877, Int.ofNat 11966526205148, Int.negSucc 21802180299063, Int.ofNat 18310357921758, Int.negSucc 5122593132148,
    Int.negSucc 7002592037421, Int.ofNat 15562573117866, Int.negSucc 15752002155117, Int.ofNat 2727570569042, Int.ofNat 11355019438001, Int.negSucc 8460428580017, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 32356659408862, Int.negSucc 66115484471760, Int.ofNat 68520833337710, Int.negSucc 73501535968306, Int.ofNat 79281936103477, Int.negSucc 86886902343978, Int.ofNat 94794927535953, Int.negSucc 103105168125428,
    Int.ofNat 110814643040208, Int.negSucc 116732815053435, Int.ofNat 120742811325389, Int.negSucc 120186758357165, Int.ofNat 116336252504595, Int.negSucc 105326956500731, Int.ofNat 90360613310972, Int.negSucc 67276975719419,
    Int.ofNat 41442899152729, Int.negSucc 9882269408618, Int.negSucc 20571070789016, Int.ofNat 50293213258392, Int.negSucc 73203781178444, Int.ofNat 86855431004777, Int.negSucc 89379185853838, Int.ofNat 77345747691010,
    Int.negSucc 55723768943984, Int.ofNat 23350128531266, Int.ofNat 9555149470062, Int.negSucc 39959582966595, Int.ofNat 59623378891541, Int.negSucc 63604387726237, Int.ofNat 53754223626010, Int.negSucc 28862635879315,
    Int.ofNat 304907561303, Int.ofNat 26546243518810, Int.negSucc 42999121145738, Int.ofNat 42684251879064, Int.negSucc 30056825437990, Int.ofNat 7204312870530, Int.ofNat 15482886749769, Int.negSucc 28279235853656,
    Int.ofNat 30114553540678, Int.negSucc 18492872940949, Int.ofNat 30873069308, Int.ofNat 14409841185957, Int.negSucc 21854771088886, Int.ofNat 18427267016680, Int.negSucc 3664405257870, Int.negSucc 9473854892771,
    Int.ofNat 15791443007197, Int.negSucc 14997844487840, Int.ofNat 2727570569042, Int.ofNat 11577666877962, Int.negSucc 8792210092959, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 55128839586512, Int.ofNat 111261309555833, Int.negSucc 109760291415220, Int.ofNat 110091295614572, Int.negSucc 107497877223665, Int.ofNat 106220179846903, Int.negSucc 101270008520135, Int.ofNat 96834407946942,
    Int.negSucc 87889425014229, Int.ofNat 78548584738483, Int.negSucc 64235804914580, Int.ofNat 48876045256610, Int.negSucc 29148806116608, Int.ofNat 8527538807091, Int.ofNat 14074462776690, Int.negSucc 36123214889628,
    Int.ofNat 55783745692584, Int.negSucc 72210224367895, Int.ofNat 80973023362964, Int.negSucc 83744033315806, Int.ofNat 75417261984817, Int.negSucc 60490484966551, Int.ofNat 36323776696679, Int.negSucc 9089577175391,
    Int.negSucc 18946079500621, Int.ofNat 43002196791937, Int.negSucc 56923303225549, Int.ofNat 60918628755033, Int.negSucc 50247002335123, Int.ofNat 30812740424798, Int.negSucc 4908653962555, Int.negSucc 20462470038136,
    Int.ofNat 37118673378075, Int.negSucc 43575395528703, Int.ofNat 35371577467331, Int.negSucc 17438997203128, Int.negSucc 3537940241895, Int.ofNat 22755160292149, Int.negSucc 30363993027994, Int.ofNat 26410898781036,
    Int.negSucc 13648360708739, Int.negSucc 5172272027583, Int.ofNat 18318200562370, Int.negSucc 21586637485678, Int.ofNat 16623087963486, Int.negSucc 1186432357244, Int.negSucc 12623494630025, Int.ofNat 15989072006542,
    Int.negSucc 12871830982181, Int.ofNat 1965481396521, Int.ofNat 11355019438001, Int.negSucc 8792210092959, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 20549481807479, Int.negSucc 40251321065945, Int.ofNat 38100470864940, Int.negSucc 34286356648021, Int.ofNat 28957431123783, Int.negSucc 22117067827268, Int.ofNat 13451571069621, Int.negSucc 3706547795842,
    Int.negSucc 8043207814777, Int.ofNat 19932545522313, Int.negSucc 33554393980349, Int.ofNat 45679054142338, Int.negSucc 58507275443319, Int.ofNat 67566119072463, Int.negSucc 75485043276843, Int.ofNat 77315205055681,
    Int.negSucc 75839881651637, Int.ofNat 67167285818424, Int.negSucc 53890963305205, Int.ofNat 35087971591886, Int.negSucc 12744555470380, Int.negSucc 9947484946803, Int.ofNat 32113868925266, Int.negSucc 47612188059409,
    Int.ofNat 57141741318560, Int.negSucc 55642496816583, Int.ofNat 45388013396255, Int.negSucc 27101521992440, Int.ofNat 3712443421104, Int.ofNat 17691961079745, Int.negSucc 35122807843077, Int.ofNat 41634816434001,
    Int.negSucc 37253596360866, Int.ofNat 23793243901879, Int.negSucc 3025806059565, Int.negSucc 15124174431786, Int.ofNat 28001402055188, Int.negSucc 30497166720744, Int.ofNat 20485476260878, Int.negSucc 5991726094648,
    Int.negSucc 10943568510528, Int.ofNat 22050082817530, Int.negSucc 20291674640714, Int.ofNat 12359937578004, Int.ofNat 2254562244717, Int.negSucc 15368783980266, Int.ofNat 15751382283801, Int.negSucc 9748610005795,
    Int.ofNat 599219846340, Int.ofNat 10712282488681, Int.negSucc 8460428580017, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 23182492697952, Int.negSucc 47658806195155, Int.ofNat 48311265659765, Int.negSucc 51435739812537, Int.ofNat 53745199651313, Int.negSucc 58141936727211, Int.ofNat 61356251757462, Int.negSucc 65911775034938,
    Int.ofNat 68719568218554, Int.negSucc 71683956014331, Int.ofNat 72220690771550, Int.negSucc 71351474519518, Int.ofNat 67519063991442, Int.negSucc 60689514668042, Int.ofNat 50981716856016, Int.negSucc 37376977147235,
    Int.ofNat 22168763219170, Int.negSucc 3781243640782, Int.negSucc 13482735192952, Int.ofNat 31032788539231, Int.negSucc 43926697842712, Int.ofNat 52723633746270, Int.negSucc 54413917165506, Int.ofNat 48583346165677,
    Int.negSucc 36679678006048, Int.ofNat 18084293596650, Int.ofNat 1256376223664, Int.negSucc 20888971566557, Int.ofNat 34540662051515, Int.negSucc 40162029126982, Int.ofNat 37390390496630, Int.negSucc 24105431052421,
    Int.ofNat 7568568871748, Int.ofNat 11396510106720, Int.negSucc 25293809935148, Int.ofNat 29545060799212, Int.negSucc 26170401111750, Int.ofNat 11989104424624, Int.ofNat 3814647845244, Int.negSucc 16300367190362,
    Int.ofNat 23507036099898, Int.negSucc 17256409220263, Int.ofNat 6090160141063, Int.ofNat 6202910303341, Int.negSucc 16777417549885, Int.ofNat 14709822355455, Int.negSucc 6148076789874, Int.negSucc 1097409039956,
    Int.ofNat 9720404480469, Int.negSucc 7833730166682, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 32254637997776, Int.ofNat 64847813182531, Int.negSucc 63876736804390, Int.ofNat 63524455199836, Int.negSucc 61576227224302, Int.ofNat 60082294919139, Int.negSucc 56476973699927, Int.ofNat 53096179189727,
    Int.negSucc 47005429425676, Int.ofNat 40939280840291, Int.negSucc 31758993908363, Int.ofNat 22598340858168, Int.negSucc 10528456111674, Int.negSucc 1127476720842, Int.ofNat 14434744303411, Int.negSucc 26411428036963,
    Int.ofNat 37545718932640, Int.negSucc 46078650314202, Int.ofNat 50551133234838, Int.negSucc 51436974886377, Int.ofNat 45820726588625, Int.negSucc 36914620348275, Int.ofNat 21951344863809, Int.negSucc 5975278728507,
    Int.negSucc 11481126961749, Int.ofNat 26299380319596, Int.negSucc 35556460404253, Int.ofNat 39467049663260, Int.negSucc 33457024731144, Int.ofNat 22998351977544, Int.negSucc 6220931308867, Int.negSucc 10312872848049,
    Int.ofNat 22655929345186, Int.negSucc 29981557782133, Int.ofNat 25798362687333, Int.negSucc 16476629389973, Int.ofNat 1667467493306, Int.ofNat 13264796621896, Int.negSucc 19715351823576, Int.ofNat 21274657642565,
    Int.negSucc 12234225250894, Int.negSucc 889217225813, Int.ofNat 9870307603920, Int.negSucc 16357485568768, Int.ofNat 12694863399583, Int.negSucc 2613575068252, Int.negSucc 2804932832550, Int.ofNat 8483262092046,
    Int.negSucc 6979141421226, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r0_e0_M : List (List Int) := bx_HH_3_r0_e0_p0 ++ bx_HH_3_r0_e0_p1 ++ bx_HH_3_r0_e0_p2 ++ bx_HH_3_r0_e0_p3 ++ bx_HH_3_r0_e0_p4 ++ bx_HH_3_r0_e0_p5 ++ bx_HH_3_r0_e0_p6
private def bx_HH_3_r0_e0 : List (List Int) × Nat := (bx_HH_3_r0_e0_M, 7920294325663237)
private def bx_HH_3_r0 : List (List (List Int) × Nat) := [bx_HH_3_r0_e0]

private def bx_HH_3_r1_e0_p0 : List (List Int) := [
  [
    Int.negSucc 24919085317951475949, Int.ofNat 44854829878211405917, Int.negSucc 31802517793741516650, Int.ofNat 15460456591067543596, Int.negSucc 1254630259634745414, Int.negSucc 7088344693629952056, Int.ofNat 8813762985321411908, Int.negSucc 5845636324276943769,
    Int.ofNat 1327267755533007030, Int.ofNat 2059869292794810370, Int.negSucc 3122631799627543917, Int.ofNat 2188515733471319732, Int.negSucc 408086133755130487, Int.negSucc 1099090279549735905, Int.ofNat 1772065664363574150, Int.negSucc 1656799501029964298,
    Int.ofNat 1131319232778562059, Int.negSucc 579874377654407803, Int.ofNat 208754242860313453, Int.negSucc 38495558396301389, Int.negSucc 5912752800535659, Int.ofNat 4032363686146025, Int.ofNat 1540727199292550, Int.negSucc 1472708971208425,
    Int.negSucc 352278386419675, Int.ofNat 774077028505155, Int.negSucc 150511899044309, Int.negSucc 229191385344471, Int.ofNat 73493372090088, Int.ofNat 143565245694618, Int.negSucc 111102802393087, Int.negSucc 46208568819665,
    Int.ofNat 111367442448081, Int.negSucc 61200839862515, Int.ofNat 9497261486283, Int.negSucc 9953914296879, Int.ofNat 12557351674343, Int.ofNat 28920971481815, Int.negSucc 81320021346444, Int.ofNat 73042567425343,
    Int.ofNat 7586383228785, Int.negSucc 88998592282720, Int.ofNat 93564983389323, Int.negSucc 16809436938455, Int.negSucc 68465644546908, Int.ofNat 84923243607014, Int.negSucc 26331780648090, Int.negSucc 44965884434021,
    Int.ofNat 65140576350283, Int.negSucc 24861902391626, Int.negSucc 29398483953544, Int.ofNat 45439734305465, Int.negSucc 17185546249664, Int.negSucc 19210821298555, Int.ofNat 29493633083175, Int.negSucc 10521346672195,
    Int.negSucc 13737985714315, Int.ofNat 18921547073724, Int.negSucc 4381718501911, Int.negSucc 10529324054836, Int.ofNat 10643437881421, Int.ofNat 3190600254, Int.negSucc 7099750070903, Int.ofNat 4661966297357,
    Int.ofNat 1165367751746, Int.negSucc 3536334867010, Int.ofNat 2005281773723, Int.ofNat 561984352479, Int.negSucc 1880681148181, Int.ofNat 1408655812850, Int.negSucc 259764039163, Int.negSucc 415015073698,
    Int.ofNat 668064580186, Int.negSucc 573598048159, Int.ofNat 328398296336, Int.negSucc 194027586800, Int.ofNat 70884644560, Int.negSucc 34302939357, Int.ofNat 8784707880, Int.negSucc 3699733537
],
  [
    Int.ofNat 44854829878211405917, Int.negSucc 80374822571965528611, Int.ofNat 55983251458496044962, Int.negSucc 25618234507276699248, Int.negSucc 453765776765081941, Int.ofNat 15267801641779567808, Int.negSucc 17562679277231351000, Int.ofNat 11166749499996757190,
    Int.negSucc 2157131478631217162, Int.negSucc 4373588168342960507, Int.ofNat 6256551893027241065, Int.negSucc 4255507328626887639, Int.ofNat 678904976765774246, Int.ofNat 2283128523914830417, Int.negSucc 3565009266992984770, Int.ofNat 3292716540400931724,
    Int.negSucc 2229048508882755234, Int.ofNat 1132483728946879089, Int.negSucc 402319748690445935, Int.ofNat 71246776434174945, Int.ofNat 12927406410705933, Int.negSucc 7895301759120415, Int.negSucc 3207924153519188, Int.ofNat 2905595264009312,
    Int.ofNat 751010037958374, Int.negSucc 1544019160026850, Int.ofNat 281394616685925, Int.ofNat 462720877179761, Int.negSucc 140146369929469, Int.negSucc 290734426775406, Int.ofNat 219633480867876, Int.ofNat 95681958111116,
    Int.negSucc 222776936073479, Int.ofNat 121105252105042, Int.negSucc 18634965469235, Int.ofNat 20437339981292, Int.negSucc 24891215586470, Int.negSucc 59247081179748, Int.ofNat 163546641205872, Int.negSucc 145508202215665,
    Int.negSucc 17008425897254, Int.ofNat 179200820896133, Int.negSucc 186698390239597, Int.ofNat 32209901130824, Int.ofNat 138179689322617, Int.negSucc 169692605813164, Int.ofNat 51721099776109, Int.ofNat 90813846442275,
    Int.negSucc 130555480313628, Int.ofNat 49059214536327, Int.ofNat 59448484450289, Int.negSucc 91194803961396, Int.ofNat 34161248007463, Int.ofNat 39255192560612, Int.negSucc 59259650856273, Int.ofNat 20631785455884,
    Int.ofNat 28043058649509, Int.negSucc 38152669703142, Int.ofNat 8012162147292, Int.ofNat 21647576333465, Int.negSucc 20475406266487, Int.negSucc 325209968885, Int.ofNat 13531347158988, Int.negSucc 9431069626164,
    Int.negSucc 1938890506483, Int.ofNat 7438956182535, Int.negSucc 4100919142006, Int.negSucc 1474155286636, Int.ofNat 3638643346198, Int.negSucc 2676163375363, Int.ofNat 713009100883, Int.ofNat 954514378825,
    Int.negSucc 1340886998707, Int.ofNat 1073218885315, Int.negSucc 733901652592, Int.ofNat 328427414084, Int.negSucc 173584846906, Int.ofNat 52691048523, Int.negSucc 23649371706, Int.ofNat 5129677884
],
  [
    Int.negSucc 31802517793741516650, Int.ofNat 55983251458496044962, Int.negSucc 36226741555138618620, Int.ofNat 12108574103714711558, Int.ofNat 7712248517994575935, Int.negSucc 17598472087353157924, Int.ofNat 16944017280345688714, Int.negSucc 9490480105896725561,
    Int.ofNat 711993302523549349, Int.ofNat 5054592293551671655, Int.negSucc 6233455515283480548, Int.ofNat 3869972656373415209, Int.negSucc 271285946465117803, Int.negSucc 2524635500927068658, Int.ofNat 3616244758476155536, Int.negSucc 3224534951519246627,
    Int.ofNat 2127623914841245828, Int.negSucc 1052294122356326825, Int.ofNat 358550877247698898, Int.negSucc 55136003366226364, Int.negSucc 15782609510736086, Int.ofNat 7296378297805139, Int.ofNat 3572404263272815, Int.negSucc 2773290368874347,
    Int.negSucc 889957373840858, Int.ofNat 1529369440159412, Int.negSucc 223841488965288, Int.negSucc 473995399822847, Int.ofNat 120077626181778, Int.ofNat 299536693140870, Int.negSucc 209325058623289, Int.negSucc 106688441411632,
    Int.ofNat 223529362833472, Int.negSucc 116215559403690, Int.ofNat 16033702027751, Int.negSucc 20086578597109, Int.ofNat 22901247205324, Int.ofNat 62934858012073, Int.negSucc 164910072193834, Int.ofNat 141455517745479,
    Int.ofNat 23290492035366, Int.negSucc 182135964183546, Int.ofNat 183630182974711, Int.negSucc 26063569701046, Int.negSucc 141519982433452, Int.ofNat 167925185224106, Int.negSucc 47000377551498, Int.negSucc 93809993976334,
    Int.ofNat 129411264535860, Int.negSucc 45846172849294, Int.negSucc 61602048277043, Int.ofNat 90383640445384, Int.negSucc 31862438720058, Int.negSucc 40184301066237, Int.ofNat 58642388257004, Int.negSucc 19455371353377,
    Int.negSucc 28525693842184, Int.ofNat 37491674910568, Int.negSucc 7732398279054, Int.negSucc 21541488252280, Int.ofNat 20920662657803, Int.ofNat 563868961582, Int.negSucc 14346368845957, Int.ofNat 9078373266691,
    Int.ofNat 2594329656754, Int.negSucc 7105931713028, Int.ofNat 3875516403973, Int.ofNat 1239484562992, Int.negSucc 3779038885902, Int.ofNat 2774911129392, Int.negSucc 467661253268, Int.negSucc 858958261475,
    Int.ofNat 1337777834075, Int.negSucc 1138881228563, Int.ofNat 646731843062, Int.negSucc 380584282858, Int.ofNat 138141179048, Int.negSucc 66658664751, Int.ofNat 16959654598, Int.negSucc 7125941574
],
  [
    Int.ofNat 15460456591067543596, Int.negSucc 25618234507276699248, Int.ofNat 12108574103714711558, Int.ofNat 3674425541478763788, Int.negSucc 15307288872299016682, Int.ofNat 18960509146720012920, Int.negSucc 14860015283412540213, Int.ofNat 6529028363476145942,
    Int.ofNat 1479136621230882141, Int.negSucc 5917021238966744929, Int.ofNat 6019627965591589776, Int.negSucc 3171476497932639868, Int.negSucc 386863049450973064, Int.ofNat 2881210170828872469, Int.negSucc 3664994902791867337, Int.ofNat 3094233761249610430,
    Int.negSucc 1957518405237390259, Int.ofNat 924357489229991215, Int.negSucc 291524402135990328, Int.ofNat 31843251512234421, Int.ofNat 19170644577109083, Int.negSucc 6051967113976710, Int.negSucc 4123348577762778, Int.ofNat 2517563817303775,
    Int.ofNat 1109565022044521, Int.negSucc 1490729889236805, Int.ofNat 127289628994982, Int.ofNat 488196367190655, Int.negSucc 84894077574918, Int.negSucc 313451853313687, Int.ofNat 192551805231042, Int.ofNat 123608049818004,
    Int.negSucc 223372380947983, Int.ofNat 108529757510755, Int.negSucc 12980319539436, Int.ofNat 20829771134296, Int.negSucc 20278913552626, Int.negSucc 69399044390514, Int.ofNat 167679307507630, Int.negSucc 135856891229552,
    Int.negSucc 33187999993705, Int.ofNat 187022269234638, Int.negSucc 179266371454716, Int.ofNat 17086637623467, Int.ofNat 146997360001033, Int.negSucc 165491734485077, Int.ofNat 40341309376090, Int.ofNat 98320724828971,
    Int.negSucc 128556987766668, Int.ofNat 41262752788862, Int.ofNat 64897676982077, Int.negSucc 90028544763083, Int.ofNat 29139404103170, Int.ofNat 42670469050313, Int.negSucc 58491912718760, Int.ofNat 17462037015913,
    Int.ofNat 30076881730365, Int.negSucc 37423080385137, Int.ofNat 5976535831332, Int.ofNat 22618866534715, Int.negSucc 19738561026025, Int.negSucc 1481506083762, Int.ofNat 13806008588185, Int.negSucc 8893269673697,
    Int.negSucc 2444650037100, Int.ofNat 7478377313219, Int.negSucc 3848027739702, Int.negSucc 1702649474393, Int.ofNat 3683802951092, Int.negSucc 2580181414997, Int.ofNat 609184261144, Int.ofNat 1005371817905,
    Int.negSucc 1348662636681, Int.ofNat 1054286118438, Int.negSucc 713407140546, Int.ofNat 314864996377, Int.negSucc 165323646430, Int.ofNat 49543476459, Int.negSucc 22122891624, Int.ofNat 4733476231
],
  [
    Int.negSucc 1254630259634745414, Int.negSucc 453765776765081941, Int.ofNat 7712248517994575935, Int.negSucc 15307288872299016682, Int.ofNat 19176811221925512784, Int.negSucc 17330107934021272043, Int.ofNat 10728276888723755225, Int.negSucc 2487986432478115981,
    Int.negSucc 3955275298392534727, Int.ofNat 6568089408338574200, Int.negSucc 5409792092973249029, Int.ofNat 2122747834089079889, Int.ofNat 1241885720725260281, Int.negSucc 3281127467082659644, Int.ofNat 3661892670709170813, Int.negSucc 2883039652008351212,
    Int.ofNat 1720772113837567226, Int.negSucc 758295180632550367, Int.ofNat 209798504294739432, Int.negSucc 6078890727315931, Int.negSucc 21466892304667756, Int.ofNat 3968664989966302, Int.ofNat 4740976662992881, Int.negSucc 2090736421073395,
    Int.negSucc 1390994087158430, Int.ofNat 1411496392993467, Int.ofNat 4496156007110, Int.negSucc 497571367219502, Int.ofNat 34186745413455, Int.ofNat 328237991362176, Int.negSucc 165619068310120, Int.negSucc 146939169106377,
    Int.ofNat 222115772929668, Int.negSucc 97089008366550, Int.ofNat 8295467935710, Int.negSucc 20712172369668, Int.ofNat 15382179244923, Int.ofNat 78174713773715, Int.negSucc 170156744312706, Int.ofNat 126004186399222,
    Int.ofNat 47506429070180, Int.negSucc 192824625509962, Int.ofNat 171491923573913, Int.negSucc 3300983785528, Int.negSucc 153968507804490, Int.ofNat 160814781849110, Int.negSucc 29795217161451, Int.negSucc 104590736347149,
    Int.ofNat 125845141283353, Int.negSucc 34002009701412, Int.negSucc 69479526130160, Int.ofNat 88280212628978, Int.negSucc 24206726384670, Int.negSucc 45144564282573, Int.ofNat 57241919810649, Int.negSucc 14624346201607,
    Int.negSucc 31465967988669, Int.ofNat 36223235652724, Int.negSucc 4626780334924, Int.negSucc 22849035550112, Int.ofNat 19715644026879, Int.ofNat 2213601893428, Int.negSucc 14705002568050, Int.ofNat 8304532379773,
    Int.ofNat 3361750609266, Int.negSucc 7170702991609, Int.ofNat 3458197004536, Int.ofNat 1576730713326, Int.negSucc 3817753530340, Int.ofNat 2641232055916, Int.negSucc 313994686143, Int.negSucc 941684186736,
    Int.ofNat 1339815929930, Int.negSucc 1112774838311, Int.ofNat 616755311087, Int.negSucc 358660943093, Int.ofNat 127667961157, Int.negSucc 61079414564, Int.ofNat 15236193051, Int.negSucc 6357037349
],
  [
    Int.negSucc 7088344693629952056, Int.ofNat 15267801641779567808, Int.negSucc 17598472087353157924, Int.ofNat 18960509146720012920, Int.negSucc 17330107934021272043, Int.ofNat 12201681680158606873, Int.negSucc 4965267615717102838, Int.negSucc 1861572886304591173,
    Int.ofNat 6007174541639227232, Int.negSucc 6563473147669284619, Int.ofNat 4241491335891792052, Int.negSucc 752684565678636482, Int.negSucc 2188154816508219576, Int.ofNat 3625827693900844941, Int.negSucc 3551255527056350642, Int.ofNat 2576601612750516139,
    Int.negSucc 1426332287393440048, Int.ofNat 568834286984619969, Int.negSucc 124365226601493787, Int.negSucc 16844200403430250, Int.ofNat 21180155720565530, Int.negSucc 1059992072517541, Int.negSucc 5225057925224541, Int.ofNat 1451134121625286,
    Int.ofNat 1693270491055665, Int.negSucc 1267451450330318, Int.negSucc 166413103345474, Int.ofNat 492594973028632, Int.ofNat 33078687936750, Int.negSucc 341011275896249, Int.ofNat 129194850501902, Int.ofNat 173638351913461,
    Int.negSucc 217141110855504, Int.ofNat 82612144784215, Int.negSucc 3994809422156, Int.ofNat 21639680998206, Int.negSucc 9291481758917, Int.negSucc 89457306396744, Int.ofNat 172713988836631, Int.negSucc 113532463190282,
    Int.negSucc 65070881184623, Int.ofNat 199118415039880, Int.negSucc 161216500814293, Int.negSucc 13188751341965, Int.ofNat 161916975058728, Int.negSucc 154454108650140, Int.ofNat 17262568663372, Int.ofNat 111566712781721,
    Int.negSucc 122674593879523, Int.ofNat 25317881979596, Int.ofNat 74680254768508, Int.negSucc 86477736939907, Int.ofNat 18875959725358, Int.ofNat 48817536687695, Int.negSucc 56231155823873, Int.ofNat 11010554266872,
    Int.ofNat 33708851862817, Int.negSucc 35539628619962, Int.ofNat 1902586093205, Int.ofNat 24269200389752, Int.negSucc 18067718529789, Int.negSucc 3738597663758, Int.ofNat 14198971845369, Int.negSucc 7746174233867,
    Int.negSucc 3411852247811, Int.ofNat 7484312476005, Int.negSucc 3317880242433, Int.negSucc 2137034580953, Int.ofNat 3746420677127, Int.negSucc 2377064960261, Int.ofNat 404446190135, Int.ofNat 1098544246980,
    Int.negSucc 1358167672880, Int.ofNat 1014666358501, Int.negSucc 672644227291, Int.ofNat 288780337714, Int.negSucc 149661460718, Int.ofNat 43702865129, Int.negSucc 19316615870, Int.ofNat 4019902243
],
  [
    Int.ofNat 8813762985321411908, Int.negSucc 17562679277231351000, Int.ofNat 16944017280345688714, Int.negSucc 14860015283412540213, Int.ofNat 10728276888723755225, Int.negSucc 4965267615717102838, Int.negSucc 991101916662243146, Int.ofNat 5349472251347834069,
    Int.negSucc 6893962961745468131, Int.ofNat 5587154294034443544, Int.negSucc 2504397801977924961, Int.negSucc 799818598820016305, Int.ofNat 3066265828883377540, Int.negSucc 3805396971139633132, Int.ofNat 3287169070298339099, Int.negSucc 2174731905454047680,
    Int.ofNat 1093344824535724672, Int.negSucc 375363692164330878, Int.ofNat 47110035575836593, Int.ofNat 32222525673225994, Int.negSucc 17520840221939579, Int.negSucc 2318290639983714, Int.ofNat 5311687161661706, Int.negSucc 586751982751611,
    Int.negSucc 1957366081315848, Int.ofNat 1039559674113239, Int.ofNat 342966622037678, Int.negSucc 460628442907979, Int.negSucc 114671513323130, Int.ofNat 344809743528582, Int.negSucc 79844130341835, Int.negSucc 202799808034991,
    Int.ofNat 207892928065723, Int.negSucc 64794114209982, Int.negSucc 671070856349, Int.negSucc 21468839846348, Int.negSucc 47957893264, Int.ofNat 102770047637979, Int.negSucc 173324528101329, Int.ofNat 95518946652907,
    Int.ofNat 86587788848951, Int.negSucc 204549701074556, Int.ofNat 146217260909408, Int.ofNat 34272676199706, Int.negSucc 170021389316782, Int.ofNat 144742070027404, Int.negSucc 879910484075, Int.negSucc 119477668532563,
    Int.ofNat 116860888074798, Int.negSucc 13863759839368, Int.negSucc 80659088022110, Int.ofNat 82809203311022, Int.negSucc 11197565458939, Int.negSucc 52230141221179, Int.ofNat 53741273290202, Int.negSucc 6447981866453,
    Int.negSucc 35622234317851, Int.ofNat 33433212339600, Int.ofNat 529153200396, Int.negSucc 24541434246976, Int.ofNat 17381660855753, Int.ofNat 4858412579917, Int.negSucc 15028194226930, Int.ofNat 6906847927933,
    Int.ofNat 4551632383475, Int.negSucc 7163474375811, Int.ofNat 2729307075979, Int.ofNat 2103917349115, Int.negSucc 3835402822936, Int.ofNat 2399059991641, Int.negSucc 65736885626, Int.negSucc 1065811923568,
    Int.ofNat 1333991076564, Int.negSucc 1065821177654, Int.ofNat 567708958331, Int.negSucc 323795425321, Int.ofNat 111544443223, Int.negSucc 52615463599, Int.ofNat 12692413379, Int.negSucc 5234384059
],
  [
    Int.negSucc 5845636324276943769, Int.ofNat 11166749499996757190, Int.negSucc 9490480105896725561, Int.ofNat 6529028363476145942, Int.negSucc 2487986432478115981, Int.negSucc 1861572886304591173, Int.ofNat 5349472251347834069, Int.negSucc 6921168067804498302,
    Int.ofNat 6185436073654184338, Int.negSucc 3637096374490922505, Int.ofNat 409307600179116142, Int.ofNat 2285859232972983064, Int.negSucc 3690944002668027989, Int.ofNat 3727783036092365660, Int.negSucc 2852399070333956877, Int.ofNat 1699071914445470369,
    Int.negSucc 751569207409796247, Int.ofNat 199574949704659471, Int.ofNat 11496846011025170, Int.negSucc 37253950655359568, Int.ofNat 10817910826602617, Int.ofNat 5463587179939968, Int.negSucc 4752820109615786, Int.negSucc 445140637412336,
    Int.ofNat 2099848405271878, Int.negSucc 715371601525472, Int.negSucc 512610361119601, Int.ofNat 390897609615119, Int.ofNat 205672585030299, Int.negSucc 333805610451843, Int.ofNat 19672940189187, Int.ofNat 229329395476214,
    Int.negSucc 191265043263315, Int.ofNat 44691417707475, Int.ofNat 3650827230249, Int.ofNat 21746500363306, Int.ofNat 11414999488470, Int.negSucc 117556209673727, Int.ofNat 171569078154778, Int.negSucc 73545952890239,
    Int.negSucc 110081178343743, Int.ofNat 207844679243850, Int.negSucc 127099018346542, Int.negSucc 57315074629340, Int.ofNat 176980983307959, Int.negSucc 131901911472446, Int.negSucc 17200875496623, Int.ofNat 126597453023279,
    Int.negSucc 109472855292874, Int.ofNat 1131762457525, Int.ofNat 86281010346555, Int.negSucc 78305793108946, Int.ofNat 3294496894719, Int.ofNat 56169103338542, Int.negSucc 51144249228904, Int.ofNat 1261807982357,
    Int.ofNat 37981836956323, Int.negSucc 31734219407515, Int.negSucc 4094791139888, Int.ofNat 25983014727585, Int.negSucc 15127733847100, Int.negSucc 6926452262055, Int.ofNat 14397207524209, Int.negSucc 5881428842400,
    Int.negSucc 4730944963787, Int.ofNat 7316097832236, Int.negSucc 2475390085622, Int.negSucc 2724919049513, Int.ofNat 3772462674997, Int.negSucc 2049267922234, Int.ofNat 107457168832, Int.ofNat 1216831117024,
    Int.negSucc 1358168444054, Int.ofNat 951684266591, Int.negSucc 612479977102, Int.ofNat 252287176506, Int.negSucc 128252516371, Int.ofNat 36000109557, Int.negSucc 15671917444, Int.ofNat 3124785720
]
]

private def bx_HH_3_r1_e0_p1 : List (List Int) := [
  [
    Int.ofNat 1327267755533007030, Int.negSucc 2157131478631217162, Int.ofNat 711993302523549349, Int.ofNat 1479136621230882141, Int.negSucc 3955275298392534727, Int.ofNat 6007174541639227232, Int.negSucc 6893962961745468131, Int.ofNat 6185436073654184338,
    Int.negSucc 4020400230096089309, Int.ofNat 1094609925776057169, Int.ofNat 1641671123246808937, Int.negSucc 3409069618813653480, Int.ofNat 3907388047369684055, Int.negSucc 3353872776805902533, Int.ofNat 2272813509474891453, Int.negSucc 1194344636089439386,
    Int.ofNat 437314902461619904, Int.negSucc 61160023108698530, Int.negSucc 44990092341948587, Int.ofNat 31972391657912422, Int.negSucc 2569701979584741, Int.negSucc 7508534285389849, Int.ofNat 3431637401595063, Int.ofNat 1498842782648982,
    Int.negSucc 2036183445848846, Int.ofNat 308071219523625, Int.ofNat 640808332729376, Int.negSucc 274406938350597, Int.negSucc 295847318339871, Int.ofNat 299913277532451, Int.ofNat 51554037708044, Int.negSucc 250430965588782,
    Int.ofNat 167503370428811, Int.negSucc 23448323499226, Int.negSucc 5395024427207, Int.negSucc 19916005394704, Int.negSucc 27134595956020, Int.ofNat 133069467926199, Int.negSucc 165217375535950, Int.ofNat 44966336512147,
    Int.ofNat 135831149472416, Int.negSucc 207455185953082, Int.ofNat 102023968597209, Int.ofNat 83774071817880, Int.negSucc 181887476996367, Int.ofNat 114536003102247, Int.ofNat 38456949330491, Int.negSucc 133220303821366,
    Int.ofNat 98563808200626, Int.ofNat 14101078109121, Int.negSucc 91780345801416, Int.ofNat 71418897543123, Int.ofNat 6904824447453, Int.negSucc 59420164294111, Int.ofNat 46623660929215, Int.ofNat 4895338193484,
    Int.negSucc 39746737741585, Int.ofNat 28265907134802, Int.ofNat 7495026285667, Int.negSucc 25850427449526, Int.ofNat 13542223040295, Int.ofNat 8246520606133, Int.negSucc 14910207711808, Int.ofNat 4781497651489,
    Int.ofNat 5995111863513, Int.negSucc 6920568465855, Int.ofNat 1664350740036, Int.ofNat 2756678085299, Int.negSucc 3765850501010, Int.ofNat 2027247838842, Int.ofNat 260873018299, Int.negSucc 1210310223430,
    Int.ofNat 1308212910549, Int.negSucc 994316804111, Int.ofNat 501549774134, Int.negSucc 278600862320, Int.ofNat 91623266004, Int.negSucc 42380863697, Int.ofNat 9742063804, Int.negSucc 3953072198
],
  [
    Int.ofNat 2059869292794810370, Int.negSucc 4373588168342960507, Int.ofNat 5054592293551671655, Int.negSucc 5917021238966744929, Int.ofNat 6568089408338574200, Int.negSucc 6563473147669284619, Int.ofNat 5587154294034443544, Int.negSucc 3637096374490922505,
    Int.ofNat 1094609925776057169, Int.ofNat 1395855939591653713, Int.negSucc 3193636035492652377, Int.ofNat 3933653359607801331, Int.negSucc 3654146107996194024, Int.ofNat 2721891012772493290, Int.negSucc 1618382989924549365, Int.ofNat 720139324038392210,
    Int.negSucc 184976900919425819, Int.negSucc 27392106673490407, Int.ofNat 52889030351741149, Int.negSucc 19392733660680053, Int.negSucc 4974459550718291, Int.ofNat 7749811706103703, Int.negSucc 1477410266692574, Int.negSucc 2346991366958044,
    Int.ofNat 1702924550896759, Int.ofNat 141265767619558, Int.negSucc 691834409696285, Int.ofNat 113370009298305, Int.ofNat 369764075282599, Int.negSucc 237970753611039, Int.negSucc 127085524643141, Int.ofNat 259251803920283,
    Int.negSucc 134519382740926, Int.ofNat 2776655318137, Int.ofNat 4481960901901, Int.ofNat 16777455442435, Int.ofNat 45411771337560, Int.negSucc 147411945799118, Int.ofNat 153021050488661, Int.negSucc 11792409298779,
    Int.negSucc 160565482836789, Int.ofNat 201248156146248, Int.negSucc 71626778771120, Int.negSucc 110135808693261, Int.ofNat 182574061723299, Int.negSucc 92729569014337, Int.negSucc 60288928874643, Int.ofNat 136828407724578,
    Int.negSucc 84919291637792, Int.negSucc 29944834114236, Int.ofNat 95451861455995, Int.negSucc 62825766403241, Int.negSucc 16834589541777, Int.ofNat 62164399411260, Int.negSucc 41616026638149, Int.negSucc 11301159097031,
    Int.ofNat 41320489662225, Int.negSucc 25103796386146, Int.negSucc 11559113151519, Int.ofNat 26802973609569, Int.negSucc 10581474106345, Int.negSucc 10657918590199, Int.ofNat 13950107788126, Int.negSucc 3226785086803,
    Int.negSucc 6193703228455, Int.ofNat 6783081078577, Int.negSucc 1302390503664, Int.negSucc 3373301287250, Int.ofNat 3686647351884, Int.negSucc 1582401427241, Int.negSucc 262549466856, Int.ofNat 1334841245728,
    Int.negSucc 1334169175241, Int.ofNat 863282826984, Int.negSucc 535105280692, Int.ofNat 208561682305, Int.negSucc 103387253358, Int.ofNat 27492971666, Int.negSucc 11730605495, Int.ofNat 2203916422
],
  [
    Int.negSucc 3122631799627543917, Int.ofNat 6256551893027241065, Int.negSucc 6233455515283480548, Int.ofNat 6019627965591589776, Int.negSucc 5409792092973249029, Int.ofNat 4241491335891792052, Int.negSucc 2504397801977924961, Int.ofNat 409307600179116142,
    Int.ofNat 1641671123246808937, Int.negSucc 3193636035492652377, Int.ofNat 3925688801261341793, Int.negSucc 3785850587225642100, Int.ofNat 2998566287243203024, Int.negSucc 1944498310448610076, Int.ofNat 985973138145826473, Int.negSucc 334300982686365259,
    Int.ofNat 16828472686185932, Int.ofNat 64768999328978100, Int.negSucc 40990405835543411, Int.ofNat 4563370125168476, Int.ofNat 9644443435467949, Int.negSucc 6009798877950256, Int.negSucc 698872946475651, Int.ofNat 2743321624314373,
    Int.negSucc 1103087020382245, Int.negSucc 554042006289870, Int.ofNat 631152108695096, Int.ofNat 79459223309030, Int.negSucc 408778277846446, Int.ofNat 145718574107221, Int.ofNat 200720804967441, Int.negSucc 252589182455881,
    Int.ofNat 95369734884458, Int.ofNat 14461133857908, Int.negSucc 1688930276658, Int.negSucc 9391196996963, Int.negSucc 68181946266409, Int.ofNat 159244697989980, Int.negSucc 133096958996396, Int.negSucc 27399786562956,
    Int.ofNat 183765276697548, Int.negSucc 187932055792326, Int.ofNat 35298833274457, Int.ofNat 136978898898108, Int.negSucc 178327109789315, Int.ofNat 65963404982658, Int.ofNat 83370466518540, Int.negSucc 137936756265374,
    Int.ofNat 67293825355848, Int.ofNat 47230473575327, Int.negSucc 97698913613437, Int.ofNat 51603641484692, Int.ofNat 28537737761501, Int.negSucc 63628332857646, Int.ofNat 34379401177833, Int.ofNat 18466768133546,
    Int.negSucc 41965018734478, Int.ofNat 19916496164211, Int.ofNat 15549525078105, Int.negSucc 25701296069754, Int.ofNat 7923089210330, Int.ofNat 11865934328268, Int.negSucc 13831494783895, Int.ofNat 1903810363406,
    Int.ofNat 7402749293020, Int.negSucc 6243309780884, Int.ofNat 279389508332, Int.ofNat 3426847349477, Int.negSucc 3528819637186, Int.ofNat 1512135210310, Int.ofNat 635947076252, Int.negSucc 1346149341394,
    Int.ofNat 1249268108206, Int.negSucc 895802077386, Int.ofNat 421921526808, Int.negSucc 226794699040, Int.ofNat 70180918692, Int.negSucc 31667749012, Int.ofNat 6824095891, Int.negSucc 2712354642
],
  [
    Int.ofNat 2188515733471319732, Int.negSucc 4255507328626887639, Int.ofNat 3869972656373415209, Int.negSucc 3171476497932639868, Int.ofNat 2122747834089079889, Int.negSucc 752684565678636482, Int.negSucc 799818598820016305, Int.ofNat 2285859232972983064,
    Int.negSucc 3409069618813653480, Int.ofNat 3933653359607801331, Int.negSucc 3785850587225642100, Int.ofNat 3090814710500402449, Int.negSucc 2119685877348667338, Int.ofNat 1173742436543742097, Int.negSucc 468242041522945924, Int.ofNat 74042880398631849,
    Int.ofNat 64441837840163780, Int.negSucc 61403211686272374, Int.ofNat 19441458571846914, Int.ofNat 7257187008273293, Int.negSucc 10261044052277658, Int.ofNat 2824422952797227, Int.ofNat 2501280870700438, Int.negSucc 2522736616482650,
    Int.ofNat 329023038144990, Int.ofNat 834961419250495, Int.negSucc 448180090619785, Int.negSucc 271789393124488, Int.ofNat 393428129139096, Int.negSucc 27798656089009, Int.negSucc 259854776830842, Int.ofNat 225267587764482,
    Int.negSucc 51066158892867, Int.negSucc 26635061397352, Int.negSucc 2533430526002, Int.negSucc 2220549126065, Int.ofNat 92255075500600, Int.negSucc 164956543834249, Int.ofNat 103904080869467, Int.ofNat 69454317802232,
    Int.negSucc 200698550144131, Int.ofNat 165036828482080, Int.ofNat 5732972345649, Int.negSucc 159816260568557, Int.ofNat 166434176742515, Int.negSucc 34574552057036, Int.negSucc 104615050885085, Int.ofNat 133407845775069,
    Int.negSucc 46342785420979, Int.negSucc 63616821658988, Int.ofNat 96326495037868, Int.negSucc 38073481819919, Int.negSucc 38994584607612, Int.ofNat 63266600055851, Int.negSucc 26413230158298, Int.negSucc 25181962717452,
    Int.ofNat 41579369667701, Int.negSucc 15013525541833, Int.negSucc 19424249743582, Int.ofNat 25510357360793, Int.negSucc 4320269040008, Int.negSucc 14224243835154, Int.ofNat 12343313600245, Int.ofNat 143729846040,
    Int.negSucc 7466690751001, Int.ofNat 5687179573240, Int.ofNat 162784819117, Int.negSucc 3941690711954, Int.ofNat 3405072037301, Int.negSucc 978812048482, Int.negSucc 670875831385, Int.ofNat 1421224489665,
    Int.negSucc 1271620944128, Int.ofNat 749947678847, Int.negSucc 444698878213, Int.ofNat 161662934556, Int.negSucc 77712654670, Int.ofNat 19264812861, Int.negSucc 8018375447, Int.ofNat 1392406517
],
  [
    Int.negSucc 408086133755130487, Int.ofNat 678904976765774246, Int.negSucc 271285946465117803, Int.negSucc 386863049450973064, Int.ofNat 1241885720725260281, Int.negSucc 2188154816508219576, Int.ofNat 3066265828883377540, Int.negSucc 3690944002668027989,
    Int.ofNat 3907388047369684055, Int.negSucc 3654146107996194024, Int.ofNat 2998566287243203024, Int.negSucc 2119685877348667338, Int.ofNat 1241250036116264367, Int.negSucc 547122757057615034, Int.ofNat 121923486888954135, Int.ofNat 56333862179915190,
    Int.negSucc 76290715622185721, Int.ofNat 35651106861243657, Int.ofNat 968726700012274, Int.negSucc 12632815604587854, Int.ofNat 7206423204956112, Int.ofNat 675228462657317, Int.negSucc 3372452731115590, Int.ofNat 1704415704396550,
    Int.ofNat 435857912662113, Int.negSucc 896011382946372, Int.ofNat 162911380382603, Int.ofNat 422336646173759, Int.negSucc 312924774011079, Int.negSucc 102078390226203, Int.ofNat 293511761047055, Int.negSucc 178502898671438,
    Int.ofNat 8778199235077, Int.ofNat 30638709980197, Int.ofNat 6209882516993, Int.ofNat 20399476325683, Int.negSucc 117906833538354, Int.ofNat 162707915802346, Int.negSucc 65241183259519, Int.negSucc 113313349156535,
    Int.ofNat 210050467134506, Int.negSucc 132547988782872, Int.negSucc 49781737667376, Int.ofNat 178088509325213, Int.negSucc 147016682661434, Int.negSucc 293072881865, Int.ofNat 123540170347957, Int.negSucc 124298566475902,
    Int.ofNat 22142339068876, Int.ofNat 79258271229354, Int.negSucc 92079378848842, Int.ofNat 22416741953314, Int.ofNat 49975062773684, Int.negSucc 61017108349297, Int.ofNat 16362101353641, Int.ofNat 32065288098746,
    Int.negSucc 39967647146410, Int.ofNat 8143867856770, Int.ofNat 23235089076879, Int.negSucc 22885299667393, Int.ofNat 638412324406, Int.ofNat 14870842673232, Int.negSucc 11282338163038, Int.negSucc 1555079285223,
    Int.ofNat 8355529714883, Int.negSucc 4952167761325, Int.negSucc 1325422205866, Int.ofNat 3959163161417, Int.negSucc 3049530441624, Int.ofNat 862346419650, Int.ofNat 1013095675104, Int.negSucc 1439222527875,
    Int.ofNat 1146711928776, Int.negSucc 771197382522, Int.ofNat 334473794548, Int.negSucc 172970052920, Int.ofNat 49570664236, Int.negSucc 21711423408, Int.ofNat 4303628330, Int.negSucc 1668195072
],
  [
    Int.negSucc 1099090279549735905, Int.ofNat 2283128523914830417, Int.negSucc 2524635500927068658, Int.ofNat 2881210170828872469, Int.negSucc 3281127467082659644, Int.ofNat 3625827693900844941, Int.negSucc 3805396971139633132, Int.ofNat 3727783036092365660,
    Int.negSucc 3353872776805902533, Int.ofNat 2721891012772493290, Int.negSucc 1944498310448610076, Int.ofNat 1173742436543742097, Int.negSucc 547122757057615034, Int.ofNat 140517929564686498, Int.ofNat 49006489252079982, Int.negSucc 84528481610280036,
    Int.ofNat 48929771351160130, Int.negSucc 6867134752956141, Int.negSucc 12747823072040760, Int.ofNat 11196784800869401, Int.negSucc 2276217611930554, Int.negSucc 3220649010672317, Int.ofNat 3062655729830929, Int.negSucc 535791932772544,
    Int.negSucc 971190505526470, Int.ofNat 703947083756330, Int.ofNat 160288230512583, Int.negSucc 483272128410569, Int.ofNat 168678827824826, Int.ofNat 223140599797115, Int.negSucc 290424580208936, Int.ofNat 115048144482426,
    Int.ofNat 27361944351496, Int.negSucc 27568994749383, Int.negSucc 6147277698183, Int.negSucc 44774851773613, Int.ofNat 139691221992821, Int.negSucc 147875792392465, Int.ofNat 16739470882452, Int.ofNat 154159441000394,
    Int.negSucc 206468942032032, Int.ofNat 88988378296163, Int.ofNat 94486257519388, Int.negSucc 186951594055271, Int.ofNat 117784654322402, Int.ofNat 37573942078801, Int.negSucc 136964310083529, Int.ofNat 107519037788921,
    Int.ofNat 4546424005334, Int.negSucc 91589487271491, Int.ofNat 82684528011619, Int.negSucc 4648907320501, Int.negSucc 58248550062061, Int.ofNat 55656118224898, Int.negSucc 5728253169844, Int.negSucc 37472089662918,
    Int.ofNat 36453351044421, Int.negSucc 1707686336930, Int.negSucc 25844077507203, Int.ofNat 20914423106053, Int.ofNat 3230959428116, Int.negSucc 16569309504816, Int.ofNat 9164102898608, Int.ofNat 3884276108501,
    Int.negSucc 8103644840270, Int.ofNat 3899926910948, Int.ofNat 1783026805071, Int.negSucc 4250486216866, Int.ofNat 2858574965224, Int.negSucc 272268376007, Int.negSucc 1065430508104, Int.ofNat 1443807518455,
    Int.negSucc 1160283419903, Int.ofNat 616429081440, Int.negSucc 347689040980, Int.ofNat 116078433706, Int.negSucc 53829713168, Int.ofNat 12210209862, Int.negSucc 4934801857, Int.ofNat 773688882
],
  [
    Int.ofNat 1772065664363574150, Int.negSucc 3565009266992984770, Int.ofNat 3616244758476155536, Int.negSucc 3664994902791867337, Int.ofNat 3661892670709170813, Int.negSucc 3551255527056350642, Int.ofNat 3287169070298339099, Int.negSucc 2852399070333956877,
    Int.ofNat 2272813509474891453, Int.negSucc 1618382989924549365, Int.ofNat 985973138145826473, Int.negSucc 468242041522945924, Int.ofNat 121923486888954135, Int.ofNat 49006489252079982, Int.negSucc 87048180630657647, Int.ofNat 56267373332451318,
    Int.negSucc 13190871300610056, Int.negSucc 11514112403557023, Int.ofNat 14014890822219611, Int.negSucc 5468032921354555, Int.negSucc 2164908772546004, Int.ofNat 3980245293271570, Int.negSucc 1785946275992996, Int.negSucc 575584341675023,
    Int.ofNat 1107383213281920, Int.negSucc 307642440206064, Int.negSucc 430698225700846, Int.ofNat 426376563398173, Int.ofNat 15052564085345, Int.negSucc 307883366241338, Int.ofNat 246671697077356, Int.negSucc 45237581920289,
    Int.negSucc 49160013577845, Int.ofNat 17438107354565, Int.negSucc 368827521682, Int.ofNat 74568061925199, Int.negSucc 155137728761828, Int.ofNat 119508651898703, Int.ofNat 38086659743300, Int.negSucc 187716153461364,
    Int.ofNat 188869871755631, Int.negSucc 37123169412909, Int.negSucc 135191729109487, Int.ofNat 185132210684264, Int.negSucc 80679592440003, Int.negSucc 73887218154690, Int.ofNat 143307262613861, Int.negSucc 85157299600259,
    Int.negSucc 31782886468318, Int.ofNat 99988788618777, Int.negSucc 69474828061585, Int.negSucc 13507375987035, Int.ofNat 65051319160034, Int.negSucc 48134771375735, Int.negSucc 6057652397129, Int.ofNat 42035485458481,
    Int.negSucc 31665196374306, Int.negSucc 6064317602371, Int.ofNat 28305561883065, Int.negSucc 16478935596898, Int.negSucc 7483063074615, Int.ofNat 16135283084976, Int.negSucc 6993683115085, Int.negSucc 5118265326579,
    Int.ofNat 8358708784130, Int.negSucc 2974833432257, Int.negSucc 2930806609830, Int.ofNat 4167851610402, Int.negSucc 2288988795578, Int.ofNat 123041040617, Int.ofNat 1331795484076, Int.negSucc 1456589962430,
    Int.ofNat 997324155426, Int.negSucc 626488794495, Int.ofNat 246574356433, Int.negSucc 122034436099, Int.ofNat 31803731210, Int.negSucc 13456438382, Int.ofNat 2397541500, Int.negSucc 902437697
],
  [
    Int.negSucc 1656799501029964298, Int.ofNat 3292716540400931724, Int.negSucc 3224534951519246627, Int.ofNat 3094233761249610430, Int.negSucc 2883039652008351212, Int.ofNat 2576601612750516139, Int.negSucc 2174731905454047680, Int.ofNat 1699071914445470369,
    Int.negSucc 1194344636089439386, Int.ofNat 720139324038392210, Int.negSucc 334300982686365259, Int.ofNat 74042880398631849, Int.ofNat 56333862179915190, Int.negSucc 84528481610280036, Int.ofNat 56267373332451318, Int.negSucc 15594992902235619,
    Int.negSucc 10379028667847169, Int.ofNat 15537610524668291, Int.negSucc 8045316808105507, Int.negSucc 725172795273684, Int.ofNat 4337577138307733, Int.negSucc 2968007346303645, Int.ofNat 163491416683097, Int.ofNat 1225365147655666,
    Int.negSucc 814891063002911, Int.negSucc 157378522074019, Int.ofNat 555529232453326, Int.negSucc 252142089262173, Int.negSucc 198451136994929, Int.ofNat 334956732965672, Int.negSucc 167856547525780, Int.negSucc 18553273232825,
    Int.ofNat 54782558409245, Int.negSucc 6869703695253, Int.ofNat 17376821242665, Int.negSucc 106682412269671, Int.ofNat 157168118093628, Int.negSucc 74763861606740, Int.negSucc 96448615302835, Int.ofNat 208286747876615,
    Int.negSucc 153761397615073, Int.negSucc 21666802487047, Int.ofNat 168571384218446, Int.negSucc 169203456534974, Int.ofNat 35369381510007, Int.ofNat 107258741428892, Int.negSucc 140394334871311, Int.ofNat 55364525296357,
    Int.ofNat 58547366402553, Int.negSucc 102358613440996, Int.ofNat 50905601921991, Int.ofNat 32279838975629, Int.negSucc 67571310359019, Int.ofNat 36872616304138, Int.ofNat 17649220824211, Int.negSucc 43990373584381,
    Int.ofNat 24428400279207, Int.ofNat 13021973585933, Int.negSucc 28357950816226, Int.ofNat 12422207014400, Int.ofNat 10840943787220, Int.negSucc 16456992792792, Int.ofNat 4364914547612, Int.ofNat 7295918752771,
    Int.negSucc 7634769113387, Int.ofNat 1468338979941, Int.ofNat 3298141814120, Int.negSucc 4116375031798, Int.ofNat 2025819847915, Int.ofNat 462383506820, Int.negSucc 1381356708713, Int.ofNat 1377855425482,
    Int.negSucc 998874859471, Int.ofNat 472449667935, Int.negSucc 252251729933, Int.ofNat 75987916998, Int.negSucc 33828503063, Int.ofNat 6863629915, Int.negSucc 2681519683, Int.ofNat 368229265
]
]

private def bx_HH_3_r1_e0_p2 : List (List Int) := [
  [
    Int.ofNat 1131319232778562059, Int.negSucc 2229048508882755234, Int.ofNat 2127623914841245828, Int.negSucc 1957518405237390259, Int.ofNat 1720772113837567226, Int.negSucc 1426332287393440048, Int.ofNat 1093344824535724672, Int.negSucc 751569207409796247,
    Int.ofNat 437314902461619904, Int.negSucc 184976900919425819, Int.ofNat 16828472686185932, Int.ofNat 64441837840163780, Int.negSucc 76290715622185721, Int.ofNat 48929771351160130, Int.negSucc 13190871300610056, Int.negSucc 10379028667847169,
    Int.ofNat 15995944412112359, Int.negSucc 9454954880255557, Int.ofNat 462571388934632, Int.ofNat 4307935983708529, Int.negSucc 3847034685818475, Int.ofNat 998755492111115, Int.ofNat 1073171333524715, Int.negSucc 1213659871905028,
    Int.ofNat 243168419700866, Int.ofNat 514609737067678, Int.negSucc 485369514463243, Int.ofNat 7498580371364, Int.ofNat 329569790278834, Int.negSucc 292058578584881, Int.ofNat 69916693978107, Int.ofNat 62491017725690,
    Int.negSucc 43683340357108, Int.ofNat 435499551575, Int.negSucc 44403846010396, Int.ofNat 134478617718469, Int.negSucc 141838332652274, Int.ofNat 16691057278515, Int.ofNat 149817163486730, Int.negSucc 209759531273763,
    Int.ofNat 102637290369257, Int.ofNat 80803458087158, Int.negSucc 187883391269461, Int.ofNat 138666395785971, Int.ofNat 13568884138587, Int.negSucc 132475123615130, Int.ofNat 126385235614121, Int.negSucc 21665267278813,
    Int.negSucc 81071367323741, Int.ofNat 97649472961462, Int.negSucc 29083292336597, Int.negSucc 48353526657920, Int.ofNat 66376158774027, Int.negSucc 24015753116330, Int.negSucc 28519594032829, Int.ofNat 43884352582571,
    Int.negSucc 16394031953686, Int.negSucc 19955462627486, Int.ofNat 28150449838703, Int.negSucc 6513114935005, Int.negSucc 14702863026413, Int.ofNat 14542816878515, Int.negSucc 1247010966964, Int.negSucc 7975332864913,
    Int.ofNat 6992869774873, Int.negSucc 451853987447, Int.negSucc 4200059794316, Int.ofNat 3883003409013, Int.negSucc 1278968529706, Int.negSucc 617649515171, Int.ofNat 1527968038075, Int.negSucc 1375783937942,
    Int.ofNat 808697955937, Int.negSucc 473073082946, Int.ofNat 166210488000, Int.negSucc 78349790725, Int.ofNat 18160779812, Int.negSucc 7388844217, Int.ofNat 1148425990, Int.negSucc 417973399
],
  [
    Int.negSucc 579874377654407803, Int.ofNat 1132483728946879089, Int.negSucc 1052294122356326825, Int.ofNat 924357489229991215, Int.negSucc 758295180632550367, Int.ofNat 568834286984619969, Int.negSucc 375363692164330878, Int.ofNat 199574949704659471,
    Int.negSucc 61160023108698530, Int.negSucc 27392106673490407, Int.ofNat 64768999328978100, Int.negSucc 61403211686272374, Int.ofNat 35651106861243657, Int.negSucc 6867134752956141, Int.negSucc 11514112403557023, Int.ofNat 15537610524668291,
    Int.negSucc 9454954880255557, Int.ofNat 917965326383371, Int.ofNat 4188363959862569, Int.negSucc 4354314752960511, Int.ofNat 1690232745029802, Int.ofNat 780721049386405, Int.negSucc 1445537938965007, Int.ofNat 647971816299945,
    Int.ofNat 337288676312227, Int.negSucc 623642799939049, Int.ofNat 243460828332517, Int.ofNat 230784906140539, Int.negSucc 369626656398498, Int.ofNat 191699852248030, Int.ofNat 21236570506525, Int.negSucc 77185549018743,
    Int.ofNat 23754799322187, Int.negSucc 7219039769574, Int.ofNat 80455935674145, Int.negSucc 151223891877387, Int.ofNat 104818091231426, Int.ofNat 51357434020937, Int.negSucc 191796231535374, Int.ofNat 188930902495087,
    Int.negSucc 37536201870704, Int.negSucc 135040727028986, Int.ofNat 190614408103708, Int.negSucc 94244470336631, Int.negSucc 63227534635847, Int.ofNat 147371221953527, Int.negSucc 101851776145635, Int.negSucc 15258999108021,
    Int.ofNat 98318946482645, Int.negSucc 85382915486010, Int.ofNat 4184642043788, Int.ofNat 62227902069158, Int.negSucc 60082764653914, Int.ofNat 8224841871879, Int.ofNat 37767770660923, Int.negSucc 40462937343176,
    Int.ofNat 6188453076334, Int.ofNat 25525687773270, Int.negSucc 24649716970025, Int.ofNat 800969627249, Int.ofNat 16455858937492, Int.negSucc 12927588973920, Int.negSucc 1446220870046, Int.ofNat 9388586877682,
    Int.negSucc 5753899394020, Int.negSucc 1286843683243, Int.ofNat 4349016334474, Int.negSucc 3418800998458, Int.ofNat 966842689284, Int.ofNat 1113267348625, Int.negSucc 1554644576776, Int.ofNat 1215766392887,
    Int.negSucc 798272447249, Int.ofNat 331630496880, Int.negSucc 166906153236, Int.ofNat 44403979251, Int.negSucc 18889356429, Int.ofNat 3328595355, Int.negSucc 1251597464, Int.ofNat 144297196
],
  [
    Int.ofNat 208754242860313453, Int.negSucc 402319748690445935, Int.ofNat 358550877247698898, Int.negSucc 291524402135990328, Int.ofNat 209798504294739432, Int.negSucc 124365226601493787, Int.ofNat 47110035575836593, Int.ofNat 11496846011025170,
    Int.negSucc 44990092341948587, Int.ofNat 52889030351741149, Int.negSucc 40990405835543411, Int.ofNat 19441458571846914, Int.ofNat 968726700012274, Int.negSucc 12747823072040760, Int.ofNat 14014890822219611, Int.negSucc 8045316808105507,
    Int.ofNat 462571388934632, Int.ofNat 4188363959862569, Int.negSucc 4516804241556813, Int.ofNat 2072765949384474, Int.ofNat 517745746176403, Int.negSucc 1539725537789445, Int.ofNat 970592380685178, Int.ofNat 104081539386840,
    Int.negSucc 657558600135088, Int.ofNat 450806800441476, Int.ofNat 73294754896487, Int.negSucc 378519465570386, Int.ofNat 305839578986953, Int.negSucc 62931859364695, Int.negSucc 82451700073064, Int.ofNat 63871981914925,
    Int.negSucc 6513632318487, Int.ofNat 29645175854099, Int.negSucc 116406272064302, Int.ofNat 146311664703434, Int.negSucc 46174928755843, Int.negSucc 119591199127852, Int.ofNat 211363188856745, Int.negSucc 142517979881471,
    Int.negSucc 35050652178474, Int.ofNat 175402491491183, Int.negSucc 171370620703507, Int.ofNat 38310278888937, Int.ofNat 106920401614330, Int.negSucc 147066503741050, Int.ofNat 66282762613114, Int.ofNat 50736908990990,
    Int.negSucc 105906921040946, Int.ofNat 64990632645940, Int.ofNat 21104385632159, Int.negSucc 69775995557155, Int.ofNat 48721312171071, Int.ofNat 7370267645032, Int.negSucc 43847228230161, Int.ofNat 34123472601880,
    Int.ofNat 3638229242377, Int.negSucc 29152811588681, Int.ofNat 20903549692456, Int.ofNat 5330864563770, Int.negSucc 18592621296745, Int.ofNat 9553712669856, Int.ofNat 4871940476216, Int.negSucc 9137722307890,
    Int.ofNat 4157208532127, Int.ofNat 2190447049235, Int.negSucc 4749200314902, Int.ofNat 3024839946801, Int.negSucc 145951442935, Int.negSucc 1238885508258, Int.ofNat 1552860663110, Int.negSucc 1194680751999,
    Int.ofNat 599943647157, Int.negSucc 326042576121, Int.ofNat 100226017734, Int.negSucc 44799316782, Int.ofNat 8972864993, Int.negSucc 3494793536, Int.ofNat 454412289, Int.negSucc 159242866
],
  [
    Int.negSucc 38495558396301389, Int.ofNat 71246776434174945, Int.negSucc 55136003366226364, Int.ofNat 31843251512234421, Int.negSucc 6078890727315931, Int.negSucc 16844200403430250, Int.ofNat 32222525673225994, Int.negSucc 37253950655359568,
    Int.ofNat 31972391657912422, Int.negSucc 19392733660680053, Int.ofNat 4563370125168476, Int.ofNat 7257187008273293, Int.negSucc 12632815604587854, Int.ofNat 11196784800869401, Int.negSucc 5468032921354555, Int.negSucc 725172795273684,
    Int.ofNat 4307935983708529, Int.negSucc 4354314752960511, Int.ofNat 2072765949384474, Int.ofNat 415258919628851, Int.negSucc 1561009593426725, Int.ofNat 1168875307536783, Int.negSucc 100604875820774, Int.negSucc 626233299124611,
    Int.ofNat 597332622103203, Int.negSucc 97428384316315, Int.negSucc 330688125060310, Int.ofNat 385814788867516, Int.negSucc 166748909551982, Int.negSucc 49308527858188, Int.ofNat 97318875274297, Int.negSucc 33092477419311,
    Int.ofNat 4502220912972, Int.negSucc 67160479630928, Int.ofNat 142220547417911, Int.negSucc 115104915318751, Int.negSucc 28133340684216, Int.ofNat 176646247994628, Int.negSucc 202656285576562, Int.ofNat 75201437401909,
    Int.ofNat 105528010246990, Int.negSucc 194888518088757, Int.ofNat 131860602702746, Int.ofNat 22249445982463, Int.negSucc 139063491166297, Int.ofNat 131116166353040, Int.negSucc 24450440728750, Int.negSucc 81203984337236,
    Int.ofNat 103664092853251, Int.negSucc 38725700789767, Int.negSucc 44331344109325, Int.ofNat 71975052612303, Int.negSucc 33378288930080, Int.negSucc 23213530339859, Int.ofNat 46685505646539, Int.negSucc 24922242170345,
    Int.negSucc 14150352556346, Int.ofNat 30977894231190, Int.negSucc 13947886439953, Int.negSucc 11248709657591, Int.ofNat 17722713369318, Int.negSucc 6003619926161, Int.negSucc 6872766508747, Int.ofNat 9184377750799,
    Int.negSucc 2567851762329, Int.negSucc 3753233825497, Int.ofNat 4576578033810, Int.negSucc 2182107271661, Int.negSucc 161790519408, Int.ofNat 1556435724115, Int.negSucc 1543277639452, Int.ofNat 974181797294,
    Int.negSucc 581112903280, Int.ofNat 208412451269, Int.negSucc 98495630695, Int.ofNat 22503222593, Int.negSucc 9106706187, Int.ofNat 1337268748, Int.negSucc 481855002, Int.ofNat 43688131
],
  [
    Int.negSucc 5912752800535659, Int.ofNat 12927406410705933, Int.negSucc 15782609510736086, Int.ofNat 19170644577109083, Int.negSucc 21466892304667756, Int.ofNat 21180155720565530, Int.negSucc 17520840221939579, Int.ofNat 10817910826602617,
    Int.negSucc 2569701979584741, Int.negSucc 4974459550718291, Int.ofNat 9644443435467949, Int.negSucc 10261044052277658, Int.ofNat 7206423204956112, Int.negSucc 2276217611930554, Int.negSucc 2164908772546004, Int.ofNat 4337577138307733,
    Int.negSucc 3847034685818475, Int.ofNat 1690232745029802, Int.ofNat 517745746176403, Int.negSucc 1561009593426725, Int.ofNat 1233681314688939, Int.negSucc 218406983765013, Int.negSucc 579728688704207, Int.ofNat 680638602889257,
    Int.negSucc 238921375911853, Int.negSucc 254488967402794, Int.ofNat 426433996838518, Int.negSucc 263154832434896, Int.ofNat 10577328351653, Int.ofNat 110078068624936, Int.negSucc 72181534795109, Int.ofNat 6984355048306,
    Int.negSucc 26741508631635, Int.ofNat 108937545659972, Int.negSucc 143198750831026, Int.ofNat 53833839733708, Int.ofNat 107804851881773, Int.negSucc 209211089748246, Int.ofNat 160640783560385, Int.ofNat 7623087314617,
    Int.negSucc 163343381036541, Int.ofNat 187605400190192, Int.negSucc 73141541718907, Int.negSucc 81400367239243, Int.ofNat 153931030865261, Int.negSucc 98674326889641, Int.negSucc 21414690932869, Int.ofNat 102527890651799,
    Int.negSucc 89092600470073, Int.ofNat 7604646884941, Int.ofNat 63170671924946, Int.negSucc 65695445588416, Int.ofNat 13940868400088, Int.ofNat 36072382681934, Int.negSucc 44448441651999, Int.ofNat 13107448859065,
    Int.ofNat 22604346950041, Int.negSucc 29085322883217, Int.ofNat 7070696694407, Int.ofNat 15529871282011, Int.negSucc 16931676215125, Int.ofNat 1892825494721, Int.ofNat 9526326861092, Int.negSucc 7839414685954,
    Int.ofNat 316355095413, Int.ofNat 4278818835799, Int.negSucc 4296906306979, Int.ofNat 1681123491410, Int.ofNat 898641452943, Int.negSucc 1619295005082, Int.ofNat 1394820311544, Int.negSucc 937200047953,
    Int.ofNat 397865625290, Int.negSucc 200429861338, Int.ofNat 52492567128, Int.negSucc 22154122574, Int.ofNat 3681376531, Int.negSucc 1366583504, Int.ofNat 139309318, Int.negSucc 46808037
],
  [
    Int.ofNat 4032363686146025, Int.negSucc 7895301759120415, Int.ofNat 7296378297805139, Int.negSucc 6051967113976710, Int.ofNat 3968664989966302, Int.negSucc 1059992072517541, Int.negSucc 2318290639983714, Int.ofNat 5463587179939968,
    Int.negSucc 7508534285389849, Int.ofNat 7749811706103703, Int.negSucc 6009798877950256, Int.ofNat 2824422952797227, Int.ofNat 675228462657317, Int.negSucc 3220649010672317, Int.ofNat 3980245293271570, Int.negSucc 2968007346303645,
    Int.ofNat 998755492111115, Int.ofNat 780721049386405, Int.negSucc 1539725537789445, Int.ofNat 1168875307536783, Int.negSucc 218406983765013, Int.negSucc 558181838551927, Int.ofNat 716709293864926, Int.negSucc 329879114087781,
    Int.negSucc 181940353140172, Int.ofNat 434855913883982, Int.negSucc 337354175085004, Int.ofNat 77772812210579, Int.ofNat 99846019776469, Int.negSucc 106383605890438, Int.ofNat 28589732889877, Int.negSucc 3776331507392,
    Int.ofNat 68222965045263, Int.negSucc 137740626418438, Int.ofNat 109806602755402, Int.ofNat 28325714802849, Int.negSucc 174269412618636, Int.ofNat 205206211064148, Int.negSucc 88533034490844, Int.negSucc 90944288032412,
    Int.ofNat 195519166684777, Int.negSucc 150887620860643, Int.ofNat 3762618212538, Int.ofNat 127864596021611, Int.negSucc 146915291007387, Int.ofNat 53184734442760, Int.ofNat 63028784289267, Int.negSucc 110003094778599,
    Int.ofNat 64112741283727, Int.ofNat 23422573657179, Int.negSucc 73651381098668, Int.ofNat 52669247308437, Int.ofNat 5763183481593, Int.negSucc 45247232246307, Int.ofNat 38179974601032, Int.negSucc 539409951421,
    Int.negSucc 29219199607161, Int.ofNat 25527490632721, Int.ofNat 1436663272193, Int.negSucc 19385107254043, Int.ofNat 13177031440222, Int.ofNat 2671135180795, Int.negSucc 10012198825094, Int.ofNat 6260577190267,
    Int.ofNat 1219096213218, Int.negSucc 5172698872388, Int.ofNat 3789397626420, Int.negSucc 631197492579, Int.negSucc 1132501841906, Int.ofNat 1700255683130, Int.negSucc 1348393365987, Int.ofNat 693349491307,
    Int.negSucc 376454518109, Int.ofNat 113789695608, Int.negSucc 50312998596, Int.ofNat 9486905101, Int.negSucc 3636301168, Int.ofNat 417251290, Int.negSucc 143451036, Int.ofNat 9089946
],
  [
    Int.ofNat 1540727199292550, Int.negSucc 3207924153519188, Int.ofNat 3572404263272815, Int.negSucc 4123348577762778, Int.ofNat 4740976662992881, Int.negSucc 5225057925224541, Int.ofNat 5311687161661706, Int.negSucc 4752820109615786,
    Int.ofNat 3431637401595063, Int.negSucc 1477410266692574, Int.negSucc 698872946475651, Int.ofNat 2501280870700438, Int.negSucc 3372452731115590, Int.ofNat 3062655729830929, Int.negSucc 1785946275992996, Int.ofNat 163491416683097,
    Int.ofNat 1073171333524715, Int.negSucc 1445537938965007, Int.ofNat 970592380685178, Int.negSucc 100604875820774, Int.negSucc 579728688704207, Int.ofNat 716709293864926, Int.negSucc 361803360806613, Int.negSucc 139867596550181,
    Int.ofNat 430221773563440, Int.negSucc 385036577836453, Int.ofNat 138020722410000, Int.ofNat 76889763568471, Int.negSucc 127539985224109, Int.ofNat 58478688465680, Int.negSucc 356442726976, Int.ofNat 33832673605181,
    Int.negSucc 114655577167009, Int.ofNat 135399860566424, Int.negSucc 40628363606113, Int.negSucc 116611769490715, Int.ofNat 210985141367532, Int.negSucc 160549902162202, Int.negSucc 3021334361397, Int.ofNat 160574272563029,
    Int.negSucc 194813630771362, Int.ofNat 89388631460509, Int.ofNat 66234566722220, Int.negSucc 154987253137347, Int.ofNat 118288369657172, Int.negSucc 700425084536, Int.negSucc 95913482533925, Int.ofNat 103012211862090,
    Int.negSucc 30718870529419, Int.negSucc 51437119850371, Int.ofNat 75454274858475, Int.negSucc 32995330761249, Int.negSucc 25602325266251, Int.ofNat 48916771616051, Int.negSucc 27062066315098, Int.negSucc 12626781293154,
    Int.ofNat 32379434669095, Int.negSucc 17791057611875, Int.negSucc 9190761161145, Int.ofNat 19708646392665, Int.negSucc 9211991362932, Int.negSucc 6090352137600, Int.ofNat 10742105606235, Int.negSucc 4095649673183,
    Int.negSucc 3435188612644, Int.ofNat 5109223907756, Int.negSucc 2851883140677, Int.ofNat 138438583427, Int.ofNat 1618649051324, Int.negSucc 1685001121107, Int.ofNat 1092748453997, Int.negSucc 649725177454,
    Int.ofNat 228827351544, Int.negSucc 106608328328, Int.ofNat 22893126579, Int.negSucc 9084647294, Int.ofNat 1175287979, Int.negSucc 413988013, Int.ofNat 29419725, Int.negSucc 9437320
],
  [
    Int.negSucc 1472708971208425, Int.ofNat 2905595264009312, Int.negSucc 2773290368874347, Int.ofNat 2517563817303775, Int.negSucc 2090736421073395, Int.ofNat 1451134121625286, Int.negSucc 586751982751611, Int.negSucc 445140637412336,
    Int.ofNat 1498842782648982, Int.negSucc 2346991366958044, Int.ofNat 2743321624314373, Int.negSucc 2522736616482650, Int.ofNat 1704415704396550, Int.negSucc 535791932772544, Int.negSucc 575584341675023, Int.ofNat 1225365147655666,
    Int.negSucc 1213659871905028, Int.ofNat 647971816299945, Int.ofNat 104081539386840, Int.negSucc 626233299124611, Int.ofNat 680638602889257, Int.negSucc 329879114087781, Int.negSucc 139867596550181, Int.ofNat 427710144874878,
    Int.negSucc 406678585985922, Int.ofNat 177718988868956, Int.ofNat 53506575334547, Int.negSucc 138609986602399, Int.ofNat 85380175052847, Int.negSucc 9899539168475, Int.ofNat 10515988658845, Int.negSucc 84891846271286,
    Int.ofNat 138050406081118, Int.negSucc 88389150711175, Int.negSucc 53259746105099, Int.ofNat 186482775071997, Int.negSucc 201120493695656, Int.ofNat 77959117387487, Int.ofNat 97380961402711, Int.negSucc 199134814212392,
    Int.ofNat 156367064078391, Int.negSucc 10812978303111, Int.negSucc 124243797529196, Int.ofNat 154496774267401, Int.negSucc 69771876980981, Int.negSucc 51536171072887, Int.ofNat 112630480220263, Int.negSucc 79486467882873,
    Int.negSucc 6676535751150, Int.ofNat 71092149137458, Int.negSucc 65536993899455, Int.ofNat 9076204117379, Int.ofNat 40418303718143, Int.negSucc 45853162492999, Int.ofNat 13106675267652, Int.ofNat 23237190442256,
    Int.negSucc 31248022446659, Int.ofNat 9482853645611, Int.ofNat 15660688929088, Int.negSucc 19393023600472, Int.ofNat 3717398645791, Int.ofNat 9867694743446, Int.negSucc 9304401176430, Int.ofNat 1309776034467,
    Int.ofNat 4383271506667, Int.negSucc 4975272404953, Int.ofNat 2132469184977, Int.ofNat 836738451062, Int.negSucc 1722438216902, Int.ofNat 1532577231808, Int.negSucc 1023020926553, Int.ofNat 425655628575,
    Int.negSucc 210502147542, Int.ofNat 51727326440, Int.negSucc 21319471802, Int.ofNat 3116339112, Int.negSucc 1126373482, Int.ofNat 89860361, Int.negSucc 29346994, Int.ofNat 975188
]
]

private def bx_HH_3_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 352278386419675, Int.ofNat 751010037958374, Int.negSucc 889957373840858, Int.ofNat 1109565022044521, Int.negSucc 1390994087158430, Int.ofNat 1693270491055665, Int.negSucc 1957366081315848, Int.ofNat 2099848405271878,
    Int.negSucc 2036183445848846, Int.ofNat 1702924550896759, Int.negSucc 1103087020382245, Int.ofNat 329023038144990, Int.ofNat 435857912662113, Int.negSucc 971190505526470, Int.ofNat 1107383213281920, Int.negSucc 814891063002911,
    Int.ofNat 243168419700866, Int.ofNat 337288676312227, Int.negSucc 657558600135088, Int.ofNat 597332622103203, Int.negSucc 238921375911853, Int.negSucc 181940353140172, Int.ofNat 430221773563440, Int.negSucc 406678585985922,
    Int.ofNat 190646915724431, Int.ofNat 38333770578379, Int.negSucc 141808755891582, Int.ofNat 104041348513690, Int.negSucc 21813546260529, Int.negSucc 896355915770, Int.negSucc 57850544839131, Int.ofNat 128454983305577,
    Int.negSucc 117169264733179, Int.ofNat 2062481769969, Int.ofNat 145314409717797, Int.negSucc 213777403621652, Int.ofNat 141650582291317, Int.ofNat 25005056412458, Int.negSucc 170736082435009, Int.ofNat 195360948499969,
    Int.negSucc 86528575123526, Int.negSucc 68027217733991, Int.ofNat 156761335987024, Int.negSucc 125851109588302, Int.ofNat 10589330047476, Int.ofNat 92527446373878, Int.negSucc 109888630938917, Int.ofNat 44627927450547,
    Int.ofNat 41433383459489, Int.negSucc 79065498164881, Int.ofNat 46926940149238, Int.ofNat 14788430909431, Int.negSucc 49898006651610, Int.ofNat 37064555496026, Int.ofNat 2365306231398, Int.negSucc 31175109428229,
    Int.ofNat 26730332056187, Int.ofNat 1137018908162, Int.negSucc 20641540069075, Int.ofNat 15052787468668, Int.ofNat 2004617335569, Int.negSucc 11000211086962, Int.ofNat 7567393827098, Int.ofNat 901437179376,
    Int.negSucc 5693877895561, Int.ofNat 4312786163158, Int.negSucc 826485418126, Int.negSucc 1184887838113, Int.ofNat 1854006285988, Int.negSucc 1451862024323, Int.ofNat 729045641506, Int.negSucc 386514868761,
    Int.ofNat 109378032807, Int.negSucc 47002827752, Int.ofNat 7784306193, Int.negSucc 2892097142, Int.ofNat 259379936, Int.negSucc 86304776, Int.ofNat 3209995, Int.negSucc 978743
],
  [
    Int.ofNat 774077028505155, Int.negSucc 1544019160026850, Int.ofNat 1529369440159412, Int.negSucc 1490729889236805, Int.ofNat 1411496392993467, Int.negSucc 1267451450330318, Int.ofNat 1039559674113239, Int.negSucc 715371601525472,
    Int.ofNat 308071219523625, Int.ofNat 141265767619558, Int.negSucc 554042006289870, Int.ofNat 834961419250495, Int.negSucc 896011382946372, Int.ofNat 703947083756330, Int.negSucc 307642440206064, Int.negSucc 157378522074019,
    Int.ofNat 514609737067678, Int.negSucc 623642799939049, Int.ofNat 450806800441476, Int.negSucc 97428384316315, Int.negSucc 254488967402794, Int.ofNat 434855913883982, Int.negSucc 385036577836453, Int.ofNat 177718988868956,
    Int.ofNat 38333770578379, Int.negSucc 141438455882417, Int.ofNat 114159724197911, Int.negSucc 31947578041463, Int.negSucc 4566428743832, Int.negSucc 39723262130077, Int.ofNat 113997060035923, Int.negSucc 130816016511839,
    Int.ofNat 43256029929412, Int.ofNat 102508067071353, Int.negSucc 205617312263891, Int.ofNat 183970436265268, Int.negSucc 41932187006248, Int.negSucc 124670070543102, Int.ofNat 204974156405349, Int.negSucc 147314809713018,
    Int.negSucc 1665835661984, Int.ofNat 131600628200626, Int.negSucc 157286021445945, Int.ofNat 72912398859281, Int.ofNat 49343698998389, Int.negSucc 115791083598964, Int.ofNat 87639426868960, Int.negSucc 2215652019856,
    Int.negSucc 68523248558865, Int.ofNat 73782870781417, Int.negSucc 20487107943784, Int.negSucc 36488476730079, Int.ofNat 50699591988879, Int.negSucc 22186756659183, Int.negSucc 17222064698684, Int.ofNat 33869201711255,
    Int.negSucc 17399967445348, Int.negSucc 10463197775552, Int.ofNat 21418937988608, Int.negSucc 10181027368074, Int.negSucc 6703800776461, Int.ofNat 12056328117162, Int.negSucc 4697311524944, Int.negSucc 3742137002736,
    Int.ofNat 5662527375585, Int.negSucc 3178081336361, Int.ofNat 133315002696, Int.ofNat 1796914583879, Int.negSucc 1816664400271, Int.ofNat 1141286572858, Int.negSucc 657759044646, Int.ofNat 216190521409,
    Int.negSucc 97331467206, Int.ofNat 18326649197, Int.negSucc 7013288902, Int.ofNat 708362709, Int.negSucc 240333787, Int.ofNat 10015184, Int.negSucc 3092830, Int.ofNat 0
],
  [
    Int.negSucc 150511899044309, Int.ofNat 281394616685925, Int.negSucc 223841488965288, Int.ofNat 127289628994982, Int.ofNat 4496156007110, Int.negSucc 166413103345474, Int.ofNat 342966622037678, Int.negSucc 512610361119601,
    Int.ofNat 640808332729376, Int.negSucc 691834409696285, Int.ofNat 631152108695096, Int.negSucc 448180090619785, Int.ofNat 162911380382603, Int.ofNat 160288230512583, Int.negSucc 430698225700846, Int.ofNat 555529232453326,
    Int.negSucc 485369514463243, Int.ofNat 243460828332517, Int.ofNat 73294754896487, Int.negSucc 330688125060310, Int.ofNat 426433996838518, Int.negSucc 337354175085004, Int.ofNat 138020722410000, Int.ofNat 53506575334547,
    Int.negSucc 141808755891582, Int.ofNat 114159724197911, Int.negSucc 36529065659896, Int.negSucc 5890274580517, Int.negSucc 28756121339649, Int.ofNat 101313548204709, Int.negSucc 133761173490599, Int.ofNat 71405765477746,
    Int.ofNat 65115175566190, Int.negSucc 186477928982533, Int.ofNat 205213210595676, Int.negSucc 96859457009050, Int.negSucc 72683102992273, Int.ofNat 191833666825700, Int.negSucc 185633937152059, Int.ofNat 62899415123472,
    Int.ofNat 87793573572501, Int.negSucc 162917574919332, Int.ofNat 121827866140986, Int.negSucc 5717551190433, Int.negSucc 96628557712890, Int.ofNat 113802850746417, Int.negSucc 48162852906794, Int.negSucc 38437325436593,
    Int.ofNat 81015947418486, Int.negSucc 54557263157187, Int.negSucc 8208733606509, Int.ofNat 49683872052895, Int.negSucc 43022179694449, Int.ofNat 5026038190572, Int.ofNat 28317138810305, Int.negSucc 31255974313077,
    Int.ofNat 6939082285291, Int.ofNat 18162854624810, Int.negSucc 20519914893438, Int.ofNat 3136372737706, Int.ofNat 11270182121084, Int.negSucc 10177879426505, Int.ofNat 1197044988429, Int.ofNat 5012484362126,
    Int.negSucc 5473543650883, Int.ofNat 2186166019739, Int.ofNat 1057982733480, Int.negSucc 1912492092951, Int.ofNat 1612966576054, Int.negSucc 1031968779532, Int.ofNat 398654194560, Int.negSucc 189181214733,
    Int.ofNat 40675299400, Int.negSucc 16071944771, Int.ofNat 1832182379, Int.negSucc 634445437, Int.ofNat 29660355, Int.negSucc 9278492, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 229191385344471, Int.ofNat 462720877179761, Int.negSucc 473995399822847, Int.ofNat 488196367190655, Int.negSucc 497571367219502, Int.ofNat 492594973028632, Int.negSucc 460628442907979, Int.ofNat 390897609615119,
    Int.negSucc 274406938350597, Int.ofNat 113370009298305, Int.ofNat 79459223309030, Int.negSucc 271789393124488, Int.ofNat 422336646173759, Int.negSucc 483272128410569, Int.ofNat 426376563398173, Int.negSucc 252142089262173,
    Int.ofNat 7498580371364, Int.ofNat 230784906140539, Int.negSucc 378519465570386, Int.ofNat 385814788867516, Int.negSucc 263154832434896, Int.ofNat 77772812210579, Int.ofNat 76889763568471, Int.negSucc 138609986602399,
    Int.ofNat 104041348513690, Int.negSucc 31947578041463, Int.negSucc 5890274580517, Int.negSucc 24462520547892, Int.ofNat 94979978128163, Int.negSucc 133865722679205, Int.ofNat 88076981672555, Int.ofNat 35983502051919,
    Int.negSucc 166274471819564, Int.ofNat 212888337094585, Int.negSucc 137085539578286, Int.negSucc 22466825257208, Int.ofNat 166568402429960, Int.negSucc 204040926979708, Int.ofNat 116755984188035, Int.ofNat 34970197436688,
    Int.negSucc 148446879189808, Int.ofNat 153183350317226, Int.negSucc 59971721042340, Int.negSucc 59177531843062, Int.ofNat 119969391051982, Int.negSucc 87788676377664, Int.ofNat 1590631635084, Int.ofNat 69244960926043,
    Int.negSucc 77254881490853, Int.ofNat 26439162482440, Int.ofNat 33718282365458, Int.negSucc 54236508069028, Int.ofNat 28370675057718, Int.ofNat 12809890154469, Int.negSucc 34691181830070, Int.ofNat 23763211353975,
    Int.ofNat 5544488847242, Int.negSucc 22988354383394, Int.ofNat 14682928866802, Int.ofNat 3828167926461, Int.negSucc 12473310047619, Int.ofNat 7762859831112, Int.ofNat 1672841031578, Int.negSucc 6495078345945,
    Int.ofNat 4514335548991, Int.negSucc 565470782615, Int.negSucc 1481307890182, Int.ofNat 2012281448162, Int.negSucc 1479993721610, Int.ofNat 683719588527, Int.negSucc 344723663435, Int.ofNat 85099658392,
    Int.negSucc 34819786387, Int.ofNat 4492114368, Int.negSucc 1589302649, Int.ofNat 83488408, Int.negSucc 26460885, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 73493372090088, Int.negSucc 140146369929469, Int.ofNat 120077626181778, Int.negSucc 84894077574918, Int.ofNat 34186745413455, Int.ofNat 33078687936750, Int.negSucc 114671513323130, Int.ofNat 205672585030299,
    Int.negSucc 295847318339871, Int.ofNat 369764075282599, Int.negSucc 408778277846446, Int.ofNat 393428129139096, Int.negSucc 312924774011079, Int.ofNat 168678827824826, Int.ofNat 15052564085345, Int.negSucc 198451136994929,
    Int.ofNat 329569790278834, Int.negSucc 369626656398498, Int.ofNat 305839578986953, Int.negSucc 166748909551982, Int.ofNat 10577328351653, Int.ofNat 99846019776469, Int.negSucc 127539985224109, Int.ofNat 85380175052847,
    Int.negSucc 21813546260529, Int.negSucc 4566428743832, Int.negSucc 28756121339649, Int.ofNat 94979978128163, Int.negSucc 134252066251987, Int.ofNat 94886620470177, Int.ofNat 19103128767412, Int.negSucc 150126145628294,
    Int.ofNat 214378630133438, Int.negSucc 162596075330578, Int.ofNat 18313522845722, Int.ofNat 137387869683025, Int.negSucc 208863679284148, Int.ofNat 155484064324836, Int.negSucc 15810243487776, Int.negSucc 120702567215034,
    Int.ofNat 167587451766864, Int.negSucc 104653446383195, Int.negSucc 14689843819199, Int.ofNat 107268728496700, Int.negSucc 114185396404577, Int.ofNat 42775595096278, Int.ofNat 44009064641033, Int.negSucc 83731556381281,
    Int.ofNat 56937685793959, Int.ofNat 6591214886086, Int.negSucc 51773595704303, Int.ofNat 46852785831150, Int.negSucc 8209626770709, Int.negSucc 27099813431509, Int.ofNat 33793799410058, Int.negSucc 11503917798759,
    Int.negSucc 15601851195226, Int.ofNat 22491589370917, Int.negSucc 8036361404367, Int.negSucc 9291058629910, Int.ofNat 13040793478178, Int.negSucc 3916468293089, Int.negSucc 5012057120934, Int.ofNat 6230267726731,
    Int.negSucc 2971990460104, Int.negSucc 304332024224, Int.ofNat 2112517736980, Int.negSucc 1911962502632, Int.ofNat 1085449367081, Int.negSucc 587732669811, Int.ofNat 167757935794, Int.negSucc 71330444588,
    Int.ofNat 10447470391, Int.negSucc 3781217909, Int.ofNat 223629664, Int.negSucc 71822402, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 143565245694618, Int.negSucc 290734426775406, Int.ofNat 299536693140870, Int.negSucc 313451853313687, Int.ofNat 328237991362176, Int.negSucc 341011275896249, Int.ofNat 344809743528582, Int.negSucc 333805610451843,
    Int.ofNat 299913277532451, Int.negSucc 237970753611039, Int.ofNat 145718574107221, Int.negSucc 27798656089009, Int.negSucc 102078390226203, Int.ofNat 223140599797115, Int.negSucc 307883366241338, Int.ofNat 334956732965672,
    Int.negSucc 292058578584881, Int.ofNat 191699852248030, Int.negSucc 62931859364695, Int.negSucc 49308527858188, Int.ofNat 110078068624936, Int.negSucc 106383605890438, Int.ofNat 58478688465680, Int.negSucc 9899539168475,
    Int.negSucc 896355915770, Int.negSucc 39723262130077, Int.ofNat 101313548204709, Int.negSucc 133865722679205, Int.ofNat 94886620470177, Int.ofNat 14201362167112, Int.negSucc 140601600019351, Int.ofNat 212361374253491,
    Int.negSucc 177185660309063, Int.ofNat 46530064244401, Int.ofNat 109960062197622, Int.negSucc 204208586961105, Int.ofNat 180643220484702, Int.negSucc 57946435025697, Int.negSucc 86749954841343, Int.ofNat 166640337619508,
    Int.negSucc 137212494607520, Int.ofNat 28701294795036, Int.ofNat 81309728877589, Int.negSucc 123965333526565, Int.ofNat 78928306160805, Int.ofNat 10643432717383, Int.negSucc 75413721438213, Int.ofNat 76947118208637,
    Int.negSucc 24566598251555, Int.negSucc 35681569802281, Int.ofNat 56264762094694, Int.negSucc 30319034929016, Int.negSucc 11449955314482, Int.ofNat 35000379457517, Int.negSucc 26604421131608, Int.negSucc 1383665317805,
    Int.ofNat 22542242432081, Int.negSucc 19271973433498, Int.negSucc 660418443941, Int.ofNat 13830885497839, Int.negSucc 9965167890436, Int.negSucc 523694542250, Int.ofNat 6255237943755, Int.negSucc 5588382052243,
    Int.ofNat 1655448157948, Int.ofNat 1624778902282, Int.negSucc 2163332941627, Int.ofNat 1583058845816, Int.negSucc 934722613978, Int.ofNat 311323065686, Int.negSucc 138162773345, Int.ofNat 23061728374,
    Int.negSucc 8550642678, Int.ofNat 570641212, Int.negSucc 185747593, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 111102802393087, Int.ofNat 219633480867876, Int.negSucc 209325058623289, Int.ofNat 192551805231042, Int.negSucc 165619068310120, Int.ofNat 129194850501902, Int.negSucc 79844130341835, Int.ofNat 19672940189187,
    Int.ofNat 51554037708044, Int.negSucc 127085524643141, Int.ofNat 200720804967441, Int.negSucc 259854776830842, Int.ofNat 293511761047055, Int.negSucc 290424580208936, Int.ofNat 246671697077356, Int.negSucc 167856547525780,
    Int.ofNat 69916693978107, Int.ofNat 21236570506525, Int.negSucc 82451700073064, Int.ofNat 97318875274297, Int.negSucc 72181534795109, Int.ofNat 28589732889877, Int.negSucc 356442726976, Int.ofNat 10515988658845,
    Int.negSucc 57850544839131, Int.ofNat 113997060035923, Int.negSucc 133761173490599, Int.ofNat 88076981672555, Int.ofNat 19103128767412, Int.negSucc 140601600019351, Int.ofNat 210657807117579, Int.negSucc 184349943963831,
    Int.ofNat 64094005437700, Int.ofNat 89744105054085, Int.negSucc 195551797300151, Int.ofNat 195953915120891, Int.negSucc 91041390225069, Int.negSucc 54094370390171, Int.ofNat 155584925109879, Int.negSucc 158225994220654,
    Int.ofNat 67581645719122, Int.ofNat 49911053155053, Int.negSucc 120102515755543, Int.ofNat 105662652710961, Int.negSucc 25465982289248, Int.negSucc 56689267134200, Int.ofNat 85809214189868, Int.negSucc 52357799521429,
    Int.negSucc 11108813212637, Int.ofNat 54430183254274, Int.negSucc 48663325477809, Int.ofNat 8348338676912, Int.ofNat 28218508175626, Int.negSucc 35391879633332, Int.ofNat 14254219808496, Int.ofNat 14409777534821,
    Int.negSucc 24865439326567, Int.ofNat 10686726819958, Int.ofNat 8515068061301, Int.negSucc 13864579544289, Int.ofNat 6102746458801, Int.ofNat 3794872185460, Int.negSucc 7381023859479, Int.ofNat 4112904174534,
    Int.ofNat 296473097414, Int.negSucc 2008095899419, Int.ofNat 2094186197018, Int.negSucc 1380175942903, Int.ofNat 543091460849, Int.negSucc 252946649835, Int.ofNat 48335381765, Int.negSucc 18390278540,
    Int.ofNat 1388560284, Int.negSucc 458177396, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 46208568819665, Int.ofNat 95681958111116, Int.negSucc 106688441411632, Int.ofNat 123608049818004, Int.negSucc 146939169106377, Int.ofNat 173638351913461, Int.negSucc 202799808034991, Int.ofNat 229329395476214,
    Int.negSucc 250430965588782, Int.ofNat 259251803920283, Int.negSucc 252589182455881, Int.ofNat 225267587764482, Int.negSucc 178502898671438, Int.ofNat 115048144482426, Int.negSucc 45237581920289, Int.negSucc 18553273232825,
    Int.ofNat 62491017725690, Int.negSucc 77185549018743, Int.ofNat 63871981914925, Int.negSucc 33092477419311, Int.ofNat 6984355048306, Int.negSucc 3776331507392, Int.ofNat 33832673605181, Int.negSucc 84891846271286,
    Int.ofNat 128454983305577, Int.negSucc 130816016511839, Int.ofNat 71405765477746, Int.ofNat 35983502051919, Int.negSucc 150126145628294, Int.ofNat 212361374253491, Int.negSucc 184349943963831, Int.ofNat 70525437143931,
    Int.ofNat 79777510645233, Int.negSucc 189511574608191, Int.ofNat 203674600491863, Int.negSucc 114628238039607, Int.negSucc 27730350774517, Int.ofNat 142020847678315, Int.negSucc 168959131549618, Int.ofNat 98945507318925,
    Int.ofNat 18890290924259, Int.negSucc 108628579454718, Int.ofNat 121132299988952, Int.negSucc 57939845061707, Int.negSucc 31766184642714, Int.ofNat 84826897036794, Int.negSucc 72588851255971, Int.ofNat 15084547526187,
    Int.ofNat 42175890983259, Int.negSucc 58674128331979, Int.ofNat 28615655348276, Int.ofNat 14905573102416, Int.negSucc 36684696647316, Int.ofNat 27096065287443, Int.ofNat 1063166184033, Int.negSucc 22721661209658,
    Int.ofNat 20547750977690, Int.negSucc 1703285334620, Int.negSucc 13359370011656, Int.ofNat 12604281293178, Int.negSucc 1135442025561, Int.negSucc 7155056993863, Int.ofNat 6409124390081, Int.negSucc 1932431120388,
    Int.negSucc 1213770626717, Int.ofNat 2454492640560, Int.negSucc 1877914779574, Int.ofNat 888538814696, Int.negSucc 437415572919, Int.ofNat 96211726954, Int.negSucc 37638614219, Int.ofNat 3225043241,
    Int.negSucc 1078933868, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 111367442448081, Int.negSucc 222776936073479, Int.ofNat 223529362833472, Int.negSucc 223372380947983, Int.ofNat 222115772929668, Int.negSucc 217141110855504, Int.ofNat 207892928065723, Int.negSucc 191265043263315,
    Int.ofNat 167503370428811, Int.negSucc 134519382740926, Int.ofNat 95369734884458, Int.negSucc 51066158892867, Int.ofNat 8778199235077, Int.ofNat 27361944351496, Int.negSucc 49160013577845, Int.ofNat 54782558409245,
    Int.negSucc 43683340357108, Int.ofNat 23754799322187, Int.negSucc 6513632318487, Int.ofNat 4502220912972, Int.negSucc 26741508631635, Int.ofNat 68222965045263, Int.negSucc 114655577167009, Int.ofNat 138050406081118,
    Int.negSucc 117169264733179, Int.ofNat 43256029929412, Int.ofNat 65115175566190, Int.negSucc 166274471819564, Int.ofNat 214378630133438, Int.negSucc 177185660309063, Int.ofNat 64094005437700, Int.ofNat 79777510645233,
    Int.negSucc 187816849697167, Int.ofNat 206132280364555, Int.negSucc 127275813958207, Int.negSucc 9004756000759, Int.ofNat 129961989143141, Int.negSucc 172421186715256, Int.ofNat 120444515869324, Int.negSucc 8909786613212,
    Int.negSucc 93288271530451, Int.ofNat 127215986838114, Int.negSucc 82689402274987, Int.negSucc 4566487372333, Int.ofNat 75119676916514, Int.negSucc 84811548578888, Int.ofNat 38808935171850, Int.ofNat 23338094295935,
    Int.negSucc 58744624704369, Int.ofNat 45851258668877, Int.negSucc 3043910588484, Int.negSucc 31344032143938, Int.ofNat 35485916978239, Int.negSucc 13312940996127, Int.negSucc 14344845402802, Int.ofNat 25391998054883,
    Int.negSucc 13230266967171, Int.negSucc 7753988104071, Int.ofNat 16162215741676, Int.negSucc 7441837721086, Int.negSucc 4106244989503, Int.ofNat 7628996101607, Int.negSucc 4769710922741, Int.ofNat 361955832934,
    Int.ofNat 2421389294124, Int.negSucc 2324841572320, Int.ofNat 1358662430324, Int.negSucc 713676309973, Int.ofNat 181883523790, Int.negSucc 73336711868, Int.ofNat 7155564693, Int.negSucc 2427601204,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 61200839862515, Int.ofNat 121105252105042, Int.negSucc 116215559403690, Int.ofNat 108529757510755, Int.negSucc 97089008366550, Int.ofNat 82612144784215, Int.negSucc 64794114209982, Int.ofNat 44691417707475,
    Int.negSucc 23448323499226, Int.ofNat 2776655318137, Int.ofNat 14461133857908, Int.negSucc 26635061397352, Int.ofNat 30638709980197, Int.negSucc 27568994749383, Int.ofNat 17438107354565, Int.negSucc 6869703695253,
    Int.ofNat 435499551575, Int.negSucc 7219039769574, Int.ofNat 29645175854099, Int.negSucc 67160479630928, Int.ofNat 108937545659972, Int.negSucc 137740626418438, Int.ofNat 135399860566424, Int.negSucc 88389150711175,
    Int.ofNat 2062481769969, Int.ofNat 102508067071353, Int.negSucc 186477928982533, Int.ofNat 212888337094585, Int.negSucc 162596075330578, Int.ofNat 46530064244401, Int.ofNat 89744105054085, Int.negSucc 189511574608191,
    Int.ofNat 206132280364555, Int.negSucc 130805115709804, Int.ofNat 1192683912742, Int.ofNat 120560610510197, Int.negSucc 172989400298514, Int.ofNat 133789519441500, Int.negSucc 31265320937370, Int.negSucc 76424984906532,
    Int.ofNat 127790909685320, Int.negSucc 100356291255332, Int.ofNat 20726605352421, Int.ofNat 59499469685456, Int.negSucc 90126229156572, Int.ofNat 59005925129477, Int.ofNat 2645682917819, Int.negSucc 51334897495919,
    Int.ofNat 57184667231887, Int.negSucc 22298151766503, Int.negSucc 20789330771925, Int.ofNat 39081151183497, Int.negSucc 25588640556356, Int.negSucc 2990432753940, Int.ofNat 23999426362410, Int.negSucc 22073179210745,
    Int.ofNat 1607187458287, Int.ofNat 14797757589644, Int.negSucc 13187149110699, Int.ofNat 1611217845758, Int.ofNat 6902336013208, Int.negSucc 7503104696546, Int.ofNat 2658393928831, Int.ofNat 1720191211987,
    Int.negSucc 2557169329345, Int.ofNat 1931304030689, Int.negSucc 1096743743285, Int.ofNat 326495157844, Int.negSucc 136079291458, Int.ofNat 15178470560, Int.negSucc 5223020773, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9497261486283, Int.negSucc 18634965469235, Int.ofNat 16033702027751, Int.negSucc 12980319539436, Int.ofNat 8295467935710, Int.negSucc 3994809422156, Int.negSucc 671070856349, Int.ofNat 3650827230249,
    Int.negSucc 5395024427207, Int.ofNat 4481960901901, Int.negSucc 1688930276658, Int.negSucc 2533430526002, Int.ofNat 6209882516993, Int.negSucc 6147277698183, Int.negSucc 368827521682, Int.ofNat 17376821242665,
    Int.negSucc 44403846010396, Int.ofNat 80455935674145, Int.negSucc 116406272064302, Int.ofNat 142220547417911, Int.negSucc 143198750831026, Int.ofNat 109806602755402, Int.negSucc 40628363606113, Int.negSucc 53259746105099,
    Int.ofNat 145314409717797, Int.negSucc 205617312263891, Int.ofNat 205213210595676, Int.negSucc 137085539578286, Int.ofNat 18313522845722, Int.ofNat 109960062197622, Int.negSucc 195551797300151, Int.ofNat 203674600491863,
    Int.negSucc 127275813958207, Int.ofNat 1192683912742, Int.ofNat 116696802667089, Int.negSucc 173233578257088, Int.ofNat 142088488996836, Int.negSucc 46018629447209, Int.negSucc 62110185275020, Int.ofNat 125676254682911,
    Int.negSucc 113031599268212, Int.ofNat 41042278472609, Int.ofNat 42911552749917, Int.negSucc 89639592925747, Int.ofNat 74749518499530, Int.negSucc 16778813057667, Int.negSucc 40348611494195, Int.ofNat 61631423707940,
    Int.negSucc 38781862015395, Int.negSucc 6661842027567, Int.ofNat 37466429358516, Int.negSucc 34449467886805, Int.ofNat 8786642556403, Int.ofNat 17562647840085, Int.negSucc 26006523793072, Int.ofNat 11956654712409,
    Int.ofNat 8497249361630, Int.negSucc 16319130328221, Int.ofNat 8659529335672, Int.ofNat 3794653958386, Int.negSucc 9119122387771, Int.ofNat 5333093006780, Int.ofNat 139462705994, Int.negSucc 2370005873729,
    Int.ofNat 2530244341267, Int.negSucc 1583394736320, Int.ofNat 556257993901, Int.negSucc 240513221760, Int.ofNat 30803366726, Int.negSucc 10753278062, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9953914296879, Int.ofNat 20437339981292, Int.negSucc 20086578597109, Int.ofNat 20829771134296, Int.negSucc 20712172369668, Int.ofNat 21639680998206, Int.negSucc 21468839846348, Int.ofNat 21746500363306,
    Int.negSucc 19916005394704, Int.ofNat 16777455442435, Int.negSucc 9391196996963, Int.negSucc 2220549126065, Int.ofNat 20399476325683, Int.negSucc 44774851773613, Int.ofNat 74568061925199, Int.negSucc 106682412269671,
    Int.ofNat 134478617718469, Int.negSucc 151223891877387, Int.ofNat 146311664703434, Int.negSucc 115104915318751, Int.ofNat 53833839733708, Int.ofNat 28325714802849, Int.negSucc 116611769490715, Int.ofNat 186482775071997,
    Int.negSucc 213777403621652, Int.ofNat 183970436265268, Int.negSucc 96859457009050, Int.negSucc 22466825257208, Int.ofNat 137387869683025, Int.negSucc 204208586961105, Int.ofNat 195953915120891, Int.negSucc 114628238039607,
    Int.negSucc 9004756000759, Int.ofNat 120560610510197, Int.negSucc 173233578257088, Int.ofNat 145226820087666, Int.negSucc 52841948644740, Int.negSucc 53852505565070, Int.ofNat 122356417494842, Int.negSucc 120818012490340,
    Int.ofNat 55852029906564, Int.ofNat 28962420174336, Int.negSucc 85063481017677, Int.ofNat 84673675161894, Int.negSucc 33824717440329, Int.negSucc 27957106421337, Int.ofNat 60601075309790, Int.negSucc 50201504255936,
    Int.ofNat 8810270669235, Int.ofNat 30608825921517, Int.negSucc 39684916356206, Int.ofNat 19961293315422, Int.ofNat 8419281265072, Int.negSucc 25310577204547, Int.ofNat 20469726985725, Int.negSucc 743573987838,
    Int.negSucc 15560253459238, Int.ofNat 14894556170652, Int.negSucc 1396310046135, Int.negSucc 8634106876225, Int.ofNat 7774118140631, Int.negSucc 2342581857398, Int.negSucc 1565886102415, Int.ofNat 3010454316738,
    Int.negSucc 2139282162597, Int.ofNat 898757325913, Int.negSucc 404956296390, Int.ofNat 59846541068, Int.negSucc 21199319609, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 12557351674343, Int.negSucc 24891215586470, Int.ofNat 22901247205324, Int.negSucc 20278913552626, Int.ofNat 15382179244923, Int.negSucc 9291481758917, Int.negSucc 47957893264, Int.ofNat 11414999488470,
    Int.negSucc 27134595956020, Int.ofNat 45411771337560, Int.negSucc 68181946266409, Int.ofNat 92255075500600, Int.negSucc 117906833538354, Int.ofNat 139691221992821, Int.negSucc 155137728761828, Int.ofNat 157168118093628,
    Int.negSucc 141838332652274, Int.ofNat 104818091231426, Int.negSucc 46174928755843, Int.negSucc 28133340684216, Int.ofNat 107804851881773, Int.negSucc 174269412618636, Int.ofNat 210985141367532, Int.negSucc 201120493695656,
    Int.ofNat 141650582291317, Int.negSucc 41932187006248, Int.negSucc 72683102992273, Int.ofNat 166568402429960, Int.negSucc 208863679284148, Int.ofNat 180643220484702, Int.negSucc 91041390225069, Int.negSucc 27730350774517,
    Int.ofNat 129961989143141, Int.negSucc 172989400298514, Int.ofNat 142088488996836, Int.negSucc 52841948644740, Int.negSucc 51460855387768, Int.ofNat 119709554738882, Int.negSucc 123788941653558, Int.ofNat 65992829924200,
    Int.ofNat 18026279313380, Int.negSucc 79251450365157, Int.ofNat 89337598572882, Int.negSucc 47933622572091, Int.negSucc 14843148668949, Int.ofNat 56663470192425, Int.negSucc 57273696803129, Int.ofNat 23063803230931,
    Int.ofNat 20142337072331, Int.negSucc 41301261331455, Int.ofNat 30013156534250, Int.negSucc 1436783244750, Int.negSucc 21684808755114, Int.ofNat 25520489353724, Int.negSucc 10083466152612, Int.negSucc 10971514661658,
    Int.ofNat 18271080710686, Int.negSucc 7621972092105, Int.negSucc 5538801813305, Int.ofNat 9234738475960, Int.negSucc 5449066126788, Int.negSucc 25925821197, Int.ofNat 3161337965587, Int.negSucc 2688559240496,
    Int.ofNat 1375410049410, Int.negSucc 649526962209, Int.ofNat 111381062544, Int.negSucc 40043159262, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 28920971481815, Int.negSucc 59247081179748, Int.ofNat 62934858012073, Int.negSucc 69399044390514, Int.ofNat 78174713773715, Int.negSucc 89457306396744, Int.ofNat 102770047637979, Int.negSucc 117556209673727,
    Int.ofNat 133069467926199, Int.negSucc 147411945799118, Int.ofNat 159244697989980, Int.negSucc 164956543834249, Int.ofNat 162707915802346, Int.negSucc 147875792392465, Int.ofNat 119508651898703, Int.negSucc 74763861606740,
    Int.ofNat 16691057278515, Int.ofNat 51357434020937, Int.negSucc 119591199127852, Int.ofNat 176646247994628, Int.negSucc 209211089748246, Int.ofNat 205206211064148, Int.negSucc 160549902162202, Int.ofNat 77959117387487,
    Int.ofNat 25005056412458, Int.negSucc 124670070543102, Int.ofNat 191833666825700, Int.negSucc 204040926979708, Int.ofNat 155484064324836, Int.negSucc 57946435025697, Int.negSucc 54094370390171, Int.ofNat 142020847678315,
    Int.negSucc 172421186715256, Int.ofNat 133789519441500, Int.negSucc 46018629447209, Int.negSucc 53852505565070, Int.ofNat 119709554738882, Int.negSucc 124225778688541, Int.ofNat 71466888723038, Int.ofNat 10088345325295,
    Int.negSucc 74867822353857, Int.ofNat 91577237085119, Int.negSucc 58219628623620, Int.negSucc 2547415552198, Int.ofNat 51754722094276, Int.negSucc 61901544928681, Int.ofNat 34305683774708, Int.ofNat 9095883393352,
    Int.negSucc 39463527752554, Int.ofNat 37860856546600, Int.negSucc 10982492133779, Int.negSucc 16531388065305, Int.ofNat 27082008448631, Int.negSucc 17430419965112, Int.negSucc 3858275691196, Int.ofNat 17815765777230,
    Int.negSucc 13406976093097, Int.negSucc 143264370816, Int.ofNat 9066475823698, Int.negSucc 8579352898011, Int.ofNat 2217719562336, Int.ofNat 2738968098758, Int.negSucc 3111931313621, Int.ofNat 1989924078923,
    Int.negSucc 992326506060, Int.ofNat 198679733187, Int.negSucc 72510585692, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 81320021346444, Int.ofNat 163546641205872, Int.negSucc 164910072193834, Int.ofNat 167679307507630, Int.negSucc 170156744312706, Int.ofNat 172713988836631, Int.negSucc 173324528101329, Int.ofNat 171569078154778,
    Int.negSucc 165217375535950, Int.ofNat 153021050488661, Int.negSucc 133096958996396, Int.ofNat 103904080869467, Int.negSucc 65241183259519, Int.ofNat 16739470882452, Int.ofNat 38086659743300, Int.negSucc 96448615302835,
    Int.ofNat 149817163486730, Int.negSucc 191796231535374, Int.ofNat 211363188856745, Int.negSucc 202656285576562, Int.ofNat 160640783560385, Int.negSucc 88533034490844, Int.negSucc 3021334361397, Int.ofNat 97380961402711,
    Int.negSucc 170736082435009, Int.ofNat 204974156405349, Int.negSucc 185633937152059, Int.ofNat 116755984188035, Int.negSucc 15810243487776, Int.negSucc 86749954841343, Int.ofNat 155584925109879, Int.negSucc 168959131549618,
    Int.ofNat 120444515869324, Int.negSucc 31265320937370, Int.negSucc 62110185275020, Int.ofNat 122356417494842, Int.negSucc 123788941653558, Int.ofNat 71466888723038, Int.ofNat 6990600149388, Int.negSucc 72837536994905,
    Int.ofNat 93403504191217, Int.negSucc 64227470657383, Int.ofNat 6418261725722, Int.ofNat 46695469906098, Int.negSucc 64754575644629, Int.ofNat 42316483129669, Int.negSucc 167069674537, Int.negSucc 35009831375637,
    Int.ofNat 42315337211293, Int.negSucc 19795173211155, Int.negSucc 10237104478560, Int.ofNat 26178638746410, Int.negSucc 22324504529977, Int.ofNat 3920668350447, Int.ofNat 14066698152325, Int.negSucc 17395185841119,
    Int.ofNat 6405292934298, Int.ofNat 6966058099499, Int.negSucc 10920444494447, Int.ofNat 4939755735784, Int.ofNat 1530565154552, Int.negSucc 3258664877107, Int.ofNat 2714327824718, Int.negSucc 1443711972564,
    Int.ofNat 339846912032, Int.negSucc 125939438307, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 73042567425343, Int.negSucc 145508202215665, Int.ofNat 141455517745479, Int.negSucc 135856891229552, Int.ofNat 126004186399222, Int.negSucc 113532463190282, Int.ofNat 95518946652907, Int.negSucc 73545952890239,
    Int.ofNat 44966336512147, Int.negSucc 11792409298779, Int.negSucc 27399786562956, Int.ofNat 69454317802232, Int.negSucc 113313349156535, Int.ofNat 154159441000394, Int.negSucc 187716153461364, Int.ofNat 208286747876615,
    Int.negSucc 209759531273763, Int.ofNat 188930902495087, Int.negSucc 142517979881471, Int.ofNat 75201437401909, Int.ofNat 7623087314617, Int.negSucc 90944288032412, Int.ofNat 160574272563029, Int.negSucc 199134814212392,
    Int.ofNat 195360948499969, Int.negSucc 147314809713018, Int.ofNat 62899415123472, Int.ofNat 34970197436688, Int.negSucc 120702567215034, Int.ofNat 166640337619508, Int.negSucc 158225994220654, Int.ofNat 98945507318925,
    Int.negSucc 8909786613212, Int.negSucc 76424984906532, Int.ofNat 125676254682911, Int.negSucc 120818012490340, Int.ofNat 65992829924200, Int.ofNat 10088345325295, Int.negSucc 72837536994905, Int.ofNat 94285533878872,
    Int.negSucc 66688259333210, Int.ofNat 10956768458563, Int.ofNat 42139222362386, Int.negSucc 65444341600415, Int.ofNat 47972869878269, Int.negSucc 7360984331715, Int.negSucc 29572576034023, Int.ofNat 43443361301045,
    Int.negSucc 27418590039006, Int.negSucc 2894098233286, Int.ofNat 23957604953970, Int.negSucc 25537686142832, Int.ofNat 10816568543889, Int.ofNat 8661385731633, Int.negSucc 18858321233410, Int.ofNat 12522431262957,
    Int.ofNat 3123868009464, Int.negSucc 11693755989980, Int.ofNat 7738898412989, Int.negSucc 560058547807, Int.negSucc 2974613492494, Int.ofNat 3476394024434, Int.negSucc 1999540823740, Int.ofNat 557697496668,
    Int.negSucc 209899063845, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r1_e0_p5 : List (List Int) := [
  [
    Int.ofNat 7586383228785, Int.negSucc 17008425897254, Int.ofNat 23290492035366, Int.negSucc 33187999993705, Int.ofNat 47506429070180, Int.negSucc 65070881184623, Int.ofNat 86587788848951, Int.negSucc 110081178343743,
    Int.ofNat 135831149472416, Int.negSucc 160565482836789, Int.ofNat 183765276697548, Int.negSucc 200698550144131, Int.ofNat 210050467134506, Int.negSucc 206468942032032, Int.ofNat 188869871755631, Int.negSucc 153761397615073,
    Int.ofNat 102637290369257, Int.negSucc 37536201870704, Int.negSucc 35050652178474, Int.ofNat 105528010246990, Int.negSucc 163343381036541, Int.ofNat 195519166684777, Int.negSucc 194813630771362, Int.ofNat 156367064078391,
    Int.negSucc 86528575123526, Int.negSucc 1665835661984, Int.ofNat 87793573572501, Int.negSucc 148446879189808, Int.ofNat 167587451766864, Int.negSucc 137212494607520, Int.ofNat 67581645719122, Int.ofNat 18890290924259,
    Int.negSucc 93288271530451, Int.ofNat 127790909685320, Int.negSucc 113031599268212, Int.ofNat 55852029906564, Int.ofNat 18026279313380, Int.negSucc 74867822353857, Int.ofNat 93403504191217, Int.negSucc 66688259333210,
    Int.ofNat 12157957906415, Int.ofNat 39291353394526, Int.negSucc 64525626186186, Int.ofNat 51986452536783, Int.negSucc 13271599883735, Int.negSucc 24889569994317, Int.ofNat 42906179883672, Int.negSucc 33222481294665,
    Int.ofNat 4666151339648, Int.ofNat 21096084028152, Int.negSucc 27899103048006, Int.ofNat 16129610903407, Int.ofNat 3324799375871, Int.negSucc 17915571296999, Int.ofNat 16855231036059, Int.negSucc 1807815287080,
    Int.negSucc 10459551759711, Int.ofNat 10123710480857, Int.negSucc 3433992766090, Int.negSucc 2142057218688, Int.ofNat 4154259326510, Int.negSucc 2635257761018, Int.ofNat 878373557252, Int.negSucc 335838502152,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 88998592282720, Int.ofNat 179200820896133, Int.negSucc 182135964183546, Int.ofNat 187022269234638, Int.negSucc 192824625509962, Int.ofNat 199118415039880, Int.negSucc 204549701074556, Int.ofNat 207844679243850,
    Int.negSucc 207455185953082, Int.ofNat 201248156146248, Int.negSucc 187932055792326, Int.ofNat 165036828482080, Int.negSucc 132547988782872, Int.ofNat 88988378296163, Int.negSucc 37123169412909, Int.negSucc 21666802487047,
    Int.ofNat 80803458087158, Int.negSucc 135040727028986, Int.ofNat 175402491491183, Int.negSucc 194888518088757, Int.ofNat 187605400190192, Int.negSucc 150887620860643, Int.ofNat 89388631460509, Int.negSucc 10812978303111,
    Int.negSucc 68027217733991, Int.ofNat 131600628200626, Int.negSucc 162917574919332, Int.ofNat 153183350317226, Int.negSucc 104653446383195, Int.ofNat 28701294795036, Int.ofNat 49911053155053, Int.negSucc 108628579454718,
    Int.ofNat 127215986838114, Int.negSucc 100356291255332, Int.ofNat 41042278472609, Int.ofNat 28962420174336, Int.negSucc 79251450365157, Int.ofNat 91577237085119, Int.negSucc 64227470657383, Int.ofNat 10956768458563,
    Int.ofNat 39291353394526, Int.negSucc 63856484314707, Int.ofNat 54229792974059, Int.negSucc 17766177598135, Int.negSucc 21914423331821, Int.ofNat 42574819905980, Int.negSucc 36818585860413, Int.ofNat 10898656157195,
    Int.ofNat 17846881063341, Int.negSucc 29477979366065, Int.ofNat 19984426454174, Int.negSucc 1048350908418, Int.negSucc 15372033148730, Int.ofNat 18873032267624, Int.negSucc 6926650114951, Int.negSucc 7342865315785,
    Int.ofNat 11646386415135, Int.negSucc 6763539152351, Int.negSucc 720251724628, Int.ofNat 4584519142090, Int.negSucc 3303413854048, Int.ofNat 1328272208527, Int.negSucc 516044527698, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 93564983389323, Int.negSucc 186698390239597, Int.ofNat 183630182974711, Int.negSucc 179266371454716, Int.ofNat 171491923573913, Int.negSucc 161216500814293, Int.ofNat 146217260909408, Int.negSucc 127099018346542,
    Int.ofNat 102023968597209, Int.negSucc 71626778771120, Int.ofNat 35298833274457, Int.ofNat 5732972345649, Int.negSucc 49781737667376, Int.ofNat 94486257519388, Int.negSucc 135191729109487, Int.ofNat 168571384218446,
    Int.negSucc 187883391269461, Int.ofNat 190614408103708, Int.negSucc 171370620703507, Int.ofNat 131860602702746, Int.negSucc 73141541718907, Int.ofNat 3762618212538, Int.ofNat 66234566722220, Int.negSucc 124243797529196,
    Int.ofNat 156761335987024, Int.negSucc 157286021445945, Int.ofNat 121827866140986, Int.negSucc 59971721042340, Int.negSucc 14689843819199, Int.ofNat 81309728877589, Int.negSucc 120102515755543, Int.ofNat 121132299988952,
    Int.negSucc 82689402274987, Int.ofNat 20726605352421, Int.ofNat 42911552749917, Int.negSucc 85063481017677, Int.ofNat 89337598572882, Int.negSucc 58219628623620, Int.ofNat 6418261725722, Int.ofNat 42139222362386,
    Int.negSucc 64525626186186, Int.ofNat 54229792974059, Int.negSucc 19532707724771, Int.negSucc 20616172313010, Int.ofNat 42955238699645, Int.negSucc 38468918075923, Int.ofNat 14673077411928, Int.ofNat 14464415383503,
    Int.negSucc 29822224836469, Int.ofNat 22884642416400, Int.negSucc 4586807712735, Int.negSucc 12294209561673, Int.ofNat 19032043803135, Int.negSucc 11382350459547, Int.negSucc 3049431943936, Int.ofNat 12037539217166,
    Int.negSucc 10035402247197, Int.ofNat 1228409362782, Int.ofNat 4587910511015, Int.negSucc 3937135986589, Int.ofNat 1929157255242, Int.negSucc 761780017078, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 16809436938455, Int.ofNat 32209901130824, Int.negSucc 26063569701046, Int.ofNat 17086637623467, Int.negSucc 3300983785528, Int.negSucc 13188751341965, Int.ofNat 34272676199706, Int.negSucc 57315074629340,
    Int.ofNat 83774071817880, Int.negSucc 110135808693261, Int.ofNat 136978898898108, Int.negSucc 159816260568557, Int.ofNat 178088509325213, Int.negSucc 186951594055271, Int.ofNat 185132210684264, Int.negSucc 169203456534974,
    Int.ofNat 138666395785971, Int.negSucc 94244470336631, Int.ofNat 38310278888937, Int.ofNat 22249445982463, Int.negSucc 81400367239243, Int.ofNat 127864596021611, Int.negSucc 154987253137347, Int.ofNat 154496774267401,
    Int.negSucc 125851109588302, Int.ofNat 72912398859281, Int.negSucc 5717551190433, Int.negSucc 59177531843062, Int.ofNat 107268728496700, Int.negSucc 123965333526565, Int.ofNat 105662652710961, Int.negSucc 57939845061707,
    Int.negSucc 4566487372333, Int.ofNat 59499469685456, Int.negSucc 89639592925747, Int.ofNat 84673675161894, Int.negSucc 47933622572091, Int.negSucc 2547415552198, Int.ofNat 46695469906098, Int.negSucc 65444341600415,
    Int.ofNat 51986452536783, Int.negSucc 17766177598135, Int.negSucc 20616172313010, Int.ofNat 43268560769899, Int.negSucc 38955680650965, Int.ofNat 16178136037444, Int.ofNat 11511849037323, Int.negSucc 28863103298820,
    Int.ofNat 25214579717126, Int.negSucc 7847621831436, Int.negSucc 9565809207407, Int.ofNat 18402467987005, Int.negSucc 14635531566245, Int.ofNat 1374504317113, Int.ofNat 11288819633603, Int.negSucc 12677606274639,
    Int.ofNat 3539539024347, Int.ofNat 4011533406331, Int.negSucc 4460819046587, Int.ofNat 2691847332896, Int.negSucc 1080664675390, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 68465644546908, Int.ofNat 138179689322617, Int.negSucc 141519982433452, Int.ofNat 146997360001033, Int.negSucc 153968507804490, Int.ofNat 161916975058728, Int.negSucc 170021389316782, Int.ofNat 176980983307959,
    Int.negSucc 181887476996367, Int.ofNat 182574061723299, Int.negSucc 178327109789315, Int.ofNat 166434176742515, Int.negSucc 147016682661434, Int.ofNat 117784654322402, Int.negSucc 80679592440003, Int.ofNat 35369381510007,
    Int.ofNat 13568884138587, Int.negSucc 63227534635847, Int.ofNat 106920401614330, Int.negSucc 139063491166297, Int.ofNat 153931030865261, Int.negSucc 146915291007387, Int.ofNat 118288369657172, Int.negSucc 69771876980981,
    Int.ofNat 10589330047476, Int.ofNat 49343698998389, Int.negSucc 96628557712890, Int.ofNat 119969391051982, Int.negSucc 114185396404577, Int.ofNat 78928306160805, Int.negSucc 25465982289248, Int.negSucc 31766184642714,
    Int.ofNat 75119676916514, Int.negSucc 90126229156572, Int.ofNat 74749518499530, Int.negSucc 33824717440329, Int.negSucc 14843148668949, Int.ofNat 51754722094276, Int.negSucc 64754575644629, Int.ofNat 47972869878269,
    Int.negSucc 13271599883735, Int.negSucc 21914423331821, Int.ofNat 42955238699645, Int.negSucc 38955680650965, Int.ofNat 16480505438383, Int.ofNat 9755610292886, Int.negSucc 27430689793710, Int.ofNat 27000956218216,
    Int.negSucc 10995856021937, Int.negSucc 7636923374517, Int.ofNat 17988269531124, Int.negSucc 16568681354418, Int.ofNat 4951227691494, Int.ofNat 9650613721461, Int.negSucc 14239075563295, Int.ofNat 5979010740838,
    Int.ofNat 2779472864976, Int.negSucc 4806948480203, Int.ofNat 3609522560020, Int.negSucc 1473633648259, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 84923243607014, Int.negSucc 169692605813164, Int.ofNat 167925185224106, Int.negSucc 165491734485077, Int.ofNat 160814781849110, Int.negSucc 154454108650140, Int.ofNat 144742070027404, Int.negSucc 131901911472446,
    Int.ofNat 114536003102247, Int.negSucc 92729569014337, Int.ofNat 65963404982658, Int.negSucc 34574552057036, Int.negSucc 293072881865, Int.ofNat 37573942078801, Int.negSucc 73887218154690, Int.ofNat 107258741428892,
    Int.negSucc 132475123615130, Int.ofNat 147371221953527, Int.negSucc 147066503741050, Int.ofNat 131116166353040, Int.negSucc 98674326889641, Int.ofNat 53184734442760, Int.negSucc 700425084536, Int.negSucc 51536171072887,
    Int.ofNat 92527446373878, Int.negSucc 115791083598964, Int.ofNat 113802850746417, Int.negSucc 87788676377664, Int.ofNat 42775595096278, Int.ofNat 10643432717383, Int.negSucc 56689267134200, Int.ofNat 84826897036794,
    Int.negSucc 84811548578888, Int.ofNat 59005925129477, Int.negSucc 16778813057667, Int.negSucc 27957106421337, Int.ofNat 56663470192425, Int.negSucc 61901544928681, Int.ofNat 42316483129669, Int.negSucc 7360984331715,
    Int.negSucc 24889569994317, Int.ofNat 42574819905980, Int.negSucc 38468918075923, Int.ofNat 16178136037444, Int.ofNat 9755610292886, Int.negSucc 26757254856158, Int.ofNat 28007397313726, Int.negSucc 13477301469926,
    Int.negSucc 6536809909546, Int.ofNat 18178939889680, Int.negSucc 17425756229720, Int.ofNat 7154824046932, Int.ofNat 7550025805653, Int.negSucc 14557068196297, Int.ofNat 8297143130873, Int.ofNat 937232467978,
    Int.negSucc 4935143220757, Int.ofNat 4652273521804, Int.negSucc 1932097449940, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 26331780648090, Int.ofNat 51721099776109, Int.negSucc 47000377551498, Int.ofNat 40341309376090, Int.negSucc 29795217161451, Int.ofNat 17262568663372, Int.negSucc 879910484075, Int.negSucc 17200875496623,
    Int.ofNat 38456949330491, Int.negSucc 60288928874643, Int.ofNat 83370466518540, Int.negSucc 104615050885085, Int.ofNat 123540170347957, Int.negSucc 136964310083529, Int.ofNat 143307262613861, Int.negSucc 140394334871311,
    Int.ofNat 126385235614121, Int.negSucc 101851776145635, Int.ofNat 66282762613114, Int.negSucc 24450440728750, Int.negSucc 21414690932869, Int.ofNat 63028784289267, Int.negSucc 95913482533925, Int.ofNat 112630480220263,
    Int.negSucc 109888630938917, Int.ofNat 87639426868960, Int.negSucc 48162852906794, Int.ofNat 1590631635084, Int.ofNat 44009064641033, Int.negSucc 75413721438213, Int.ofNat 85809214189868, Int.negSucc 72588851255971,
    Int.ofNat 38808935171850, Int.ofNat 2645682917819, Int.negSucc 40348611494195, Int.ofNat 60601075309790, Int.negSucc 57273696803129, Int.ofNat 34305683774708, Int.negSucc 167069674537, Int.negSucc 29572576034023,
    Int.ofNat 42906179883672, Int.negSucc 36818585860413, Int.ofNat 14673077411928, Int.ofNat 11511849037323, Int.negSucc 27430689793710, Int.ofNat 28007397313726, Int.negSucc 14439431046310, Int.negSucc 6073284740235,
    Int.ofNat 18681870252694, Int.negSucc 17636976117534, Int.ofNat 8066565272650, Int.ofNat 5468773382676, Int.negSucc 13837909826685, Int.ofNat 10284958620233, Int.negSucc 1327158343065, Int.negSucc 4847405365041,
    Int.ofNat 5764773711800, Int.negSucc 2436122871663, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 44965884434021, Int.ofNat 90813846442275, Int.negSucc 93809993976334, Int.ofNat 98320724828971, Int.negSucc 104590736347149, Int.ofNat 111566712781721, Int.negSucc 119477668532563, Int.ofNat 126597453023279,
    Int.negSucc 133220303821366, Int.ofNat 136828407724578, Int.negSucc 137936756265374, Int.ofNat 133407845775069, Int.negSucc 124298566475902, Int.ofNat 107519037788921, Int.negSucc 85157299600259, Int.ofNat 55364525296357,
    Int.negSucc 21665267278813, Int.negSucc 15258999108021, Int.ofNat 50736908990990, Int.negSucc 81203984337236, Int.ofNat 102527890651799, Int.negSucc 110003094778599, Int.ofNat 103012211862090, Int.negSucc 79486467882873,
    Int.ofNat 44627927450547, Int.negSucc 2215652019856, Int.negSucc 38437325436593, Int.ofNat 69244960926043, Int.negSucc 83731556381281, Int.ofNat 76947118208637, Int.negSucc 52357799521429, Int.ofNat 15084547526187,
    Int.ofNat 23338094295935, Int.negSucc 51334897495919, Int.ofNat 61631423707940, Int.negSucc 50201504255936, Int.ofNat 23063803230931, Int.ofNat 9095883393352, Int.negSucc 35009831375637, Int.ofNat 43443361301045,
    Int.negSucc 33222481294665, Int.ofNat 10898656157195, Int.ofNat 14464415383503, Int.negSucc 28863103298820, Int.ofNat 27000956218216, Int.negSucc 13477301469926, Int.negSucc 6073284740235, Int.ofNat 18939291290801,
    Int.negSucc 17618680812790, Int.ofNat 8213551541068, Int.ofNat 3831533310473, Int.negSucc 12602153493644, Int.ofNat 11810497361953, Int.negSucc 3698680116174, Int.negSucc 4593389152878, Int.ofNat 6868666550230,
    Int.negSucc 2954446886911, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r1_e0_p6 : List (List Int) := [
  [
    Int.ofNat 65140576350283, Int.negSucc 130555480313628, Int.ofNat 129411264535860, Int.negSucc 128556987766668, Int.ofNat 125845141283353, Int.negSucc 122674593879523, Int.ofNat 116860888074798, Int.negSucc 109472855292874,
    Int.ofNat 98563808200626, Int.negSucc 84919291637792, Int.ofNat 67293825355848, Int.negSucc 46342785420979, Int.ofNat 22142339068876, Int.ofNat 4546424005334, Int.negSucc 31782886468318, Int.ofNat 58547366402553,
    Int.negSucc 81071367323741, Int.ofNat 98318946482645, Int.negSucc 105906921040946, Int.ofNat 103664092853251, Int.negSucc 89092600470073, Int.ofNat 64112741283727, Int.negSucc 30718870529419, Int.negSucc 6676535751150,
    Int.ofNat 41433383459489, Int.negSucc 68523248558865, Int.ofNat 81015947418486, Int.negSucc 77254881490853, Int.ofNat 56937685793959, Int.negSucc 24566598251555, Int.negSucc 11108813212637, Int.ofNat 42175890983259,
    Int.negSucc 58744624704369, Int.ofNat 57184667231887, Int.negSucc 38781862015395, Int.ofNat 8810270669235, Int.ofNat 20142337072331, Int.negSucc 39463527752554, Int.ofNat 42315337211293, Int.negSucc 27418590039006,
    Int.ofNat 4666151339648, Int.ofNat 17846881063341, Int.negSucc 29822224836469, Int.ofNat 25214579717126, Int.negSucc 10995856021937, Int.negSucc 6536809909546, Int.ofNat 18681870252694, Int.negSucc 17618680812790,
    Int.ofNat 8179583414414, Int.ofNat 2937719061922, Int.negSucc 11500197459979, Int.ofNat 12821936332080, Int.negSucc 5790539658587, Int.negSucc 4261884138203, Int.ofNat 7870347088805, Int.negSucc 3446854701396,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24861902391626, Int.ofNat 49059214536327, Int.negSucc 45846172849294, Int.ofNat 41262752788862, Int.negSucc 34002009701412, Int.ofNat 25317881979596, Int.negSucc 13863759839368, Int.ofNat 1131762457525,
    Int.ofNat 14101078109121, Int.negSucc 29944834114236, Int.ofNat 47230473575327, Int.negSucc 63616821658988, Int.ofNat 79258271229354, Int.negSucc 91589487271491, Int.ofNat 99988788618777, Int.negSucc 102358613440996,
    Int.ofNat 97649472961462, Int.negSucc 85382915486010, Int.ofNat 64990632645940, Int.negSucc 38725700789767, Int.ofNat 7604646884941, Int.ofNat 23422573657179, Int.negSucc 51437119850371, Int.ofNat 71092149137458,
    Int.negSucc 79065498164881, Int.ofNat 73782870781417, Int.negSucc 54557263157187, Int.ofNat 26439162482440, Int.ofNat 6591214886086, Int.negSucc 35681569802281, Int.ofNat 54430183254274, Int.negSucc 58674128331979,
    Int.ofNat 45851258668877, Int.negSucc 22298151766503, Int.negSucc 6661842027567, Int.ofNat 30608825921517, Int.negSucc 41301261331455, Int.ofNat 37860856546600, Int.negSucc 19795173211155, Int.negSucc 2894098233286,
    Int.ofNat 21096084028152, Int.negSucc 29477979366065, Int.ofNat 22884642416400, Int.negSucc 7847621831436, Int.negSucc 7636923374517, Int.ofNat 18178939889680, Int.negSucc 17636976117534, Int.ofNat 8213551541068,
    Int.ofNat 2937719061922, Int.negSucc 11064601152215, Int.ofNat 13320381889824, Int.negSucc 7228357915863, Int.negSucc 3959183072153, Int.ofNat 8673443730520, Int.negSucc 3868918542384, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 29398483953544, Int.ofNat 59448484450289, Int.negSucc 61602048277043, Int.ofNat 64897676982077, Int.negSucc 69479526130160, Int.ofNat 74680254768508, Int.negSucc 80659088022110, Int.ofNat 86281010346555,
    Int.negSucc 91780345801416, Int.ofNat 95451861455995, Int.negSucc 97698913613437, Int.ofNat 96326495037868, Int.negSucc 92079378848842, Int.ofNat 82684528011619, Int.negSucc 69474828061585, Int.ofNat 50905601921991,
    Int.negSucc 29083292336597, Int.ofNat 4184642043788, Int.ofNat 21104385632159, Int.negSucc 44331344109325, Int.ofNat 63170671924946, Int.negSucc 73651381098668, Int.ofNat 75454274858475, Int.negSucc 65536993899455,
    Int.ofNat 46926940149238, Int.negSucc 20487107943784, Int.negSucc 8208733606509, Int.ofNat 33718282365458, Int.negSucc 51773595704303, Int.ofNat 56264762094694, Int.negSucc 48663325477809, Int.ofNat 28615655348276,
    Int.negSucc 3043910588484, Int.negSucc 20789330771925, Int.ofNat 37466429358516, Int.negSucc 39684916356206, Int.ofNat 30013156534250, Int.negSucc 10982492133779, Int.negSucc 10237104478560, Int.ofNat 23957604953970,
    Int.negSucc 27899103048006, Int.ofNat 19984426454174, Int.negSucc 4586807712735, Int.negSucc 9565809207407, Int.ofNat 17988269531124, Int.negSucc 17425756229720, Int.ofNat 8066565272650, Int.ofNat 3831533310473,
    Int.negSucc 11500197459979, Int.ofNat 13320381889824, Int.negSucc 7740679088355, Int.negSucc 3779998631389, Int.ofNat 9193850354352, Int.negSucc 4178432025774, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 45439734305465, Int.negSucc 91194803961396, Int.ofNat 90383640445384, Int.negSucc 90028544763083, Int.ofNat 88280212628978, Int.negSucc 86477736939907, Int.ofNat 82809203311022, Int.negSucc 78305793108946,
    Int.ofNat 71418897543123, Int.negSucc 62825766403241, Int.ofNat 51603641484692, Int.negSucc 38073481819919, Int.ofNat 22416741953314, Int.negSucc 4648907320501, Int.negSucc 13507375987035, Int.ofNat 32279838975629,
    Int.negSucc 48353526657920, Int.ofNat 62227902069158, Int.negSucc 69775995557155, Int.ofNat 71975052612303, Int.negSucc 65695445588416, Int.ofNat 52669247308437, Int.negSucc 32995330761249, Int.ofNat 9076204117379,
    Int.ofNat 14788430909431, Int.negSucc 36488476730079, Int.ofNat 49683872052895, Int.negSucc 54236508069028, Int.ofNat 46852785831150, Int.negSucc 30319034929016, Int.ofNat 8348338676912, Int.ofNat 14905573102416,
    Int.negSucc 31344032143938, Int.ofNat 39081151183497, Int.negSucc 34449467886805, Int.ofNat 19961293315422, Int.negSucc 1436783244750, Int.negSucc 16531388065305, Int.ofNat 26178638746410, Int.negSucc 25537686142832,
    Int.ofNat 16129610903407, Int.negSucc 1048350908418, Int.negSucc 12294209561673, Int.ofNat 18402467987005, Int.negSucc 16568681354418, Int.ofNat 7154824046932, Int.ofNat 5468773382676, Int.negSucc 12602153493644,
    Int.ofNat 12821936332080, Int.negSucc 7228357915863, Int.negSucc 3779998631389, Int.ofNat 9374121929927, Int.negSucc 4342292105216, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 17185546249664, Int.ofNat 34161248007463, Int.negSucc 31862438720058, Int.ofNat 29139404103170, Int.negSucc 24206726384670, Int.ofNat 18875959725358, Int.negSucc 11197565458939, Int.ofNat 3294496894719,
    Int.ofNat 6904824447453, Int.negSucc 16834589541777, Int.ofNat 28537737761501, Int.negSucc 38994584607612, Int.ofNat 49975062773684, Int.negSucc 58248550062061, Int.ofNat 65051319160034, Int.negSucc 67571310359019,
    Int.ofNat 66376158774027, Int.negSucc 60082764653914, Int.ofNat 48721312171071, Int.negSucc 33378288930080, Int.ofNat 13940868400088, Int.ofNat 5763183481593, Int.negSucc 25602325266251, Int.ofNat 40418303718143,
    Int.negSucc 49898006651610, Int.ofNat 50699591988879, Int.negSucc 43022179694449, Int.ofNat 28370675057718, Int.negSucc 8209626770709, Int.negSucc 11449955314482, Int.ofNat 28218508175626, Int.negSucc 36684696647316,
    Int.ofNat 35485916978239, Int.negSucc 25588640556356, Int.ofNat 8786642556403, Int.ofNat 8419281265072, Int.negSucc 21684808755114, Int.ofNat 27082008448631, Int.negSucc 22324504529977, Int.ofNat 10816568543889,
    Int.ofNat 3324799375871, Int.negSucc 15372033148730, Int.ofNat 19032043803135, Int.negSucc 14635531566245, Int.ofNat 4951227691494, Int.ofNat 7550025805653, Int.negSucc 13837909826685, Int.ofNat 11810497361953,
    Int.negSucc 5790539658587, Int.negSucc 3959183072153, Int.ofNat 9193850354352, Int.negSucc 4342292105216, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19210821298555, Int.ofNat 39255192560612, Int.negSucc 40184301066237, Int.ofNat 42670469050313, Int.negSucc 45144564282573, Int.ofNat 48817536687695, Int.negSucc 52230141221179, Int.ofNat 56169103338542,
    Int.negSucc 59420164294111, Int.ofNat 62164399411260, Int.negSucc 63628332857646, Int.ofNat 63266600055851, Int.negSucc 61017108349297, Int.ofNat 55656118224898, Int.negSucc 48134771375735, Int.ofNat 36872616304138,
    Int.negSucc 24015753116330, Int.ofNat 8224841871879, Int.ofNat 7370267645032, Int.negSucc 23213530339859, Int.ofNat 36072382681934, Int.negSucc 45247232246307, Int.ofNat 48916771616051, Int.negSucc 45853162492999,
    Int.ofNat 37064555496026, Int.negSucc 22186756659183, Int.ofNat 5026038190572, Int.ofNat 12809890154469, Int.negSucc 27099813431509, Int.ofNat 35000379457517, Int.negSucc 35391879633332, Int.ofNat 27096065287443,
    Int.negSucc 13312940996127, Int.negSucc 2990432753940, Int.ofNat 17562647840085, Int.negSucc 25310577204547, Int.ofNat 25520489353724, Int.negSucc 17430419965112, Int.ofNat 3920668350447, Int.ofNat 8661385731633,
    Int.negSucc 17915571296999, Int.ofNat 18873032267624, Int.negSucc 11382350459547, Int.ofNat 1374504317113, Int.ofNat 9650613721461, Int.negSucc 14557068196297, Int.ofNat 10284958620233, Int.negSucc 3698680116174,
    Int.negSucc 4261884138203, Int.ofNat 8673443730520, Int.negSucc 4178432025774, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 29493633083175, Int.negSucc 59259650856273, Int.ofNat 58642388257004, Int.negSucc 58491912718760, Int.ofNat 57241919810649, Int.negSucc 56231155823873, Int.ofNat 53741273290202, Int.negSucc 51144249228904,
    Int.ofNat 46623660929215, Int.negSucc 41616026638149, Int.ofNat 34379401177833, Int.negSucc 26413230158298, Int.ofNat 16362101353641, Int.negSucc 5728253169844, Int.negSucc 6057652397129, Int.ofNat 17649220824211,
    Int.negSucc 28519594032829, Int.ofNat 37767770660923, Int.negSucc 43847228230161, Int.ofNat 46685505646539, Int.negSucc 44448441651999, Int.ofNat 38179974601032, Int.negSucc 27062066315098, Int.ofNat 13106675267652,
    Int.ofNat 2365306231398, Int.negSucc 17222064698684, Int.ofNat 28317138810305, Int.negSucc 34691181830070, Int.ofNat 33793799410058, Int.negSucc 26604421131608, Int.ofNat 14254219808496, Int.ofNat 1063166184033,
    Int.negSucc 14344845402802, Int.ofNat 23999426362410, Int.negSucc 26006523793072, Int.ofNat 20469726985725, Int.negSucc 10083466152612, Int.negSucc 3858275691196, Int.ofNat 14066698152325, Int.negSucc 18858321233410,
    Int.ofNat 16855231036059, Int.negSucc 6926650114951, Int.negSucc 3049431943936, Int.ofNat 11288819633603, Int.negSucc 14239075563295, Int.ofNat 8297143130873, Int.negSucc 1327158343065, Int.negSucc 4593389152878,
    Int.ofNat 7870347088805, Int.negSucc 3868918542384, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10521346672195, Int.ofNat 20631785455884, Int.negSucc 19455371353377, Int.ofNat 17462037015913, Int.negSucc 14624346201607, Int.ofNat 11010554266872, Int.negSucc 6447981866453, Int.ofNat 1261807982357,
    Int.ofNat 4895338193484, Int.negSucc 11301159097031, Int.ofNat 18466768133546, Int.negSucc 25181962717452, Int.ofNat 32065288098746, Int.negSucc 37472089662918, Int.ofNat 42035485458481, Int.negSucc 43990373584381,
    Int.ofNat 43884352582571, Int.negSucc 40462937343176, Int.ofNat 34123472601880, Int.negSucc 24922242170345, Int.ofNat 13107448859065, Int.negSucc 539409951421, Int.negSucc 12626781293154, Int.ofNat 23237190442256,
    Int.negSucc 31175109428229, Int.ofNat 33869201711255, Int.negSucc 31255974313077, Int.ofNat 23763211353975, Int.negSucc 11503917798759, Int.negSucc 1383665317805, Int.ofNat 14409777534821, Int.negSucc 22721661209658,
    Int.ofNat 25391998054883, Int.negSucc 22073179210745, Int.ofNat 11956654712409, Int.negSucc 743573987838, Int.negSucc 10971514661658, Int.ofNat 17815765777230, Int.negSucc 17395185841119, Int.ofNat 12522431262957,
    Int.negSucc 1807815287080, Int.negSucc 7342865315785, Int.ofNat 12037539217166, Int.negSucc 12677606274639, Int.ofNat 5979010740838, Int.ofNat 937232467978, Int.negSucc 4847405365041, Int.ofNat 6868666550230,
    Int.negSucc 3446854701396, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r1_e0_M : List (List Int) := bx_HH_3_r1_e0_p0 ++ bx_HH_3_r1_e0_p1 ++ bx_HH_3_r1_e0_p2 ++ bx_HH_3_r1_e0_p3 ++ bx_HH_3_r1_e0_p4 ++ bx_HH_3_r1_e0_p5 ++ bx_HH_3_r1_e0_p6
private def bx_HH_3_r1_e0 : List (List Int) × Nat := (bx_HH_3_r1_e0_M, 7460137369661935)
private def bx_HH_3_r1 : List (List (List Int) × Nat) := [bx_HH_3_r1_e0]

private def bx_HH_3_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 19082188238464822526, Int.negSucc 35080743276765179752, Int.ofNat 26823284181612908014, Int.negSucc 15960735123232521923, Int.ofNat 5600890479802954266, Int.ofNat 1781390336852600075, Int.negSucc 5130388195865578504, Int.ofNat 4916774506009606856,
    Int.negSucc 2622454220058246768, Int.negSucc 62933758537578170, Int.ofNat 1927867043759349370, Int.negSucc 2539866535776783979, Int.ofNat 2134620802296581725, Int.negSucc 1264437285181951925, Int.ofNat 440333979358145987, Int.ofNat 68369322561971103,
    Int.negSucc 243999607372186742, Int.ofNat 211528136959446583, Int.negSucc 113254457735739387, Int.ofNat 35812684555240905, Int.negSucc 1399216040455159, Int.negSucc 4185126997638954, Int.ofNat 788421595929766, Int.ofNat 1188827959815472,
    Int.negSucc 636705605966180, Int.negSucc 291445425880743, Int.ofNat 412516352604364, Int.negSucc 52413126708244, Int.negSucc 154212028621120, Int.ofNat 68342140319313, Int.ofNat 68175782436640, Int.negSucc 74824873472340,
    Int.negSucc 8882779877963, Int.ofNat 61782589415626, Int.negSucc 41163373899537, Int.negSucc 2255342659322, Int.ofNat 18315190794224, Int.negSucc 7498550018486, Int.negSucc 859445943687, Int.negSucc 8796544587371,
    Int.ofNat 19248157429542, Int.negSucc 10970368534009, Int.negSucc 12280751763450, Int.ofNat 29562162123989, Int.negSucc 21717724466243, Int.negSucc 6274607535578, Int.ofNat 28112819531888, Int.negSucc 24880847529475,
    Int.ofNat 912484469159, Int.ofNat 22399147317725, Int.negSucc 23836611083395, Int.ofNat 3393415442766, Int.ofNat 16749487523399, Int.negSucc 18588496637606, Int.ofNat 4185951620787, Int.ofNat 11767738815576,
    Int.negSucc 14818222607612, Int.ofNat 3207766651020, Int.ofNat 9707994698748, Int.negSucc 10590328415129, Int.ofNat 521544209326, Int.ofNat 7684198929236, Int.negSucc 5833267000755, Int.negSucc 1007515159431,
    Int.ofNat 4210825390272, Int.negSucc 2711568340968, Int.negSucc 169128760337, Int.ofNat 2117040255857, Int.negSucc 2046656284607, Int.ofNat 392441756396, Int.ofNat 340739925139, Int.negSucc 680024043175,
    Int.ofNat 784906246004, Int.negSucc 306871101322, Int.ofNat 297392640336, Int.negSucc 52983084978, Int.ofNat 56726678558, Int.negSucc 3965272491, Int.ofNat 6501469594, Int.negSucc 8306279
],
  [
    Int.negSucc 35080743276765179752, Int.ofNat 64325089787927237550, Int.negSucc 48720563764333637342, Int.ofNat 28267049980460784287, Int.negSucc 8898817843091864809, Int.negSucc 4690637733572855820, Int.ofNat 10551875546384416620, Int.negSucc 9666735954742861436,
    Int.ofNat 4935812099224763973, Int.ofNat 380942227100672459, Int.negSucc 3982616790202248051, Int.ofNat 5091236636386442867, Int.negSucc 4216963273552330932, Int.ofNat 2463704518376137608, Int.negSucc 832702843252159774, Int.negSucc 159914090117842068,
    Int.ofNat 492690436798742640, Int.negSucc 419286273162898739, Int.ofNat 221624319113859555, Int.negSucc 68656293173800095, Int.ofNat 1779258674135434, Int.ofNat 8430182897416652, Int.negSucc 1456182517969723, Int.negSucc 2408911774327485,
    Int.ofNat 1242527123670623, Int.ofNat 603897105579704, Int.negSucc 820146782873873, Int.ofNat 93575965018834, Int.ofNat 311428645294402, Int.negSucc 133425046644793, Int.negSucc 138547811631502, Int.ofNat 148798657300016,
    Int.ofNat 19271005830047, Int.negSucc 123233296587997, Int.ofNat 80918449534651, Int.ofNat 5355358985703, Int.negSucc 36179427517961, Int.ofNat 13894585069737, Int.ofNat 2185835794419, Int.ofNat 17786035839949,
    Int.negSucc 39211706507574, Int.ofNat 22287393078850, Int.ofNat 24693519108727, Int.negSucc 59533676610267, Int.ofNat 43902945698335, Int.ofNat 12683164940876, Int.negSucc 56606062186086, Int.ofNat 50240124545485,
    Int.negSucc 1921833082942, Int.negSucc 45522342464989, Int.ofNat 48133131029467, Int.negSucc 6754664431243, Int.negSucc 34267897084519, Int.ofNat 37890397787739, Int.negSucc 7710896984474, Int.negSucc 24424321451162,
    Int.ofNat 29612303794851, Int.negSucc 5677610916768, Int.negSucc 20142237026369, Int.ofNat 20318507557644, Int.negSucc 243120781166, Int.negSucc 14338944366115, Int.ofNat 11337366942877, Int.ofNat 924484296082,
    Int.negSucc 8833495908808, Int.ofNat 6135546868147, Int.ofNat 1141095423070, Int.negSucc 4389080669870, Int.ofNat 3228915173508, Int.negSucc 1556494984076, Int.negSucc 921933520674, Int.ofNat 1649574772524,
    Int.negSucc 1063591569373, Int.ofNat 1071713180607, Int.negSucc 279978601436, Int.ofNat 277146408029, Int.negSucc 32315203636, Int.ofNat 40379783722, Int.negSucc 1283155220, Int.ofNat 3684385771
],
  [
    Int.ofNat 26823284181612908014, Int.negSucc 48720563764333637342, Int.ofNat 35617548459492589396, Int.negSucc 18647554939384453003, Int.ofNat 2962359031097498506, Int.ofNat 7452919351600456437, Int.negSucc 11090126095259491279, Int.ofNat 9031254233853549048,
    Int.negSucc 3988948667386051800, Int.negSucc 1116804060344824343, Int.ofNat 4326763528447275782, Int.negSucc 5101037297312666403, Int.ofNat 4050280594758971346, Int.negSucc 2268546844956198376, Int.ofNat 693266629538150569, Int.ofNat 225098197127335700,
    Int.negSucc 504209976184689527, Int.ofNat 407111208172723573, Int.negSucc 207029472138751072, Int.ofNat 60054576455759488, Int.ofNat 1055891722650518, Int.negSucc 8524322623473392, Int.ofNat 1084157070416617, Int.ofNat 2494991121441395,
    Int.negSucc 1147877508602895, Int.negSucc 665397808023267, Int.ofNat 805404969033310, Int.negSucc 62916052373219, Int.negSucc 316531236230227, Int.ofNat 121167851089457, Int.ofNat 145759021671441, Int.negSucc 144558817349147,
    Int.negSucc 26266558314927, Int.ofNat 125433283185938, Int.negSucc 78544728517495, Int.negSucc 7856338948719, Int.ofNat 36867582313005, Int.negSucc 13960201028530, Int.negSucc 1616485288159, Int.negSucc 18654564618383,
    Int.ofNat 38608848790057, Int.negSucc 20382073028597, Int.negSucc 26509624233783, Int.ofNat 59571055098900, Int.negSucc 41794157079051, Int.negSucc 14782748579699, Int.ofNat 57042094707355, Int.negSucc 48598200822713,
    Int.negSucc 170082457732, Int.ofNat 45819824515296, Int.negSucc 46897868606116, Int.ofNat 5171124451925, Int.ofNat 34357533935626, Int.negSucc 36675917801626, Int.ofNat 7217926959374, Int.ofNat 24214081281686,
    Int.negSucc 29301682527111, Int.ofNat 5542646620967, Int.ofNat 19864198336710, Int.negSucc 20843383673559, Int.ofNat 465464219923, Int.ofNat 15558241919522, Int.negSucc 11420349668249, Int.negSucc 2335202745080,
    Int.ofNat 8503073633234, Int.negSucc 5269681430676, Int.negSucc 497721574281, Int.ofNat 4265242000527, Int.negSucc 4051656897365, Int.ofNat 724726285341, Int.ofNat 727280846802, Int.negSucc 1362043270134,
    Int.ofNat 1561786636565, Int.negSucc 603007778426, Int.ofNat 584047891854, Int.negSucc 102663991318, Int.ofNat 110338006797, Int.negSucc 7527531367, Int.ofNat 12532485369, Int.ofNat 778760
],
  [
    Int.negSucc 15960735123232521923, Int.ofNat 28267049980460784287, Int.negSucc 18647554939384453003, Int.ofNat 6496923694864057027, Int.ofNat 4151419302400589910, Int.negSucc 10311631784115651735, Int.ofNat 11077987173802114157, Int.negSucc 7637828118207593014,
    Int.ofNat 2398797525675170625, Int.ofNat 2228878270619189700, Int.negSucc 4779463437595816463, Int.ofNat 5040967012079478424, Int.negSucc 3744881531492919594, Int.ofNat 1947240831419088258, Int.negSucc 476467837240226334, Int.negSucc 319577637547554081,
    Int.ofNat 515442063179416124, Int.negSucc 384323860922200098, Int.ofNat 183062471145307990, Int.negSucc 46752570662073612, Int.negSucc 5078631233787853, Int.ofNat 8432874835299138, Int.negSucc 454426722977470, Int.negSucc 2603001737720487,
    Int.ofNat 979161379548568, Int.ofNat 760159703790600, Int.negSucc 773802032439254, Int.ofNat 10469579443757, Int.ofNat 324577495541736, Int.negSucc 101542959892953, Int.negSucc 156262922860742, Int.ofNat 137700232784766,
    Int.ofNat 36145512113490, Int.negSucc 126401670539668, Int.ofNat 73077883526730, Int.ofNat 11950348176017, Int.negSucc 36518530966839, Int.ofNat 11814365199404, Int.ofNat 1938764026532, Int.ofNat 19848873484986,
    Int.negSucc 39298081928085, Int.ofNat 19110882199639, Int.ofNat 28500810924322, Int.negSucc 60244585114698, Int.ofNat 40523227349308, Int.ofNat 17075887242494, Int.negSucc 58076299240130, Int.ofNat 47805563815056,
    Int.ofNat 2012251306141, Int.negSucc 47429599042474, Int.ofNat 46507183026933, Int.negSucc 3568178057057, Int.negSucc 35877398709655, Int.ofNat 36866261675428, Int.negSucc 5455711833240, Int.negSucc 25752307250671,
    Int.ofNat 28945466842683, Int.negSucc 3952492289968, Int.negSucc 21052100139973, Int.ofNat 19660923350295, Int.ofNat 970266738602, Int.negSucc 14728643182120, Int.ofNat 10760159050470, Int.ofNat 1556973924700,
    Int.negSucc 8925198367733, Int.ofNat 5858599323300, Int.ofNat 1430032496743, Int.negSucc 4495168291454, Int.ofNat 3124782358356, Int.negSucc 1417975049463, Int.negSucc 981555507973, Int.ofNat 1673081977869,
    Int.negSucc 1042507250159, Int.ofNat 1044925817738, Int.negSucc 266455796379, Int.ofNat 264514144428, Int.negSucc 29811612585, Int.ofNat 37839380568, Int.negSucc 1090121627, Int.ofNat 3390308503
],
  [
    Int.ofNat 5600890479802954266, Int.negSucc 8898817843091864809, Int.ofNat 2962359031097498506, Int.ofNat 4151419302400589910, Int.negSucc 9644057578137283065, Int.ofNat 11608860074441370985, Int.negSucc 9753224262305461918, Int.ofNat 5311601527513430391,
    Int.negSucc 288933771576008282, Int.negSucc 3509557714768486706, Int.ofNat 5170390150885362399, Int.negSucc 4818878595648239984, Int.ofNat 3276849049593873804, Int.negSucc 1514297530897884547, Int.ofNat 207519814759584353, Int.ofNat 423480177211264192,
    Int.negSucc 516349893067435655, Int.ofNat 348455986049057431, Int.negSucc 150767590428729992, Int.ofNat 30348086606428566, Int.ofNat 9333708547256430, Int.negSucc 7863721979071909, Int.negSucc 420735189540603, Int.ofNat 2681980873944792,
    Int.negSucc 727482328414009, Int.negSucc 875753417461806, Int.ofNat 718902262377905, Int.ofNat 59126117402445, Int.negSucc 328532579730589, Int.ofNat 71425738840925, Int.ofNat 169683340939213, Int.negSucc 125938646222608,
    Int.negSucc 51026111751593, Int.ofNat 128790771496232, Int.negSucc 66337197454347, Int.negSucc 17250317333882, Int.ofNat 36856250398287, Int.negSucc 10842041975013, Int.negSucc 982182002455, Int.negSucc 21826629691815,
    Int.ofNat 38553499443656, Int.negSucc 15421178429640, Int.negSucc 32177871899093, Int.ofNat 60409828337853, Int.negSucc 36522306691061, Int.negSucc 21356050352328, Int.ofNat 59046204049044, Int.negSucc 44762761426142,
    Int.negSucc 6122280136328, Int.ofNat 48544004008406, Int.negSucc 44266183346990, Int.ofNat 324972585067, Int.ofNat 36690290074039, Int.negSucc 34953935525602, Int.ofNat 3739117574590, Int.ofNat 26090509209464,
    Int.negSucc 28133835297073, Int.ofNat 2911195727143, Int.ofNat 21085581904310, Int.negSucc 19723602306852, Int.negSucc 1254014106697, Int.ofNat 16039712033221, Int.negSucc 10632335937274, Int.negSucc 3272600717375,
    Int.ofNat 8704712323793, Int.negSucc 4791747698469, Int.negSucc 968347374952, Int.ofNat 4341126322689, Int.negSucc 3915898371983, Int.ofNat 546189856370, Int.ofNat 859754719402, Int.negSucc 1364618695860,
    Int.ofNat 1535613463226, Int.negSucc 571115252928, Int.ofNat 552409580774, Int.negSucc 93198223967, Int.ofNat 101390318750, Int.negSucc 6408512239, Int.ofNat 11207521059, Int.ofNat 45662390
],
  [
    Int.ofNat 1781390336852600075, Int.negSucc 4690637733572855820, Int.ofNat 7452919351600456437, Int.negSucc 10311631784115651735, Int.ofNat 11608860074441370985, Int.negSucc 10398965131450194818, Int.ofNat 6879814809183487094, Int.negSucc 2229662123505048079,
    Int.negSucc 2011782095465787923, Int.ofNat 4655244458379798892, Int.negSucc 5303191789947717774, Int.ofNat 4352406611609846207, Int.negSucc 2643354509909467782, Int.ofNat 1002831836085460734, Int.ofNat 77182936505244733, Int.negSucc 512609559634759417,
    Int.ofNat 496686015388864433, Int.negSucc 298304495595445824, Int.ofNat 112371826824723798, Int.negSucc 13047034035550155, Int.negSucc 12720992950887948, Int.ofNat 6574885552099703, Int.ofNat 1462973795752839, Int.negSucc 2656349066220209,
    Int.ofNat 386205664314135, Int.ofNat 991581238317307, Int.negSucc 629974411690907, Int.negSucc 144705952720464, Int.ofNat 326334584318662, Int.negSucc 32823522559188, Int.negSucc 182578174202547, Int.ofNat 109221593727888,
    Int.ofNat 67986689328345, Int.negSucc 128257559715759, Int.ofNat 55896578958481, Int.ofNat 23743885073461, Int.negSucc 35806500371409, Int.ofNat 7723723858783, Int.ofNat 782491635289, Int.ofNat 23903815171767,
    Int.negSucc 38657536801868, Int.ofNat 12210260605224, Int.ofNat 35722811568845, Int.negSucc 60648718583719, Int.ofNat 33089965650200, Int.ofNat 25570865974948, Int.negSucc 60111665420462, Int.ofNat 42259309841832,
    Int.ofNat 9787815092354, Int.negSucc 50543387059671, Int.ofNat 42649660513065, Int.ofNat 2781349270081, Int.negSucc 38591160872015, Int.ofNat 34379380732073, Int.negSucc 933901112124, Int.negSucc 28070340186792,
    Int.ofNat 27289801593946, Int.negSucc 498498100397, Int.negSucc 22613120694042, Int.ofNat 18146374468193, Int.ofNat 3354487694607, Int.negSucc 15343615105437, Int.ofNat 9514203389141, Int.ofNat 2784723020641,
    Int.negSucc 9020145054052, Int.ofNat 5263334111070, Int.ofNat 1983540013177, Int.negSucc 4671141485307, Int.ofNat 2901550801514, Int.negSucc 1141125594889, Int.negSucc 1090744568100, Int.ofNat 1711158526817,
    Int.negSucc 998423725551, Int.ofNat 991051632398, Int.negSucc 240622443463, Int.ofNat 240459783787, Int.negSucc 25243733020, Int.ofNat 33154559908, Int.negSucc 759138313, Int.ofNat 2863181651
],
  [
    Int.negSucc 5130388195865578504, Int.ofNat 10551875546384416620, Int.negSucc 11090126095259491279, Int.ofNat 11077987173802114157, Int.negSucc 9753224262305461918, Int.ofNat 6879814809183487094, Int.negSucc 2945471755684506303, Int.negSucc 1039539118664623192,
    Int.ofNat 4014132842102021075, Int.negSucc 5338118656147336623, Int.ofNat 5018971227500386057, Int.negSucc 3609861650176308170, Int.ofNat 1881192893125379857, Int.negSucc 467936974584533580, Int.negSucc 333709255140494272, Int.ofNat 563314536839137426,
    Int.negSucc 449379560555150158, Int.ofNat 235422401177251362, Int.negSucc 71529406662092306, Int.negSucc 2571076492416630, Int.ofNat 14239188444168895, Int.negSucc 4486587039395531, Int.negSucc 2518743057340583, Int.ofNat 2447900845371160,
    Int.ofNat 32503151697973, Int.negSucc 1078989432662814, Int.ofNat 500385494870641, Int.ofNat 236220375922736, Int.negSucc 308553574344647, Int.negSucc 16317840214455, Int.ofNat 193357526987059, Int.negSucc 85524958556335,
    Int.negSucc 88132229477163, Int.ofNat 126958936591707, Int.negSucc 43984043808873, Int.negSucc 30350757238153, Int.ofNat 34631228007359, Int.negSucc 5897583595729, Int.ofNat 1146777380831, Int.negSucc 26883043594015,
    Int.ofNat 37091805122838, Int.negSucc 6350404238090, Int.negSucc 40851559897777, Int.ofNat 60103683463592, Int.negSucc 26724626627576, Int.negSucc 31711787137958, Int.ofNat 60860165338923, Int.negSucc 37326646477970,
    Int.negSucc 15789227730235, Int.ofNat 51897253541132, Int.negSucc 38933709714015, Int.negSucc 7639813825234, Int.ofNat 39728562329999, Int.negSucc 31401363850141, Int.negSucc 2043263991970, Int.ofNat 28656300364561,
    Int.negSucc 25672063682216, Int.negSucc 1466253596364, Int.ofNat 22692898505050, Int.negSucc 17522957528153, Int.negSucc 4044846571166, Int.ofNat 16544606762281, Int.negSucc 9170373185171, Int.negSucc 4743580752550,
    Int.ofNat 8898353815233, Int.negSucc 3945310385605, Int.negSucc 1720959162556, Int.ofNat 4409634590475, Int.negSucc 3656338380040, Int.ofNat 256893090456, Int.ofNat 1063489299524, Int.negSucc 1358117228075,
    Int.ofNat 1485606040003, Int.negSucc 519211055525, Int.ofNat 501693915327, Int.negSucc 78839643271, Int.ofNat 87751817179, Int.negSucc 4818603491, Int.ofNat 9265766043, Int.ofNat 99502405
],
  [
    Int.ofNat 4916774506009606856, Int.negSucc 9666735954742861436, Int.ofNat 9031254233853549048, Int.negSucc 7637828118207593014, Int.ofNat 5311601527513430391, Int.negSucc 2229662123505048079, Int.negSucc 1039539118664623192, Int.ofNat 3735713246026261102,
    Int.negSucc 5235716748577822996, Int.ofNat 5325136715312042214, Int.negSucc 4266237586365100702, Int.ofNat 2640891156496206462, Int.negSucc 1072392172113580487, Int.negSucc 19430693883404248, Int.ofNat 519147869972532308, Int.negSucc 558877681800621771,
    Int.ofNat 373726464515657160, Int.negSucc 164945617750837170, Int.ofNat 33040667601501134, Int.ofNat 14037785471690224, Int.negSucc 13295646114981618, Int.ofNat 1786905123096994, Int.ofNat 3354197764325573, Int.negSucc 1990806576905803,
    Int.negSucc 495516905194358, Int.ofNat 1103873000678747, Int.negSucc 326464455863472, Int.negSucc 324470190323861, Int.ofNat 272219252289264, Int.ofNat 71020153578406, Int.negSucc 196419597870923, Int.ofNat 54739705379974,
    Int.ofNat 107827419668604, Int.negSucc 120230616866979, Int.ofNat 28136044753211, Int.ofNat 37220788813387, Int.negSucc 31730971431006, Int.ofNat 2293812946373, Int.negSucc 2531002048650, Int.ofNat 29433819439768,
    Int.negSucc 35577640898479, Int.ofNat 803914504646, Int.ofNat 45216252669085, Int.negSucc 58677518592528, Int.ofNat 20569674204534, Int.ofNat 37248838237148, Int.negSucc 60844038377854, Int.ofNat 32474280939387,
    Int.ofNat 20940802594741, Int.negSucc 53377405261767, Int.ofNat 35505212429101, Int.ofNat 12035734216436, Int.negSucc 41332878182581, Int.ofNat 29650494733359, Int.ofNat 5739172689509, Int.negSucc 30648027425728,
    Int.ofNat 24062385098132, Int.ofNat 4592550550894, Int.negSucc 24274159031813, Int.ofNat 15427281748578, Int.ofNat 6761244123650, Int.negSucc 15847765264191, Int.ofNat 7454056210286, Int.ofNat 4505554163537,
    Int.negSucc 8945307207151, Int.ofNat 4283089836197, Int.ofNat 2743080465548, Int.negSucc 4844459027171, Int.ofNat 2535132433865, Int.negSucc 730705796666, Int.negSucc 1229174023975, Int.ofNat 1746830364041,
    Int.negSucc 928514877839, Int.ofNat 910182142699, Int.negSucc 204916653280, Int.ofNat 207344415935, Int.negSucc 19399966722, Int.ofNat 27038763716, Int.negSucc 380822474, Int.ofNat 2207142861
]
]

private def bx_HH_3_r2_e0_p1 : List (List Int) := [
  [
    Int.negSucc 2622454220058246768, Int.ofNat 4935812099224763973, Int.negSucc 3988948667386051800, Int.ofNat 2398797525675170625, Int.negSucc 288933771576008282, Int.negSucc 2011782095465787923, Int.ofNat 4014132842102021075, Int.negSucc 5235716748577822996,
    Int.ofNat 5404878377727079548, Int.negSucc 4584079307759663728, Int.ofNat 3139999336329301031, Int.negSucc 1577414568379886214, Int.ofNat 329338480403940276, Int.ofNat 389046125000296386, Int.negSucc 603432749099103033, Int.ofNat 495451214292595690,
    Int.negSucc 277034282533369395, Int.ofNat 95140014212598881, Int.negSucc 1924749853331652, Int.negSucc 19642349966910276, Int.ofNat 9951380322161264, Int.ofNat 1063360920373532, Int.negSucc 3720742234614201, Int.ofNat 1276248554647703,
    Int.ofNat 935118028493467, Int.negSucc 1031654746850166, Int.ofNat 115831558831477, Int.ofNat 391434670629001, Int.negSucc 209680988369080, Int.negSucc 129437562666914, Int.ofNat 189558755740758, Int.negSucc 16824019111926,
    Int.negSucc 126406987468684, Int.ofNat 110054705549048, Int.negSucc 11567577933503, Int.negSucc 42324160474996, Int.ofNat 27839871588773, Int.negSucc 373265063932, Int.ofNat 6146252261194, Int.negSucc 32814491592702,
    Int.ofNat 32081571759191, Int.ofNat 7443675151493, Int.negSucc 50765132080639, Int.ofNat 56091449760060, Int.negSucc 11463615313764, Int.negSucc 44376142428552, Int.ofNat 60133602271872, Int.negSucc 25145925482052,
    Int.negSucc 28309265301236, Int.ofNat 53977883517469, Int.negSucc 29775870187067, Int.negSucc 18186218418995, Int.ofNat 42099780091893, Int.negSucc 25184300527412, Int.negSucc 9859739086667, Int.ofNat 30988345580204,
    Int.negSucc 21266991435139, Int.negSucc 7402320419339, Int.ofNat 24000538477184, Int.negSucc 13840791052081, Int.negSucc 7693602055989, Int.ofNat 16624109788616, Int.negSucc 6872417765911, Int.negSucc 6565732243376,
    Int.ofNat 8874021779430, Int.negSucc 2686560943930, Int.negSucc 2689032526853, Int.ofNat 4387908676717, Int.negSucc 3232863782783, Int.negSucc 124993071932, Int.ofNat 1311242915595, Int.negSucc 1328474777048,
    Int.ofNat 1404265240706, Int.negSucc 449824924403, Int.ofNat 435209265498, Int.negSucc 61524752525, Int.ofNat 71144717633, Int.negSucc 3089590378, Int.ofNat 7037287248, Int.ofNat 140928870
],
  [
    Int.negSucc 62933758537578170, Int.ofNat 380942227100672459, Int.negSucc 1116804060344824343, Int.ofNat 2228878270619189700, Int.negSucc 3509557714768486706, Int.ofNat 4655244458379798892, Int.negSucc 5338118656147336623, Int.ofNat 5325136715312042214,
    Int.negSucc 4584079307759663728, Int.ofNat 3311910900736239088, Int.negSucc 1860905794861278692, Int.ofNat 596774170368671368, Int.ofNat 238581623473207913, Int.negSucc 593443758192969362, Int.ofNat 579950778139560481, Int.negSucc 384798499632230497,
    Int.ofNat 173570864475658755, Int.negSucc 35482308254348821, Int.negSucc 17973716478280713, Int.ofNat 19038261335055663, Int.negSucc 5013361760068095, Int.negSucc 3421522517579373, Int.ofNat 3431611449516180, Int.negSucc 371376920172701,
    Int.negSucc 1264818005693648, Int.ofNat 841701330386910, Int.ofNat 111409211053194, Int.negSucc 420918352457360, Int.ofNat 123398614204716, Int.ofNat 181155255401810, Int.negSucc 166389319589593, Int.negSucc 26799841254720,
    Int.ofNat 139547100833847, Int.negSucc 92390760009966, Int.negSucc 7717806075975, Int.ofNat 46228205847051, Int.negSucc 22408550228547, Int.negSucc 2396699340670, Int.negSucc 9360733949443, Int.ofNat 34753884977819,
    Int.negSucc 27526007549640, Int.negSucc 15361296000686, Int.ofNat 54482495451669, Int.negSucc 51365608496365, Int.ofNat 2302839261150, Int.ofNat 49977232474594, Int.negSucc 57499652821941, Int.ofNat 17420175820559,
    Int.ofNat 34128104094662, Int.negSucc 53616850957412, Int.ofNat 23958956119267, Int.ofNat 23310346024900, Int.negSucc 42409506199260, Int.ofNat 21807548442256, Int.ofNat 14061046186934, Int.negSucc 32307264130960,
    Int.ofNat 18578004241054, Int.ofNat 10945888082448, Int.negSucc 25162223946674, Int.ofNat 11129771167808, Int.ofNat 10823230902410, Int.negSucc 15740068963853, Int.ofNat 4461818528739, Int.ofNat 6505102042310,
    Int.negSucc 8460410794720, Int.ofNat 2859944690808, Int.ofNat 3600591934718, Int.negSucc 4909394102506, Int.ofNat 2004202816377, Int.negSucc 203852846130, Int.negSucc 1366714790273, Int.ofNat 1757311752785,
    Int.negSucc 830887116434, Int.ofNat 803984227608, Int.negSucc 162938256320, Int.ofNat 168510864163, Int.negSucc 13248897022, Int.ofNat 20378251468, Int.negSucc 49487167, Int.ofNat 1539575159
],
  [
    Int.ofNat 1927867043759349370, Int.negSucc 3982616790202248051, Int.ofNat 4326763528447275782, Int.negSucc 4779463437595816463, Int.ofNat 5170390150885362399, Int.negSucc 5303191789947717774, Int.ofNat 5018971227500386057, Int.negSucc 4266237586365100702,
    Int.ofNat 3139999336329301031, Int.negSucc 1860905794861278692, Int.ofNat 696376278998490083, Int.ofNat 140347864802875553, Int.negSucc 563324966017290271, Int.ofNat 625378616692386625, Int.negSucc 469303654310056620, Int.ofNat 251623266094254654,
    Int.negSucc 80543924883310952, Int.negSucc 6265940410074955, Int.ofNat 25335534941370589, Int.negSucc 13503234574072720, Int.negSucc 155522411524501, Int.ofNat 4682635153052508, Int.negSucc 2472955399311472, Int.negSucc 561484710434403,
    Int.ofNat 1390022372453321, Int.negSucc 536212948821303, Int.negSucc 321229100614616, Int.ofNat 395431138346175, Int.negSucc 16157328700060, Int.negSucc 219371749016872, Int.ofNat 127172226743799, Int.ofNat 71996231978749,
    Int.negSucc 144854433368597, Int.ofNat 69891549119096, Int.ofNat 25125677734530, Int.negSucc 46101780399943, Int.ofNat 15683645291843, Int.ofNat 2800528085038, Int.ofNat 14945074862941, Int.negSucc 37006477808132,
    Int.ofNat 20805656039028, Int.ofNat 25445541663976, Int.negSucc 58480341901142, Int.ofNat 45170126371347, Int.ofNat 9265602157568, Int.negSucc 56336640845170, Int.ofNat 53763743361300, Int.negSucc 7600184795893,
    Int.negSucc 41628707822106, Int.ofNat 52110080828111, Int.negSucc 15928974730250, Int.negSucc 29898300004617, Int.ofNat 41839680510281, Int.negSucc 15594961442964, Int.negSucc 18878874515536, Int.ofNat 31727484170879,
    Int.negSucc 14315591972269, Int.negSucc 14308672238455, Int.ofNat 24029072059396, Int.negSucc 8351484380187, Int.negSucc 11724078075739, Int.ofNat 15685540749878, Int.negSucc 3643280039210, Int.negSucc 8411765003870,
    Int.ofNat 8361421526875, Int.negSucc 1016575950623, Int.negSucc 3748487816850, Int.ofNat 4173468347388, Int.negSucc 2610071557674, Int.negSucc 564677977148, Int.ofNat 1563392649741, Int.negSucc 1260552959237,
    Int.ofNat 1285099300059, Int.negSucc 367475064937, Int.ofNat 357921964538, Int.negSucc 43562029409, Int.ofNat 53602697708, Int.negSucc 1546802213, Int.ofNat 4863593828, Int.ofNat 155162406
],
  [
    Int.negSucc 2539866535776783979, Int.ofNat 5091236636386442867, Int.negSucc 5101037297312666403, Int.ofNat 5040967012079478424, Int.negSucc 4818878595648239984, Int.ofNat 4352406611609846207, Int.negSucc 3609861650176308170, Int.ofNat 2640891156496206462,
    Int.negSucc 1577414568379886214, Int.ofNat 596774170368671368, Int.ofNat 140347864802875553, Int.negSucc 548408779645674408, Int.ofNat 642773916714467140, Int.negSucc 521119672264328092, Int.ofNat 312982670569466216, Int.negSucc 125625346681066718,
    Int.ofNat 12390110410452749, Int.ofNat 26799726936640321, Int.negSucc 21994435458279471, Int.ofNat 5621915359847720, Int.ofNat 4079573103494518, Int.negSucc 4525062035573169, Int.ofNat 1047920602476675, Int.ofNat 1308178632768513,
    Int.negSucc 1254288105021523, Int.ofNat 157200741159735, Int.ofNat 469733859963763, Int.negSucc 307928807303821, Int.negSucc 96173845567800, Int.ofNat 230579240037624, Int.negSucc 69266659257718, Int.negSucc 114550376774848,
    Int.ofNat 138889387440206, Int.negSucc 40881635433260, Int.negSucc 41833491228634, Int.ofNat 43530482291997, Int.negSucc 8824575649385, Int.negSucc 2596312970103, Int.negSucc 19836261816067, Int.ofNat 36256598099892,
    Int.negSucc 11913002681612, Int.negSucc 34699344278776, Int.ofNat 59178825143901, Int.negSucc 35610737785037, Int.negSucc 20766880560785, Int.ofNat 59865708297646, Int.negSucc 46904771072099, Int.negSucc 2876090388675,
    Int.ofNat 46567742766329, Int.negSucc 48372007469279, Int.ofNat 7557279952721, Int.ofNat 34637533326966, Int.negSucc 39658864168173, Int.ofNat 10351217305309, Int.ofNat 22824462041349, Int.negSucc 31477576395820,
    Int.ofNat 10357262025102, Int.ofNat 17673022123091, Int.negSucc 24135122591800, Int.ofNat 5069915212701, Int.ofNat 14829401757421, Int.negSucc 14415347974259, Int.ofNat 575156310392, Int.ofNat 8410610227403,
    Int.negSucc 7304912505150, Int.ofNat 996881714850, Int.ofNat 4386962282901, Int.negSucc 4739481228002, Int.ofNat 1307416592180, Int.ofNat 400997039002, Int.negSucc 1466125502000, Int.ofNat 1718115506351,
    Int.negSucc 706848520003, Int.ofNat 676973633701, Int.negSucc 119166224492, Int.ofNat 127934961919, Int.negSucc 7720577654, Int.ofNat 14048497717, Int.ofNat 168713425, Int.ofNat 959411879
],
  [
    Int.ofNat 2134620802296581725, Int.negSucc 4216963273552330932, Int.ofNat 4050280594758971346, Int.negSucc 3744881531492919594, Int.ofNat 3276849049593873804, Int.negSucc 2643354509909467782, Int.ofNat 1881192893125379857, Int.negSucc 1072392172113580487,
    Int.ofNat 329338480403940276, Int.ofNat 238581623473207913, Int.negSucc 563324966017290271, Int.ofNat 642773916714467140, Int.negSucc 538309950917722814, Int.ofNat 346324485338924305, Int.negSucc 158558112780351255, Int.ofNat 31188721977644778,
    Int.ofNat 24248313228862637, Int.negSucc 28514764207489922, Int.ofNat 12393538977775111, Int.ofNat 1592244066954327, Int.negSucc 5736359979005990, Int.ofNat 3094626700138399, Int.ofNat 443664934859368, Int.negSucc 1662541048803107,
    Int.ofNat 862490838799298, Int.ofNat 222356715772222, Int.negSucc 518014678810736, Int.ofNat 164876147203686, Int.ofNat 195399404184078, Int.negSucc 209165574899255, Int.ofNat 624700579226, Int.ofNat 145858055000594,
    Int.negSucc 119530803532426, Int.ofNat 9650589562816, Int.ofNat 52435480527996, Int.negSucc 35727549789322, Int.ofNat 1589346739534, Int.negSucc 473216451002, Int.ofNat 26191970172677, Int.negSucc 34771712411235,
    Int.ofNat 1292771884893, Int.ofNat 44518958885455, Int.negSucc 58719040200401, Int.ofNat 24718899330613, Int.ofNat 33134713678239, Int.negSucc 62725902970158, Int.ofNat 38760269762397, Int.ofNat 14276360996078,
    Int.negSucc 52054855486411, Int.ofNat 43352629992403, Int.ofNat 2333124244923, Int.negSucc 40082174226771, Int.ofNat 36702190582623, Int.negSucc 2626723927780, Int.negSucc 27399554713915, Int.ofNat 29234044167629,
    Int.negSucc 4661010120340, Int.negSucc 20965097339962, Int.ofNat 21638827645356, Int.negSucc 1086912043891, Int.negSucc 15296376326681, Int.ofNat 13115103046315, Int.ofNat 406486738503, Int.negSucc 9787650035156,
    Int.ofNat 7087186938780, Int.ofNat 962049013508, Int.negSucc 4704548307326, Int.ofNat 3667871293687, Int.negSucc 1778523602717, Int.negSucc 1006836861728, Int.ofNat 1770368408896, Int.negSucc 1142918497237,
    Int.ofNat 1126035958404, Int.negSucc 278920198490, Int.ofNat 276308107922, Int.negSucc 27216667873, Int.ofNat 37119130521, Int.negSucc 419760630, Int.ofNat 3017697107, Int.ofNat 139836684
],
  [
    Int.negSucc 1264437285181951925, Int.ofNat 2463704518376137608, Int.negSucc 2268546844956198376, Int.ofNat 1947240831419088258, Int.negSucc 1514297530897884547, Int.ofNat 1002831836085460734, Int.negSucc 467936974584533580, Int.negSucc 19430693883404248,
    Int.ofNat 389046125000296386, Int.negSucc 593443758192969362, Int.ofNat 625378616692386625, Int.negSucc 521119672264328092, Int.ofNat 346324485338924305, Int.negSucc 170579513983677422, Int.ofNat 42866301974083764, Int.ofNat 20619794126304395,
    Int.negSucc 32387504228398276, Int.ofNat 18431650994696185, Int.negSucc 1923096608649972, Int.negSucc 5828547139171923, Int.ofNat 4981002683404962, Int.negSucc 993619227650106, Int.negSucc 1546898169673237, Int.ofNat 1526696495693694,
    Int.negSucc 311839222733858, Int.negSucc 505441907293081, Int.ofNat 443204366778285, Int.ofNat 9144118471651, Int.negSucc 256477440754775, Int.ofNat 149982810959754, Int.ofNat 72742792702221, Int.negSucc 161062184818068,
    Int.ofNat 87811587901039, Int.ofNat 21651558770529, Int.negSucc 57849305117624, Int.ofNat 26097522135953, Int.ofNat 2926868796721, Int.ofNat 5382916251456, Int.negSucc 30667365803509, Int.ofNat 28595306319036,
    Int.ofNat 11874198707394, Int.negSucc 52263777084229, Int.ofNat 53521665271088, Int.negSucc 9977132051463, Int.negSucc 44615463006450, Int.ofNat 61365856586755, Int.negSucc 26817223950471, Int.negSucc 26062930877733,
    Int.ofNat 53836810015411, Int.negSucc 35052502228952, Int.negSucc 12467073059880, Int.ofNat 42724372465248, Int.negSucc 31015298714560, Int.negSucc 4162385403340, Int.ofNat 29904632729218, Int.negSucc 26516439393586,
    Int.negSucc 399696869381, Int.ofNat 23209830073764, Int.negSucc 20022394599510, Int.negSucc 2442329662967, Int.ofNat 17669804775463, Int.negSucc 11326260158156, Int.negSucc 3857634608601, Int.ofNat 9683124551265,
    Int.negSucc 5289343933525, Int.negSucc 1180054022892, Int.ofNat 4878929970206, Int.negSucc 4215417101803, Int.ofNat 482468094166, Int.ofNat 1018195649718, Int.negSucc 1489453782374, Int.ofNat 1609214247113,
    Int.negSucc 562848803545, Int.ofNat 537292343211, Int.negSucc 78349435743, Int.ofNat 89664725535, Int.negSucc 3489487037, Int.ofNat 8733988614, Int.ofNat 254805319, Int.ofNat 524439854
],
  [
    Int.ofNat 440333979358145987, Int.negSucc 832702843252159774, Int.ofNat 693266629538150569, Int.negSucc 476467837240226334, Int.ofNat 207519814759584353, Int.ofNat 77182936505244733, Int.negSucc 333709255140494272, Int.ofNat 519147869972532308,
    Int.negSucc 603432749099103033, Int.ofNat 579950778139560481, Int.negSucc 469303654310056620, Int.ofNat 312982670569466216, Int.negSucc 158558112780351255, Int.ofNat 42866301974083764, Int.ofNat 18984101893203290, Int.negSucc 34031243397839657,
    Int.ofNat 22470446934430966, Int.negSucc 5218452498270630, Int.negSucc 5127715230018522, Int.ofNat 6316101477307703, Int.negSucc 2593656836516809, Int.negSucc 946454780338581, Int.ofNat 1932942407744341, Int.negSucc 964464252706936,
    Int.negSucc 238250796151871, Int.ofNat 614979382318537, Int.negSucc 260721665928369, Int.negSucc 172007686052972, Int.ofNat 260788797124983, Int.negSucc 61584090935774, Int.negSucc 134161464257830, Int.ofNat 152177227180743,
    Int.negSucc 45303345199558, Int.negSucc 47730974353626, Int.ofNat 54135407697129, Int.negSucc 13153542335422, Int.negSucc 5890927607645, Int.negSucc 12276596175407, Int.ofNat 34133050985270, Int.negSucc 20591190907600,
    Int.negSucc 24986430221167, Int.ofNat 57724253161749, Int.negSucc 45630316737878, Int.negSucc 4950465032363, Int.ofNat 54213323957712, Int.negSucc 57584189465098, Int.ofNat 14052134174607, Int.ofNat 36584923582387,
    Int.negSucc 54489531060700, Int.ofNat 25761803870387, Int.ofNat 22555111665415, Int.negSucc 44810153315219, Int.ofNat 24980501115476, Int.ofNat 12315900765976, Int.negSucc 32781086230085, Int.ofNat 22071202626142,
    Int.ofNat 6882588148865, Int.negSucc 25440449453851, Int.ofNat 15889205635399, Int.ofNat 7218148835339, Int.negSucc 17221227933972, Int.ofNat 8527288095613, Int.ofNat 4811680306608, Int.negSucc 10083082118077,
    Int.ofNat 4880603790904, Int.ofNat 2995703794254, Int.negSucc 5302422853172, Int.ofNat 2814826452067, Int.negSucc 777979988456, Int.negSucc 1378358374699, Int.ofNat 1880129005555, Int.negSucc 973258430691,
    Int.ofNat 932494503532, Int.negSucc 192639489155, Int.ofNat 197670823736, Int.negSucc 14240943431, Int.ofNat 23275714995, Int.ofNat 212392624, Int.ofNat 1649438980, Int.ofNat 104434124
],
  [
    Int.ofNat 68369322561971103, Int.negSucc 159914090117842068, Int.ofNat 225098197127335700, Int.negSucc 319577637547554081, Int.ofNat 423480177211264192, Int.negSucc 512609559634759417, Int.ofNat 563314536839137426, Int.negSucc 558877681800621771,
    Int.ofNat 495451214292595690, Int.negSucc 384798499632230497, Int.ofNat 251623266094254654, Int.negSucc 125625346681066718, Int.ofNat 31188721977644778, Int.ofNat 20619794126304395, Int.negSucc 34031243397839657, Int.ofNat 23873716164783560,
    Int.negSucc 7176312191275378, Int.negSucc 4296247258379864, Int.ofNat 7048223150133176, Int.negSucc 3961346217644345, Int.negSucc 102786696947436, Int.ofNat 2024113601857328, Int.negSucc 1558358742998554, Int.ofNat 205100632452520,
    Int.ofNat 609502897697668, Int.negSucc 518025594367920, Int.ofNat 19442099193626, Int.ofNat 279556951165983, Int.negSucc 201265643196176, Int.negSucc 40682832466431, Int.ofNat 172498074489929, Int.negSucc 120932711694978,
    Int.ofNat 351749729752, Int.ofNat 63837696363063, Int.negSucc 43611538992481, Int.ofNat 2086988014043, Int.ofNat 3267903414504, Int.ofNat 20527124367694, Int.negSucc 33730637546949, Int.ofNat 7372928450058,
    Int.ofNat 39284604131666, Int.negSucc 59312909065545, Int.ofNat 32630092539718, Int.ofNat 22530099802915, Int.negSucc 61362557144138, Int.ofNat 48871264209788, Int.ofNat 1842940890067, Int.negSucc 46479597118037,
    Int.ofNat 50680066766077, Int.negSucc 13039747164347, Int.negSucc 32227221071850, Int.ofNat 43390165647618, Int.negSucc 15635207231161, Int.negSucc 19420163192734, Int.ofNat 32433785063335, Int.negSucc 16420231369853,
    Int.negSucc 12277609889380, Int.ofNat 25421981737123, Int.negSucc 12139284667636, Int.negSucc 10299042713327, Int.ofNat 17975270602860, Int.negSucc 6269527119334, Int.negSucc 8059976269757, Int.ofNat 9698440881109,
    Int.negSucc 2428359515203, Int.negSucc 3373321300077, Int.ofNat 4840562049136, Int.negSucc 3270011130072, Int.negSucc 380834664285, Int.ofNat 1557522112271, Int.negSucc 1408433793572, Int.ofNat 1422356739672,
    Int.negSucc 411061787135, Int.ofNat 396367253935, Int.negSucc 44598359525, Int.ofNat 57110971903, Int.negSucc 827030395, Int.ofNat 4801938429, Int.ofNat 235428153, Int.ofNat 244913272
]
]

private def bx_HH_3_r2_e0_p2 : List (List Int) := [
  [
    Int.negSucc 243999607372186742, Int.ofNat 492690436798742640, Int.negSucc 504209976184689527, Int.ofNat 515442063179416124, Int.negSucc 516349893067435655, Int.ofNat 496686015388864433, Int.negSucc 449379560555150158, Int.ofNat 373726464515657160,
    Int.negSucc 277034282533369395, Int.ofNat 173570864475658755, Int.negSucc 80543924883310952, Int.ofNat 12390110410452749, Int.ofNat 24248313228862637, Int.negSucc 32387504228398276, Int.ofNat 22470446934430966, Int.negSucc 7176312191275378,
    Int.negSucc 3938893774784744, Int.ofNat 7332608097089858, Int.negSucc 4848631029405590, Int.ofNat 670567387507219, Int.ofNat 1895438028109445, Int.negSucc 1986149098946522, Int.ofNat 692706292241064, Int.ofNat 449358556442773,
    Int.negSucc 690204687914647, Int.ofNat 260942903216112, Int.ofNat 199422110341189, Int.negSucc 294623098491751, Int.ofNat 89231770179046, Int.ofNat 131741969936349, Int.negSucc 174286403872103, Int.ofNat 68880618425819,
    Int.ofNat 41307783577648, Int.negSucc 67714287409187, Int.ofNat 26892448131385, Int.ofNat 6937647267571, Int.ofNat 1792462539709, Int.negSucc 27276004673294, Int.ofNat 28940605228309, Int.ofNat 7491594353405,
    Int.negSucc 49993619289518, Int.ofNat 55289675750060, Int.negSucc 16400670713428, Int.negSucc 37738598643011, Int.ofNat 63193266369147, Int.negSucc 36515690120362, Int.negSucc 17040537997509, Int.ofNat 52171240351326,
    Int.negSucc 44039577950171, Int.ofNat 382021879184, Int.ofNat 39484085509005, Int.negSucc 39930149244428, Int.ofNat 6862137026912, Int.ofNat 25920332547438, Int.negSucc 31947771834840, Int.ofNat 9877185820856,
    Int.ofNat 18090323802520, Int.negSucc 25404048079708, Int.ofNat 6651009656834, Int.ofNat 14874391700720, Int.negSucc 16213849035474, Int.ofNat 2125178208904, Int.ofNat 8674898371232, Int.negSucc 8742220986040,
    Int.ofNat 1816909529688, Int.ofNat 4673147232179, Int.negSucc 5278943269080, Int.ofNat 1645857038614, Int.ofNat 286917050296, Int.negSucc 1601749489761, Int.ofNat 1851164997141, Int.negSucc 762546034965,
    Int.ofNat 718746694004, Int.negSucc 117338784852, Int.ofNat 128902658459, Int.negSucc 5486677605, Int.ofNat 12951563652, Int.ofNat 419365069, Int.ofNat 773087988, Int.ofNat 64035933
],
  [
    Int.ofNat 211528136959446583, Int.negSucc 419286273162898739, Int.ofNat 407111208172723573, Int.negSucc 384323860922200098, Int.ofNat 348455986049057431, Int.negSucc 298304495595445824, Int.ofNat 235422401177251362, Int.negSucc 164945617750837170,
    Int.ofNat 95140014212598881, Int.negSucc 35482308254348821, Int.negSucc 6265940410074955, Int.ofNat 26799726936640321, Int.negSucc 28514764207489922, Int.ofNat 18431650994696185, Int.negSucc 5218452498270630, Int.negSucc 4296247258379864,
    Int.ofNat 7332608097089858, Int.negSucc 5152470556846542, Int.ofNat 1126409186059719, Int.ofNat 1717869830789368, Int.negSucc 2228159886110430, Int.ofNat 1107746565005228, Int.ofNat 212919551830024, Int.negSucc 756924397221017,
    Int.ofNat 483892462213226, Int.ofNat 51335556515815, Int.negSucc 322444671088136, Int.ofNat 214258971810638, Int.ofNat 42371538762738, Int.negSucc 186072169873962, Int.ofNat 138972020350980, Int.negSucc 9658292366073,
    Int.negSucc 67945703187751, Int.ofNat 56848442813359, Int.negSucc 8481216791653, Int.negSucc 9387291113579, Int.negSucc 11938164114768, Int.ofNat 32266861746548, Int.negSucc 19091648483075, Int.negSucc 25010343146999,
    Int.ofNat 58403836690328, Int.negSucc 46203465718778, Int.negSucc 2809250086213, Int.ofNat 52146448484804, Int.negSucc 60917863135902, Int.ofNat 20343689323866, Int.ofNat 32690568880219, Int.negSucc 55670759655114,
    Int.ofNat 33416993942030, Int.ofNat 14233285801914, Int.negSucc 45127115831406, Int.ofNat 33155828868922, Int.ofNat 4626479474028, Int.negSucc 31136362094396, Int.ofNat 27680260107311, Int.negSucc 1863694457166,
    Int.negSucc 22357962432398, Int.ofNat 22210946187457, Int.negSucc 1027990935104, Int.negSucc 16499682358699, Int.ofNat 14575480338375, Int.ofNat 258668921768, Int.negSucc 10864466384582, Int.ofNat 7956729429288,
    Int.ofNat 925482539351, Int.negSucc 5119992758236, Int.ofNat 4106673517363, Int.negSucc 1940850456788, Int.negSucc 1144977376845, Int.ofNat 1920246273858, Int.negSucc 1216615861047, Int.ofNat 1167163882627,
    Int.negSucc 267682398221, Int.ofNat 267086369432, Int.negSucc 20414120121, Int.ofNat 32374738344, Int.ofNat 416347009, Int.ofNat 2271346084, Int.ofNat 162540125, Int.ofNat 93929942
],
  [
    Int.negSucc 113254457735739387, Int.ofNat 221624319113859555, Int.negSucc 207029472138751072, Int.ofNat 183062471145307990, Int.negSucc 150767590428729992, Int.ofNat 112371826824723798, Int.negSucc 71529406662092306, Int.ofNat 33040667601501134,
    Int.negSucc 1924749853331652, Int.negSucc 17973716478280713, Int.ofNat 25335534941370589, Int.negSucc 21994435458279471, Int.ofNat 12393538977775111, Int.negSucc 1923096608649972, Int.negSucc 5127715230018522, Int.ofNat 7048223150133176,
    Int.negSucc 4848631029405590, Int.ofNat 1126409186059719, Int.ofNat 1640023781139437, Int.negSucc 2330889150750282, Int.ofNat 1376833252192926, Int.negSucc 10037172994725, Int.negSucc 748175814933761, Int.ofNat 649642881508619,
    Int.negSucc 117687220684390, Int.negSucc 287366347428814, Int.ofNat 305948958803190, Int.negSucc 64924003400460, Int.negSucc 153826422986604, Int.ofNat 188369838453594, Int.negSucc 74318539950966, Int.negSucc 44590391256710,
    Int.ofNat 76639486641722, Int.negSucc 37081067144531, Int.negSucc 6225418832084, Int.ofNat 5258558567772, Int.ofNat 21462479168103, Int.negSucc 30562740734408, Int.ofNat 3316592512774, Int.ofNat 41271677634120,
    Int.negSucc 59000696382524, Int.ofNat 29908639769542, Int.ofNat 23407627892783, Int.negSucc 60711771244050, Int.ofNat 50905836693330, Int.negSucc 1152504692049, Int.negSucc 45132834359307, Int.ofNat 52433989841768,
    Int.negSucc 19281895184140, Int.negSucc 26867975389150, Int.ofNat 45917750151788, Int.negSucc 23345617475950, Int.negSucc 14156463864941, Int.ofNat 33314941429811, Int.negSucc 22732302393490, Int.negSucc 5589173873235,
    Int.ofNat 25398696855352, Int.negSucc 19042477633146, Int.negSucc 4695209054970, Int.ofNat 19370307152401, Int.negSucc 11465649506008, Int.negSucc 4964643008969, Int.ofNat 10785656897487, Int.negSucc 5560806197042,
    Int.negSucc 1656594801372, Int.ofNat 5505151026428, Int.negSucc 4460073282343, Int.ofNat 313348602770, Int.ofNat 1252191232957, Int.negSucc 1619399551087, Int.ofNat 1668273559271, Int.negSucc 535336614289,
    Int.ofNat 506228392277, Int.negSucc 59755761184, Int.ofNat 74982418885, Int.negSucc 765105055, Int.ofNat 6217910120, Int.ofNat 363329782, Int.ofNat 298522932, Int.ofNat 31320109
],
  [
    Int.ofNat 35812684555240905, Int.negSucc 68656293173800095, Int.ofNat 60054576455759488, Int.negSucc 46752570662073612, Int.ofNat 30348086606428566, Int.negSucc 13047034035550155, Int.negSucc 2571076492416630, Int.ofNat 14037785471690224,
    Int.negSucc 19642349966910276, Int.ofNat 19038261335055663, Int.negSucc 13503234574072720, Int.ofNat 5621915359847720, Int.ofNat 1592244066954327, Int.negSucc 5828547139171923, Int.ofNat 6316101477307703, Int.negSucc 3961346217644345,
    Int.ofNat 670567387507219, Int.ofNat 1717869830789368, Int.negSucc 2330889150750282, Int.ofNat 1468531434945305, Int.negSucc 139393106130428, Int.negSucc 713689778246218, Int.ofNat 752657778241852, Int.negSucc 263498540851944,
    Int.negSucc 218864459489848, Int.ofNat 356353605746873, Int.negSucc 168446125222352, Int.negSucc 92257949382557, Int.ofNat 205203294240345, Int.negSucc 136722449369084, Int.negSucc 804117475203, Int.ofNat 77994755332907,
    Int.negSucc 63721708374650, Int.ofNat 11649403464010, Int.ofNat 13933879173683, Int.ofNat 4852199286516, Int.negSucc 29848813765859, Int.ofNat 23439133103415, Int.ofNat 14935181270438, Int.negSucc 53772168790983,
    Int.ofNat 53290469651268, Int.negSucc 10024201402789, Int.negSucc 41646569092039, Int.ofNat 63657326587358, Int.negSucc 36552708637357, Int.negSucc 18071779097188, Int.ofNat 53659197176061, Int.negSucc 45770399971008,
    Int.ofNat 3678756980435, Int.ofNat 38184175925316, Int.negSucc 43859066982654, Int.ofNat 11953165098312, Int.ofNat 24239749864484, Int.negSucc 34048911028620, Int.ofNat 14712221672961, Int.ofNat 13888268933364,
    Int.negSucc 26682238640941, Int.ofNat 12707607478934, Int.ofNat 10893218136272, Int.negSucc 18565240462405, Int.ofNat 7274995289964, Int.ofNat 6824628188374, Int.negSucc 11037546019828, Int.ofNat 4401800372471,
    Int.ofNat 4037783008452, Int.negSucc 5896340645274, Int.ofNat 2690727401820, Int.negSucc 406212228796, Int.negSucc 1656587182278, Int.ofNat 2028789489418, Int.negSucc 937856820157, Int.ofNat 872560882544,
    Int.negSucc 148787184945, Int.ofNat 160751745855, Int.negSucc 6065041603, Int.ofNat 15871256241, Int.ofNat 683607892, Int.ofNat 887593234, Int.ofNat 85922508, Int.ofNat 27762307
],
  [
    Int.negSucc 1399216040455159, Int.ofNat 1779258674135434, Int.ofNat 1055891722650518, Int.negSucc 5078631233787853, Int.ofNat 9333708547256430, Int.negSucc 12720992950887948, Int.ofNat 14239188444168895, Int.negSucc 13295646114981618,
    Int.ofNat 9951380322161264, Int.negSucc 5013361760068095, Int.negSucc 155522411524501, Int.ofNat 4079573103494518, Int.negSucc 5736359979005990, Int.ofNat 4981002683404962, Int.negSucc 2593656836516809, Int.negSucc 102786696947436,
    Int.ofNat 1895438028109445, Int.negSucc 2228159886110430, Int.ofNat 1376833252192926, Int.negSucc 139393106130428, Int.negSucc 696276900339021, Int.ofNat 797056484294480, Int.negSucc 359374291729615, Int.negSucc 152918967052351,
    Int.ofNat 373029062039673, Int.negSucc 249048413385517, Int.negSucc 21882562252932, Int.ofNat 198014476962178, Int.negSucc 183998762263176, Int.ofNat 53399465260649, Int.ofNat 61669023026961, Int.negSucc 83152785678952,
    Int.ofNat 37246933969565, Int.ofNat 7629725686327, Int.negSucc 10023856460683, Int.negSucc 18509189027979, Int.ofNat 31272249793688, Int.negSucc 7565554094147, Int.negSucc 35289058434424, Int.ofNat 59957587358114,
    Int.negSucc 38220411873132, Int.negSucc 14086573306624, Int.ofNat 56739747697850, Int.negSucc 58460995694307, Int.ofNat 15613722875003, Int.ofNat 36936966651393, Int.negSucc 56573569068058, Int.ofNat 32229131039281,
    Int.ofNat 13950124441487, Int.negSucc 45301009170756, Int.ofNat 35949966037526, Int.ofNat 2024529976905, Int.negSucc 30964914757474, Int.ofNat 29899412455492, Int.negSucc 5865516851310, Int.negSucc 19889078345311,
    Int.ofNat 24998115290457, Int.negSucc 6517325374075, Int.negSucc 14939762690926, Int.ofNat 18205116744268, Int.negSucc 3425524433261, Int.negSucc 10668549318577, Int.ofNat 10043177405517, Int.negSucc 1014278394862,
    Int.negSucc 4713855416016, Int.ofNat 5111396310644, Int.negSucc 2879581768509, Int.negSucc 919471950928, Int.ofNat 1932559360106, Int.negSucc 1421488291952, Int.ofNat 1354440080262, Int.negSucc 324177134443,
    Int.ofNat 318389870095, Int.negSucc 22608901958, Int.ofNat 37783374254, Int.ofNat 944552816, Int.ofNat 2471994368, Int.ofNat 215848973, Int.ofNat 89076937, Int.ofNat 11547763
],
  [
    Int.negSucc 4185126997638954, Int.ofNat 8430182897416652, Int.negSucc 8524322623473392, Int.ofNat 8432874835299138, Int.negSucc 7863721979071909, Int.ofNat 6574885552099703, Int.negSucc 4486587039395531, Int.ofNat 1786905123096994,
    Int.ofNat 1063360920373532, Int.negSucc 3421522517579373, Int.ofNat 4682635153052508, Int.negSucc 4525062035573169, Int.ofNat 3094626700138399, Int.negSucc 993619227650106, Int.negSucc 946454780338581, Int.ofNat 2024113601857328,
    Int.negSucc 1986149098946522, Int.ofNat 1107746565005228, Int.negSucc 10037172994725, Int.negSucc 713689778246218, Int.ofNat 797056484294480, Int.negSucc 392830150999165, Int.negSucc 110956268437085, Int.ofNat 373373940686567,
    Int.negSucc 298972331434154, Int.ofNat 40424306312788, Int.ofNat 175448405814337, Int.negSucc 212344023464219, Int.ofNat 101906857310681, Int.ofNat 32703609451700, Int.negSucc 91838951434937, Int.ofNat 62238568844264,
    Int.negSucc 6982638771350, Int.negSucc 16999560433109, Int.negSucc 1441953011202, Int.ofNat 28449974289015, Int.negSucc 23769016580397, Int.negSucc 12539952425294, Int.ofNat 50473676771628, Int.negSucc 55275426964679,
    Int.ofNat 16268389318899, Int.ofNat 36297827656226, Int.negSucc 62777246419507, Int.ofNat 44528942948824, Int.ofNat 6810001519779, Int.negSucc 50155019960771, Int.ofNat 51612312127317, Int.negSucc 15760317626520,
    Int.negSucc 28625468107080, Int.ofNat 47163703107373, Int.negSucc 24928851323589, Int.negSucc 14287964625217, Int.ofNat 34960858510094, Int.negSucc 24577440120634, Int.negSucc 3727960105113, Int.ofNat 25111407894006,
    Int.negSucc 21906612579785, Int.negSucc 1305683040849, Int.ofNat 19418198177080, Int.negSucc 14662108849638, Int.negSucc 2349560064317, Int.ofNat 11240596004367, Int.negSucc 7923265076695, Int.negSucc 282971951824,
    Int.ofNat 5952056353923, Int.negSucc 5331948753733, Int.ofNat 863191564980, Int.ofNat 1030247809595, Int.negSucc 1804239047284, Int.ofNat 1861218683666, Int.negSucc 624339346583, Int.ofNat 580715752919,
    Int.negSucc 65018231477, Int.ofNat 83873253844, Int.ofNat 300756984, Int.ofNat 6454888271, Int.ofNat 491843723, Int.ofNat 268653642, Int.ofNat 33537582, Int.ofNat 5624584
],
  [
    Int.ofNat 788421595929766, Int.negSucc 1456182517969723, Int.ofNat 1084157070416617, Int.negSucc 454426722977470, Int.negSucc 420735189540603, Int.ofNat 1462973795752839, Int.negSucc 2518743057340583, Int.ofNat 3354197764325573,
    Int.negSucc 3720742234614201, Int.ofNat 3431611449516180, Int.negSucc 2472955399311472, Int.ofNat 1047920602476675, Int.ofNat 443664934859368, Int.negSucc 1546898169673237, Int.ofNat 1932942407744341, Int.negSucc 1558358742998554,
    Int.ofNat 692706292241064, Int.ofNat 212919551830024, Int.negSucc 748175814933761, Int.ofNat 752657778241852, Int.negSucc 359374291729615, Int.negSucc 110956268437085, Int.ofNat 372002341243129, Int.negSucc 324585807180109,
    Int.ofNat 81698131962616, Int.ofNat 149465005903215, Int.negSucc 226041597842054, Int.ofNat 140815494792668, Int.negSucc 213037576236, Int.negSucc 86899223831006, Int.ofNat 82343494601756, Int.negSucc 25669477100393,
    Int.negSucc 14753088368711, Int.ofNat 11155616624603, Int.ofNat 18047914985334, Int.negSucc 31905427169495, Int.ofNat 7361459210341, Int.ofNat 34572190781326, Int.negSucc 58906031206190, Int.ofNat 41539355652798,
    Int.ofNat 9855546802843, Int.negSucc 54573362343369, Int.ofNat 60855305344149, Int.negSucc 24476525770469, Int.negSucc 29576350331849, Int.ofNat 57844711601578, Int.negSucc 40871639741552, Int.negSucc 3621792044172,
    Int.ofNat 41479383512566, Int.negSucc 43716744834975, Int.ofNat 10140265589838, Int.ofNat 26684998731952, Int.negSucc 35120279861392, Int.ofNat 14569880551352, Int.ofNat 13457924043271, Int.negSucc 26830018381095,
    Int.ofNat 15091706189886, Int.ofNat 8707604904770, Int.negSucc 19775709966522, Int.ofNat 10457270590550, Int.ofNat 5640422265640, Int.negSucc 12587365798248, Int.ofNat 6140033420355, Int.ofNat 3610828748677,
    Int.negSucc 6370550929142, Int.ofNat 3467301532677, Int.negSucc 855246498358, Int.negSucc 1755532292086, Int.ofNat 2189182718275, Int.negSucc 1062388383042, Int.ofNat 970289201038, Int.negSucc 158744128567,
    Int.ofNat 173477474532, Int.negSucc 3818508017, Int.ofNat 15813297537, Int.ofNat 998057103, Int.ofNat 762640063, Int.ofNat 90856390, Int.ofNat 18261421, Int.ofNat 2869031
],
  [
    Int.ofNat 1188827959815472, Int.negSucc 2408911774327485, Int.ofNat 2494991121441395, Int.negSucc 2603001737720487, Int.ofNat 2681980873944792, Int.negSucc 2656349066220209, Int.ofNat 2447900845371160, Int.negSucc 1990806576905803,
    Int.ofNat 1276248554647703, Int.negSucc 371376920172701, Int.negSucc 561484710434403, Int.ofNat 1308178632768513, Int.negSucc 1662541048803107, Int.ofNat 1526696495693694, Int.negSucc 964464252706936, Int.ofNat 205100632452520,
    Int.ofNat 449358556442773, Int.negSucc 756924397221017, Int.ofNat 649642881508619, Int.negSucc 263498540851944, Int.negSucc 152918967052351, Int.ofNat 373373940686567, Int.negSucc 324585807180109, Int.ofNat 95691653548685,
    Int.ofNat 135574247225559, Int.negSucc 230386655915321, Int.ofNat 168129588720798, Int.negSucc 28335566951330, Int.negSucc 77011850179348, Int.ofNat 95332702828108, Int.negSucc 46937137165821, Int.negSucc 6668683586390,
    Int.ofNat 18334613164584, Int.ofNat 4867775136254, Int.negSucc 29304981348561, Int.ofNat 21732773516162, Int.ofNat 16856194389550, Int.negSucc 51942244024313, Int.ofNat 54507298539323, Int.negSucc 16486844498044,
    Int.negSucc 36593605578993, Int.ofNat 63663551751561, Int.negSucc 47012236786083, Int.negSucc 1738415769128, Int.ofNat 47970620205803, Int.negSucc 55677161449959, Int.ofNat 22215288644567, Int.ofNat 22786969854131,
    Int.negSucc 47002321469531, Int.ofNat 33093078733903, Int.ofNat 6047915845858, Int.negSucc 33812121486532, Int.ofNat 29835231587533, Int.negSucc 4412902650773, Int.negSucc 20594585596111, Int.ofNat 25764920752652,
    Int.negSucc 7945403431767, Int.negSucc 14763282259112, Int.ofNat 20081864471687, Int.negSucc 5184907000357, Int.negSucc 10799260073543, Int.ofNat 11420783633937, Int.negSucc 2175518624560, Int.negSucc 4651747438951,
    Int.ofNat 5902718873423, Int.negSucc 3465230331007, Int.negSucc 877753043274, Int.ofNat 2029911134460, Int.negSucc 1579986606123, Int.ofNat 1472585968026, Int.negSucc 340336866605, Int.ofNat 333816344706,
    Int.negSucc 17679847420, Int.ofNat 36358022421, Int.ofNat 1732708777, Int.ofNat 2040028745, Int.ofNat 229232990, Int.ofNat 55974030, Int.ofNat 8720635, Int.ofNat 586045
]
]

private def bx_HH_3_r2_e0_p3 : List (List Int) := [
  [
    Int.negSucc 636705605966180, Int.ofNat 1242527123670623, Int.negSucc 1147877508602895, Int.ofNat 979161379548568, Int.negSucc 727482328414009, Int.ofNat 386205664314135, Int.ofNat 32503151697973, Int.negSucc 495516905194358,
    Int.ofNat 935118028493467, Int.negSucc 1264818005693648, Int.ofNat 1390022372453321, Int.negSucc 1254288105021523, Int.ofNat 862490838799298, Int.negSucc 311839222733858, Int.negSucc 238250796151871, Int.ofNat 609502897697668,
    Int.negSucc 690204687914647, Int.ofNat 483892462213226, Int.negSucc 117687220684390, Int.negSucc 218864459489848, Int.ofNat 373029062039673, Int.negSucc 298972331434154, Int.ofNat 81698131962616, Int.ofNat 135574247225559,
    Int.negSucc 230793581273724, Int.ofNat 179415920078834, Int.negSucc 47304096066216, Int.negSucc 68008693900048, Int.ofNat 101371612599731, Int.negSucc 63046865234070, Int.ofNat 4142431683974, Int.ofNat 22757950564101,
    Int.negSucc 6461258661811, Int.negSucc 22047737126983, Int.ofNat 29456590359978, Int.negSucc 1570940255880, Int.negSucc 39708690884962, Int.ofNat 57976931198753, Int.negSucc 37446184124501, Int.negSucc 12186818570823,
    Int.ofNat 55942024646367, Int.negSucc 60417960337590, Int.ofNat 25039942178057, Int.ofNat 26328258201935, Int.negSucc 57771603755920, Int.ofNat 44680875470279, Int.negSucc 1639574089507, Int.negSucc 37494239546816,
    Int.ofNat 46417727350790, Int.negSucc 18815613033873, Int.negSucc 20636126511562, Int.ofNat 37412611713491, Int.negSucc 22116779222499, Int.negSucc 7314757094379, Int.ofNat 26311441418805, Int.negSucc 21540360385097,
    Int.negSucc 1553805761374, Int.ofNat 20016853357041, Int.negSucc 15977388743223, Int.negSucc 1581133893183, Int.ofNat 12005937008786, Int.negSucc 9335791153549, Int.ofNat 177642861058, Int.ofNat 6560026565401,
    Int.negSucc 5944146343475, Int.ofNat 1068057623692, Int.ofNat 1059727042637, Int.negSucc 1996597545005, Int.ofNat 2000675676687, Int.negSucc 649171803203, Int.ofNat 596122039090, Int.negSucc 54221432212,
    Int.ofNat 78456066024, Int.ofNat 2297776811, Int.ofNat 5146894098, Int.ofNat 536991195, Int.ofNat 162202452, Int.ofNat 24989063, Int.ofNat 1929067, Int.ofNat 361704
],
  [
    Int.negSucc 291445425880743, Int.ofNat 603897105579704, Int.negSucc 665397808023267, Int.ofNat 760159703790600, Int.negSucc 875753417461806, Int.ofNat 991581238317307, Int.negSucc 1078989432662814, Int.ofNat 1103873000678747,
    Int.negSucc 1031654746850166, Int.ofNat 841701330386910, Int.negSucc 536212948821303, Int.ofNat 157200741159735, Int.ofNat 222356715772222, Int.negSucc 505441907293081, Int.ofNat 614979382318537, Int.negSucc 518025594367920,
    Int.ofNat 260942903216112, Int.ofNat 51335556515815, Int.negSucc 287366347428814, Int.ofNat 356353605746873, Int.negSucc 249048413385517, Int.ofNat 40424306312788, Int.ofNat 149465005903215, Int.negSucc 230386655915321,
    Int.ofNat 179415920078834, Int.negSucc 54236750116114, Int.negSucc 60262362644325, Int.ofNat 103820618529511, Int.negSucc 72758854179939, Int.ofNat 14867173794378, Int.ofNat 21706715472716, Int.negSucc 14877992241191,
    Int.negSucc 15269652603728, Int.ofNat 30989847152101, Int.negSucc 14850771792488, Int.negSucc 25694847908939, Int.ofNat 56554775359305, Int.negSucc 50474672071581, Int.ofNat 10193351316432, Int.ofNat 40982822437874,
    Int.negSucc 65532290639053, Int.ofNat 45574527867672, Int.ofNat 2557030950788, Int.negSucc 47958813499720, Int.ofNat 57981138715809, Int.negSucc 25740078961205, Int.negSucc 20658684407830, Int.ofNat 47326868461942,
    Int.negSucc 37663008213059, Int.ofNat 250374801322, Int.ofNat 33037463724594, Int.negSucc 34508899232855, Int.ofNat 9191830599285, Int.ofNat 17516857639628, Int.negSucc 26917075947541, Int.ofNat 13605540164937,
    Int.ofNat 9864831029149, Int.negSucc 20836369830416, Int.ofNat 11144766299180, Int.ofNat 6198140763171, Int.negSucc 13901122977689, Int.ofNat 6767028559421, Int.ofNat 3977701137614, Int.negSucc 6983857612106,
    Int.ofNat 3843230520282, Int.negSucc 879184773057, Int.negSucc 1992173104618, Int.ofNat 2366967361582, Int.negSucc 1104424579605, Int.ofNat 984045572340, Int.negSucc 136353882265, Int.ofNat 158830663670,
    Int.ofNat 1159888920, Int.ofNat 12256376856, Int.ofNat 1161643171, Int.ofNat 444927419, Int.ofNat 67548106, Int.ofNat 6018689, Int.ofNat 1142986, Int.ofNat 0
],
  [
    Int.ofNat 412516352604364, Int.negSucc 820146782873873, Int.ofNat 805404969033310, Int.negSucc 773802032439254, Int.ofNat 718902262377905, Int.negSucc 629974411690907, Int.ofNat 500385494870641, Int.negSucc 326464455863472,
    Int.ofNat 115831558831477, Int.ofNat 111409211053194, Int.negSucc 321229100614616, Int.ofNat 469733859963763, Int.negSucc 518014678810736, Int.ofNat 443204366778285, Int.negSucc 260721665928369, Int.ofNat 19442099193626,
    Int.ofNat 199422110341189, Int.negSucc 322444671088136, Int.ofNat 305948958803190, Int.negSucc 168446125222352, Int.negSucc 21882562252932, Int.ofNat 175448405814337, Int.negSucc 226041597842054, Int.ofNat 168129588720798,
    Int.negSucc 47304096066216, Int.negSucc 60262362644325, Int.ofNat 104674143016116, Int.negSucc 79579519395987, Int.ofNat 21948894086219, Int.ofNat 18388970673390, Int.negSucc 20645206679000, Int.negSucc 7061701110450,
    Int.ofNat 29372990864198, Int.negSucc 21730403179073, Int.negSucc 12223332479022, Int.ofNat 49433021995401, Int.negSucc 56916902109019, Int.ofNat 26651644683298, Int.ofNat 22723220158035, Int.negSucc 60728896747417,
    Int.ofNat 58811840539991, Int.negSucc 18900081319394, Int.negSucc 30634665778724, Int.ofNat 58551576669970, Int.negSucc 45147322768128, Int.ofNat 992084846035, Int.ofNat 38070723423073, Int.negSucc 46539092634704,
    Int.ofNat 21898720235884, Int.ofNat 17256056322071, Int.negSucc 38015763528651, Int.ofNat 25723575867752, Int.ofNat 2895603889272, Int.negSucc 24347260182505, Int.ofNat 24500646291633, Int.negSucc 4821311759328,
    Int.negSucc 16929658437872, Int.ofNat 20578228475475, Int.negSucc 4324582452883, Int.negSucc 12193798841009, Int.ofNat 12242973590556, Int.negSucc 2008404221048, Int.negSucc 5367069304880, Int.ofNat 6506665209317,
    Int.negSucc 3559508515721, Int.negSucc 1176328385885, Int.ofNat 2289330123940, Int.negSucc 1665348095373, Int.ofNat 1492248548289, Int.negSucc 298421550543, Int.ofNat 301402428851, Int.negSucc 5801090245,
    Int.ofNat 27562216436, Int.ofNat 2298377582, Int.ofNat 1156539558, Int.ofNat 172292840, Int.ofNat 17824580, Int.ofNat 3428959, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 52413126708244, Int.ofNat 93575965018834, Int.negSucc 62916052373219, Int.ofNat 10469579443757, Int.ofNat 59126117402445, Int.negSucc 144705952720464, Int.ofNat 236220375922736, Int.negSucc 324470190323861,
    Int.ofNat 391434670629001, Int.negSucc 420918352457360, Int.ofNat 395431138346175, Int.negSucc 307928807303821, Int.ofNat 164876147203686, Int.ofNat 9144118471651, Int.negSucc 172007686052972, Int.ofNat 279556951165983,
    Int.negSucc 294623098491751, Int.ofNat 214258971810638, Int.negSucc 64924003400460, Int.negSucc 92257949382557, Int.ofNat 198014476962178, Int.negSucc 212344023464219, Int.ofNat 140815494792668, Int.negSucc 28335566951330,
    Int.negSucc 68008693900048, Int.ofNat 103820618529511, Int.negSucc 79579519395987, Int.ofNat 24159267708129, Int.ofNat 18211886598769, Int.negSucc 23320640684784, Int.negSucc 350533406612, Int.ofNat 27072754085362,
    Int.negSucc 27187973034484, Int.negSucc 1783013663770, Int.ofNat 39568318046816, Int.negSucc 58895785348366, Int.ofNat 40101558411675, Int.ofNat 5488657089051, Int.negSucc 49593334925636, Int.ofNat 65041902692511,
    Int.negSucc 38343560610838, Int.negSucc 11147646871024, Int.ofNat 50503295420395, Int.negSucc 56733908423545, Int.ofNat 23968711728937, Int.ofNat 22341458838155, Int.negSucc 47524132549118, Int.ofNat 38380653932859,
    Int.negSucc 3107302528139, Int.negSucc 31540983930880, Int.ofNat 37440573888347, Int.negSucc 13652123686463, Int.negSucc 15843587425843, Int.ofNat 28115557686069, Int.negSucc 17515693373419, Int.negSucc 5979694798101,
    Int.ofNat 21657474709594, Int.negSucc 15086686047790, Int.negSucc 3546142497865, Int.ofNat 13499097663670, Int.negSucc 9487451975706, Int.negSucc 738891363224, Int.ofNat 7548536705187, Int.negSucc 6237880143565,
    Int.ofNat 722014372231, Int.ofNat 1460350682807, Int.negSucc 2184817232599, Int.ofNat 2057652123270, Int.negSucc 581776194817, Int.ofNat 535320947624, Int.negSucc 27666282725, Int.ofNat 58551149264,
    Int.ofNat 4084696747, Int.ofNat 2851615228, Int.ofNat 414640424, Int.ofNat 50172893, Int.ofNat 9778884, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 154212028621120, Int.ofNat 311428645294402, Int.negSucc 316531236230227, Int.ofNat 324577495541736, Int.negSucc 328532579730589, Int.ofNat 326334584318662, Int.negSucc 308553574344647, Int.ofNat 272219252289264,
    Int.negSucc 209680988369080, Int.ofNat 123398614204716, Int.negSucc 16157328700060, Int.negSucc 96173845567800, Int.ofNat 195399404184078, Int.negSucc 256477440754775, Int.ofNat 260788797124983, Int.negSucc 201265643196176,
    Int.ofNat 89231770179046, Int.ofNat 42371538762738, Int.negSucc 153826422986604, Int.ofNat 205203294240345, Int.negSucc 183998762263176, Int.ofNat 101906857310681, Int.negSucc 213037576236, Int.negSucc 77011850179348,
    Int.ofNat 101371612599731, Int.negSucc 72758854179939, Int.ofNat 21948894086219, Int.ofNat 18211886598769, Int.negSucc 23835303292661, Int.ofNat 1106717564931, Int.ofNat 24708848614132, Int.negSucc 30436245302468,
    Int.ofNat 5025936825867, Int.ofNat 32888380432899, Int.negSucc 57577592346201, Int.ofNat 49844378848293, Int.negSucc 8628570280956, Int.negSucc 38801385589875, Int.ofNat 65037368349968, Int.negSucc 52940591452557,
    Int.ofNat 7383894584603, Int.ofNat 39608823871906, Int.negSucc 59940119633916, Int.ofNat 41890326445102, Int.ofNat 3376198051551, Int.negSucc 41903621720798, Int.ofNat 47485033587356, Int.negSucc 21023041346056,
    Int.negSucc 17432201062469, Int.ofNat 39598763735238, Int.negSucc 28355778996666, Int.negSucc 2485686004466, Int.ofNat 24582669217318, Int.negSucc 25199087740704, Int.ofNat 7453020049548, Int.ofNat 14409152572332,
    Int.negSucc 21320529218972, Int.ofNat 8639672956152, Int.ofNat 8982592723141, Int.negSucc 14912703178327, Int.ofNat 5835878528453, Int.ofNat 5532115359019, Int.negSucc 7761790225351, Int.ofNat 3581012780907,
    Int.negSucc 311817385845, Int.negSucc 2383781514045, Int.ofNat 2533680713221, Int.negSucc 1019346483133, Int.ofNat 887793522665, Int.negSucc 81595932768, Int.ofNat 117505506626, Int.ofNat 6273225892,
    Int.ofNat 6674891172, Int.ofNat 940959490, Int.ofNat 134391679, Int.ofNat 26542685, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 68342140319313, Int.negSucc 133425046644793, Int.ofNat 121167851089457, Int.negSucc 101542959892953, Int.ofNat 71425738840925, Int.negSucc 32823522559188, Int.negSucc 16317840214455, Int.ofNat 71020153578406,
    Int.negSucc 129437562666914, Int.ofNat 181155255401810, Int.negSucc 219371749016872, Int.ofNat 230579240037624, Int.negSucc 209165574899255, Int.ofNat 149982810959754, Int.negSucc 61584090935774, Int.negSucc 40682832466431,
    Int.ofNat 131741969936349, Int.negSucc 186072169873962, Int.ofNat 188369838453594, Int.negSucc 136722449369084, Int.ofNat 53399465260649, Int.ofNat 32703609451700, Int.negSucc 86899223831006, Int.ofNat 95332702828108,
    Int.negSucc 63046865234070, Int.ofNat 14867173794378, Int.ofNat 18388970673390, Int.negSucc 23320640684784, Int.ofNat 1106717564931, Int.ofNat 23549574949361, Int.negSucc 29790632082852, Int.ofNat 9294640212091,
    Int.ofNat 28221074483962, Int.negSucc 54901159627950, Int.ofNat 53532081447728, Int.negSucc 19736567696169, Int.negSucc 28845147262455, Int.ofNat 61235853890831, Int.negSucc 60011697140244, Int.ofNat 23649665117378,
    Int.ofNat 26441030116285, Int.negSucc 57125022434892, Int.ofNat 52024297135859, Int.negSucc 15504678302775, Int.negSucc 29354709831180, Int.ofNat 49786956504877, Int.negSucc 34814214060145, Int.negSucc 293443305334,
    Int.ofNat 32255417102616, Int.negSucc 37783028464707, Int.ofNat 13873282034113, Int.ofNat 15412122391802, Int.negSucc 28073880668433, Int.ofNat 19065931710644, Int.ofNat 3021912714822, Int.negSucc 20628047152984,
    Int.ofNat 18772734901504, Int.negSucc 200941935874, Int.negSucc 14916255114510, Int.ofNat 12005741774666, Int.ofNat 53463341722, Int.negSucc 6980444233823, Int.ofNat 6667393605395, Int.negSucc 2926781103784,
    Int.negSucc 1887583131810, Int.ofNat 2686103710097, Int.negSucc 1605966007363, Int.ofNat 1369818670500, Int.negSucc 195643615256, Int.ofNat 222740303435, Int.ofNat 7481380738, Int.ofNat 14843300916,
    Int.ofNat 2011037591, Int.ofNat 342930491, Int.ofNat 68644876, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 68175782436640, Int.negSucc 138547811631502, Int.ofNat 145759021671441, Int.negSucc 156262922860742, Int.ofNat 169683340939213, Int.negSucc 182578174202547, Int.ofNat 193357526987059, Int.negSucc 196419597870923,
    Int.ofNat 189558755740758, Int.negSucc 166389319589593, Int.ofNat 127172226743799, Int.negSucc 69266659257718, Int.ofNat 624700579226, Int.ofNat 72742792702221, Int.negSucc 134161464257830, Int.ofNat 172498074489929,
    Int.negSucc 174286403872103, Int.ofNat 138972020350980, Int.negSucc 74318539950966, Int.negSucc 804117475203, Int.ofNat 61669023026961, Int.negSucc 91838951434937, Int.ofNat 82343494601756, Int.negSucc 46937137165821,
    Int.ofNat 4142431683974, Int.ofNat 21706715472716, Int.negSucc 20645206679000, Int.negSucc 350533406612, Int.ofNat 24708848614132, Int.negSucc 29790632082852, Int.ofNat 10929078368104, Int.ofNat 23832770518100,
    Int.negSucc 53151506779170, Int.ofNat 55131386552572, Int.negSucc 27584263933800, Int.negSucc 18411039225858, Int.ofNat 56599213775239, Int.negSucc 63229221980574, Int.ofNat 36353171654438, Int.ofNat 11344769840759,
    Int.negSucc 51177753890792, Int.ofNat 57704305422336, Int.negSucc 31202262971264, Int.negSucc 12993189881506, Int.ofNat 46409320992960, Int.negSucc 45421968890575, Int.ofNat 15912607620048, Int.ofNat 20360348094795,
    Int.negSucc 40082158762923, Int.ofNat 28719540939593, Int.ofNat 2497408500109, Int.negSucc 26337994207875, Int.ofNat 26620370568210, Int.negSucc 8184408342319, Int.negSucc 13864116747585, Int.ofNat 22714131543492,
    Int.negSucc 10742206874397, Int.negSucc 8500339508135, Int.ofNat 15085934578412, Int.negSucc 7554705971026, Int.negSucc 3340778042316, Int.ofNat 8676442861421, Int.negSucc 5865721987107, Int.negSucc 356992383837,
    Int.ofNat 2231521045444, Int.negSucc 2258136950830, Int.ofNat 1955313044307, Int.negSucc 408908432817, Int.ofNat 398598336710, Int.ofNat 3775442359, Int.ofNat 31376748440, Int.ofNat 4038860381,
    Int.ofNat 834464196, Int.ofNat 169324028, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 74824873472340, Int.ofNat 148798657300016, Int.negSucc 144558817349147, Int.ofNat 137700232784766, Int.negSucc 125938646222608, Int.ofNat 109221593727888, Int.negSucc 85524958556335, Int.ofNat 54739705379974,
    Int.negSucc 16824019111926, Int.negSucc 26799841254720, Int.ofNat 71996231978749, Int.negSucc 114550376774848, Int.ofNat 145858055000594, Int.negSucc 161062184818068, Int.ofNat 152177227180743, Int.negSucc 120932711694978,
    Int.ofNat 68880618425819, Int.negSucc 9658292366073, Int.negSucc 44590391256710, Int.ofNat 77994755332907, Int.negSucc 83152785678952, Int.ofNat 62238568844264, Int.negSucc 25669477100393, Int.negSucc 6668683586390,
    Int.ofNat 22757950564101, Int.negSucc 14877992241191, Int.negSucc 7061701110450, Int.ofNat 27072754085362, Int.negSucc 30436245302468, Int.ofNat 9294640212091, Int.ofNat 23832770518100, Int.negSucc 52718829285271,
    Int.ofNat 57563527016280, Int.negSucc 31658211586705, Int.negSucc 11358294239123, Int.ofNat 52420698911578, Int.negSucc 66193632891385, Int.ofNat 44820144063155, Int.negSucc 1137493070769, Int.negSucc 43681816071260,
    Int.ofNat 61210681802468, Int.negSucc 42508809566945, Int.ofNat 1526086204543, Int.ofNat 38642938416450, Int.negSucc 51465240973728, Int.ofNat 29455814256270, Int.ofNat 8087297017271, Int.negSucc 36034783549784,
    Int.ofNat 37479912630614, Int.negSucc 11713905650605, Int.negSucc 19161239054368, Int.ofNat 29602100078921, Int.negSucc 17600658053689, Int.negSucc 3849815826598, Int.ofNat 20187768206939, Int.negSucc 18925187222154,
    Int.ofNat 2050696838132, Int.ofNat 13392816723499, Int.negSucc 14427134319453, Int.ofNat 2636226882770, Int.ofNat 8169037757946, Int.negSucc 8222219944376, Int.ofNat 2296376551237, Int.ofNat 929048911716,
    Int.negSucc 2778744647588, Int.ofNat 2558623094188, Int.negSucc 765407590084, Int.ofNat 672782234263, Int.negSucc 13577199736, Int.ofNat 63078743317, Int.ofNat 7594274176, Int.ofNat 1938110391,
    Int.ofNat 398730777, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 8882779877963, Int.ofNat 19271005830047, Int.negSucc 26266558314927, Int.ofNat 36145512113490, Int.negSucc 51026111751593, Int.ofNat 67986689328345, Int.negSucc 88132229477163, Int.ofNat 107827419668604,
    Int.negSucc 126406987468684, Int.ofNat 139547100833847, Int.negSucc 144854433368597, Int.ofNat 138889387440206, Int.negSucc 119530803532426, Int.ofNat 87811587901039, Int.negSucc 45303345199558, Int.ofNat 351749729752,
    Int.ofNat 41307783577648, Int.negSucc 67945703187751, Int.ofNat 76639486641722, Int.negSucc 63721708374650, Int.ofNat 37246933969565, Int.negSucc 6982638771350, Int.negSucc 14753088368711, Int.ofNat 18334613164584,
    Int.negSucc 6461258661811, Int.negSucc 15269652603728, Int.ofNat 29372990864198, Int.negSucc 27187973034484, Int.ofNat 5025936825867, Int.ofNat 28221074483962, Int.negSucc 53151506779170, Int.ofNat 57563527016280,
    Int.negSucc 32749033383684, Int.negSucc 9613354626745, Int.ofNat 49075919167575, Int.negSucc 66979482032147, Int.ofNat 50054291544652, Int.negSucc 8722726455194, Int.negSucc 35845795823637, Int.ofNat 60903575509231,
    Int.negSucc 50268673849948, Int.ofNat 12576928262929, Int.ofNat 28695455778384, Int.negSucc 51196239707701, Int.ofNat 39936574425560, Int.negSucc 4396887163442, Int.negSucc 28222360466640, Int.ofNat 39746966903596,
    Int.negSucc 24374925119703, Int.negSucc 7114657065191, Int.ofNat 28113332052415, Int.negSucc 25389405756482, Int.ofNat 6677882239919, Int.ofNat 13918256074274, Int.negSucc 22518496622811, Int.ofNat 12491418590164,
    Int.ofNat 7148116738374, Int.negSucc 17461966979805, Int.ofNat 9336722766988, Int.ofNat 4317859018794, Int.negSucc 8950975569675, Int.ofNat 5691975690799, Int.negSucc 1290087559061, Int.negSucc 2854274243577,
    Int.ofNat 3020846040079, Int.negSucc 1297930046482, Int.ofNat 1069539307070, Int.negSucc 61046610418, Int.ofNat 120645274662, Int.ofNat 13287263972, Int.ofNat 4300182430, Int.ofNat 897144249,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 61782589415626, Int.negSucc 123233296587997, Int.ofNat 125433283185938, Int.negSucc 126401670539668, Int.ofNat 128790771496232, Int.negSucc 128257559715759, Int.ofNat 126958936591707, Int.negSucc 120230616866979,
    Int.ofNat 110054705549048, Int.negSucc 92390760009966, Int.ofNat 69891549119096, Int.negSucc 40881635433260, Int.ofNat 9650589562816, Int.ofNat 21651558770529, Int.negSucc 47730974353626, Int.ofNat 63837696363063,
    Int.negSucc 67714287409187, Int.ofNat 56848442813359, Int.negSucc 37081067144531, Int.ofNat 11649403464010, Int.ofNat 7629725686327, Int.negSucc 16999560433109, Int.ofNat 11155616624603, Int.ofNat 4867775136254,
    Int.negSucc 22047737126983, Int.ofNat 30989847152101, Int.negSucc 21730403179073, Int.negSucc 1783013663770, Int.ofNat 32888380432899, Int.negSucc 54901159627950, Int.ofNat 55131386552572, Int.negSucc 31658211586705,
    Int.negSucc 9613354626745, Int.ofNat 47687196947850, Int.negSucc 65349943561854, Int.ofNat 53315210799191, Int.negSucc 14409850156315, Int.negSucc 29471823390501, Int.ofNat 57495182267693, Int.negSucc 55515972400541,
    Int.ofNat 22549364005427, Int.ofNat 19121730630778, Int.negSucc 47062994154033, Int.ofNat 47008422060860, Int.negSucc 17429348214267, Int.negSucc 19012761667072, Int.ofNat 38796065063907, Int.negSucc 33415253100806,
    Int.ofNat 6238829984755, Int.ofNat 22564139849554, Int.negSucc 30857078216794, Int.ofNat 16152406078923, Int.ofNat 6588672303699, Int.negSucc 21477818158814, Int.ofNat 19342234883022, Int.negSucc 1664612175645,
    Int.negSucc 15065523487564, Int.ofNat 14621507827282, Int.negSucc 2410678596088, Int.negSucc 7282524757453, Int.ofNat 8901899983015, Int.negSucc 4203393447005, Int.negSucc 2114591156827, Int.ofNat 3118729470009,
    Int.negSucc 2000572549041, Int.ofNat 1597979779475, Int.negSucc 165706530174, Int.ofNat 219579114307, Int.ofNat 21403447035, Int.ofNat 9121599094, Int.ofNat 1930219446, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 41163373899537, Int.ofNat 80918449534651, Int.negSucc 78544728517495, Int.ofNat 73077883526730, Int.negSucc 66337197454347, Int.ofNat 55896578958481, Int.negSucc 43984043808873, Int.ofNat 28136044753211,
    Int.negSucc 11567577933503, Int.negSucc 7717806075975, Int.ofNat 25125677734530, Int.negSucc 41833491228634, Int.ofNat 52435480527996, Int.negSucc 57849305117624, Int.ofNat 54135407697129, Int.negSucc 43611538992481,
    Int.ofNat 26892448131385, Int.negSucc 8481216791653, Int.negSucc 6225418832084, Int.ofNat 13933879173683, Int.negSucc 10023856460683, Int.negSucc 1441953011202, Int.ofNat 18047914985334, Int.negSucc 29304981348561,
    Int.ofNat 29456590359978, Int.negSucc 14850771792488, Int.negSucc 12223332479022, Int.ofNat 39568318046816, Int.negSucc 57577592346201, Int.ofNat 53532081447728, Int.negSucc 27584263933800, Int.negSucc 11358294239123,
    Int.ofNat 49075919167575, Int.negSucc 65349943561854, Int.ofNat 54538403199760, Int.negSucc 18950251106924, Int.negSucc 25833823129232, Int.ofNat 55408788950002, Int.negSucc 58463083121830, Int.ofNat 31334036979620,
    Int.ofNat 11307431150890, Int.negSucc 43452530743465, Int.ofNat 50606427616306, Int.negSucc 28454139335323, Int.negSucc 9579313370389, Int.ofNat 36835082573885, Int.negSucc 38554582582145, Int.ofNat 16887631635256,
    Int.ofNat 14110907533669, Int.negSucc 32097615649908, Int.ofNat 23881587763799, Int.negSucc 1159802478515, Int.negSucc 17202836987875, Int.ofNat 21859153529324, Int.negSucc 10410426299764, Int.negSucc 8153236432187,
    Int.ofNat 16745294597243, Int.negSucc 10135477832108, Int.negSucc 3125916462257, Int.ofNat 10645233478293, Int.negSucc 7257453348928, Int.negSucc 267765417640, Int.ofNat 2607171412898, Int.negSucc 2794550210927,
    Int.ofNat 2236709480897, Int.negSucc 366382683058, Int.ofNat 380338974485, Int.ofNat 31112035073, Int.ofNat 18511480514, Int.ofNat 3973981212, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2255342659322, Int.ofNat 5355358985703, Int.negSucc 7856338948719, Int.ofNat 11950348176017, Int.negSucc 17250317333882, Int.ofNat 23743885073461, Int.negSucc 30350757238153, Int.ofNat 37220788813387,
    Int.negSucc 42324160474996, Int.ofNat 46228205847051, Int.negSucc 46101780399943, Int.ofNat 43530482291997, Int.negSucc 35727549789322, Int.ofNat 26097522135953, Int.negSucc 13153542335422, Int.ofNat 2086988014043,
    Int.ofNat 6937647267571, Int.negSucc 9387291113579, Int.ofNat 5258558567772, Int.ofNat 4852199286516, Int.negSucc 18509189027979, Int.ofNat 28449974289015, Int.negSucc 31905427169495, Int.ofNat 21732773516162,
    Int.negSucc 1570940255880, Int.negSucc 25694847908939, Int.ofNat 49433021995401, Int.negSucc 58895785348366, Int.ofNat 49844378848293, Int.negSucc 19736567696169, Int.negSucc 18411039225858, Int.ofNat 52420698911578,
    Int.negSucc 66979482032147, Int.ofNat 53315210799191, Int.negSucc 18950251106924, Int.negSucc 24760666206115, Int.ofNat 55818132119672, Int.negSucc 59455467708023, Int.ofNat 35954614715246, Int.ofNat 5309604144907,
    Int.negSucc 41019218559196, Int.ofNat 51711142333806, Int.negSucc 34921439204584, Int.negSucc 580303370480, Int.ofNat 33021414170121, Int.negSucc 40905187293732, Int.ofNat 24052296978834, Int.ofNat 4683186557442,
    Int.negSucc 28459053508902, Int.ofNat 29343795519440, Int.negSucc 9819365260246, Int.negSucc 11237210422193, Int.ofNat 21639528154979, Int.negSucc 17120422623044, Int.ofNat 445544907255, Int.ofNat 15122560742504,
    Int.negSucc 16269027194659, Int.ofNat 2768504739158, Int.ofNat 9771117689319, Int.negSucc 9663410420959, Int.ofNat 2717867275319, Int.ofNat 1294921994013, Int.negSucc 3500247333791, Int.ofNat 2918797633692,
    Int.negSucc 710608549860, Int.ofNat 626955206891, Int.ofNat 39063476135, Int.ofNat 35965162142, Int.ofNat 7834420105, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 18315190794224, Int.negSucc 36179427517961, Int.ofNat 36867582313005, Int.negSucc 36518530966839, Int.ofNat 36856250398287, Int.negSucc 35806500371409, Int.ofNat 34631228007359, Int.negSucc 31730971431006,
    Int.ofNat 27839871588773, Int.negSucc 22408550228547, Int.ofNat 15683645291843, Int.negSucc 8824575649385, Int.ofNat 1589346739534, Int.ofNat 2926868796721, Int.negSucc 5890927607645, Int.ofNat 3267903414504,
    Int.ofNat 1792462539709, Int.negSucc 11938164114768, Int.ofNat 21462479168103, Int.negSucc 29848813765859, Int.ofNat 31272249793688, Int.negSucc 23769016580397, Int.ofNat 7361459210341, Int.ofNat 16856194389550,
    Int.negSucc 39708690884962, Int.ofNat 56554775359305, Int.negSucc 56916902109019, Int.ofNat 40101558411675, Int.negSucc 8628570280956, Int.negSucc 28845147262455, Int.ofNat 56599213775239, Int.negSucc 66193632891385,
    Int.ofNat 50054291544652, Int.negSucc 14409850156315, Int.negSucc 25833823129232, Int.ofNat 55818132119672, Int.negSucc 59564880144976, Int.ofNat 36618975189059, Int.ofNat 1188956742711, Int.negSucc 37745044164109,
    Int.ofNat 51908777066176, Int.negSucc 38247109343187, Int.ofNat 7030222862733, Int.ofNat 26848183178972, Int.negSucc 41655925582067, Int.ofNat 29859102536217, Int.negSucc 3867776391033, Int.negSucc 22216565536462,
    Int.ofNat 32092601568459, Int.negSucc 18783552615154, Int.negSucc 4525116395344, Int.ofNat 20429634178992, Int.negSucc 21162691353833, Int.ofNat 7863126856299, Int.ofNat 10487803659387, Int.negSucc 18789782315224,
    Int.ofNat 9024009595152, Int.ofNat 5854084815948, Int.negSucc 10627934231294, Int.ofNat 6461101876767, Int.negSucc 865092773528, Int.negSucc 3835536094999, Int.ofNat 3523875403039, Int.negSucc 1244750886521,
    Int.ofNat 983358153740, Int.ofNat 37286869401, Int.ofNat 66935162876, Int.ofNat 14798349087, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7498550018486, Int.ofNat 13894585069737, Int.negSucc 13960201028530, Int.ofNat 11814365199404, Int.negSucc 10842041975013, Int.ofNat 7723723858783, Int.negSucc 5897583595729, Int.ofNat 2293812946373,
    Int.negSucc 373265063932, Int.negSucc 2396699340670, Int.ofNat 2800528085038, Int.negSucc 2596312970103, Int.negSucc 473216451002, Int.ofNat 5382916251456, Int.negSucc 12276596175407, Int.ofNat 20527124367694,
    Int.negSucc 27276004673294, Int.ofNat 32266861746548, Int.negSucc 30562740734408, Int.ofNat 23439133103415, Int.negSucc 7565554094147, Int.negSucc 12539952425294, Int.ofNat 34572190781326, Int.negSucc 51942244024313,
    Int.ofNat 57976931198753, Int.negSucc 50474672071581, Int.ofNat 26651644683298, Int.ofNat 5488657089051, Int.negSucc 38801385589875, Int.ofNat 61235853890831, Int.negSucc 63229221980574, Int.ofNat 44820144063155,
    Int.negSucc 8722726455194, Int.negSucc 29471823390501, Int.ofNat 55408788950002, Int.negSucc 59455467708023, Int.ofNat 36618975189059, Int.negSucc 343626411895, Int.negSucc 34495508882493, Int.ofNat 52127899828106,
    Int.negSucc 41471077220366, Int.ofNat 12305582545417, Int.ofNat 20874525814409, Int.negSucc 41340799742872, Int.ofNat 35484893644230, Int.negSucc 10674667940905, Int.negSucc 16702573686741, Int.ofNat 32227305845564,
    Int.negSucc 25884293817921, Int.ofNat 2440982321544, Int.ofNat 18414129231539, Int.negSucc 22981380981126, Int.ofNat 12939638470038, Int.ofNat 4378026819897, Int.negSucc 17323061207093, Int.ofNat 14164440991368,
    Int.negSucc 426541181762, Int.negSucc 9643249256491, Int.ofNat 10147886899483, Int.negSucc 3706422412830, Int.negSucc 3460115507740, Int.ofNat 3885132721168, Int.negSucc 1995920438546, Int.ofNat 1467073491235,
    Int.ofNat 10537687845, Int.ofNat 119397858104, Int.ofNat 26797010509, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 859445943687, Int.ofNat 2185835794419, Int.negSucc 1616485288159, Int.ofNat 1938764026532, Int.negSucc 982182002455, Int.ofNat 782491635289, Int.ofNat 1146777380831, Int.negSucc 2531002048650,
    Int.ofNat 6146252261194, Int.negSucc 9360733949443, Int.ofNat 14945074862941, Int.negSucc 19836261816067, Int.ofNat 26191970172677, Int.negSucc 30667365803509, Int.ofNat 34133050985270, Int.negSucc 33730637546949,
    Int.ofNat 28940605228309, Int.negSucc 19091648483075, Int.ofNat 3316592512774, Int.ofNat 14935181270438, Int.negSucc 35289058434424, Int.ofNat 50473676771628, Int.negSucc 58906031206190, Int.ofNat 54507298539323,
    Int.negSucc 37446184124501, Int.ofNat 10193351316432, Int.ofNat 22723220158035, Int.negSucc 49593334925636, Int.ofNat 65037368349968, Int.negSucc 60011697140244, Int.ofNat 36353171654438, Int.negSucc 1137493070769,
    Int.negSucc 35845795823637, Int.ofNat 57495182267693, Int.negSucc 58463083121830, Int.ofNat 35954614715246, Int.ofNat 1188956742711, Int.negSucc 34495508882493, Int.ofNat 52279653344817, Int.negSucc 44362891048758,
    Int.ofNat 15073133579689, Int.ofNat 18015995834536, Int.negSucc 40229685343616, Int.ofNat 39419895032539, Int.negSucc 15868496566777, Int.negSucc 13050592824804, Int.ofNat 30640332958953, Int.negSucc 29444728192923,
    Int.ofNat 9132310518693, Int.ofNat 14666277034438, Int.negSucc 23337665239320, Int.ofNat 16457944803001, Int.negSucc 1695420418488, Int.negSucc 13263663484340, Int.ofNat 17193309665765, Int.negSucc 7423032480001,
    Int.negSucc 6706071461469, Int.ofNat 12718187254651, Int.negSucc 6840648141372, Int.negSucc 2072730141321, Int.ofNat 3816366225771, Int.negSucc 2947417774340, Int.ofNat 2080840056144, Int.negSucc 66354844037,
    Int.ofNat 204233178337, Int.ofNat 46542176148, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8796544587371, Int.ofNat 17786035839949, Int.negSucc 18654564618383, Int.ofNat 19848873484986, Int.negSucc 21826629691815, Int.ofNat 23903815171767, Int.negSucc 26883043594015, Int.ofNat 29433819439768,
    Int.negSucc 32814491592702, Int.ofNat 34753884977819, Int.negSucc 37006477808132, Int.ofNat 36256598099892, Int.negSucc 34771712411235, Int.ofNat 28595306319036, Int.negSucc 20591190907600, Int.ofNat 7372928450058,
    Int.ofNat 7491594353405, Int.negSucc 25010343146999, Int.ofNat 41271677634120, Int.negSucc 53772168790983, Int.ofNat 59957587358114, Int.negSucc 55275426964679, Int.ofNat 41539355652798, Int.negSucc 16486844498044,
    Int.negSucc 12186818570823, Int.ofNat 40982822437874, Int.negSucc 60728896747417, Int.ofNat 65041902692511, Int.negSucc 52940591452557, Int.ofNat 23649665117378, Int.ofNat 11344769840759, Int.negSucc 43681816071260,
    Int.ofNat 60903575509231, Int.negSucc 55515972400541, Int.ofNat 31334036979620, Int.ofNat 5309604144907, Int.negSucc 37745044164109, Int.ofNat 52127899828106, Int.negSucc 44362891048758, Int.ofNat 15875393390288,
    Int.ofNat 17788865318764, Int.negSucc 38950688651793, Int.ofNat 40239958422126, Int.negSucc 19812307335432, Int.negSucc 9830527687111, Int.ofNat 28599454769711, Int.negSucc 30245555077796, Int.ofNat 14837840893865,
    Int.ofNat 9036918653740, Int.negSucc 22739815205078, Int.ofNat 19775796735647, Int.negSucc 6855786800899, Int.negSucc 8779998355327, Int.ofNat 17920889899174, Int.negSucc 13212987537374, Int.negSucc 2347858696539,
    Int.ofNat 13240715066752, Int.negSucc 9732967043093, Int.ofNat 457285846948, Int.ofNat 3157417349058, Int.negSucc 4014084341985, Int.ofNat 2803985271236, Int.negSucc 230107674811, Int.ofNat 335151882399,
    Int.ofNat 77570293581, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r2_e0_p5 : List (List Int) := [
  [
    Int.ofNat 19248157429542, Int.negSucc 39211706507574, Int.ofNat 38608848790057, Int.negSucc 39298081928085, Int.ofNat 38553499443656, Int.negSucc 38657536801868, Int.ofNat 37091805122838, Int.negSucc 35577640898479,
    Int.ofNat 32081571759191, Int.negSucc 27526007549640, Int.ofNat 20805656039028, Int.negSucc 11913002681612, Int.ofNat 1292771884893, Int.ofNat 11874198707394, Int.negSucc 24986430221167, Int.ofNat 39284604131666,
    Int.negSucc 49993619289518, Int.ofNat 58403836690328, Int.negSucc 59000696382524, Int.ofNat 53290469651268, Int.negSucc 38220411873132, Int.ofNat 16268389318899, Int.ofNat 9855546802843, Int.negSucc 36593605578993,
    Int.ofNat 55942024646367, Int.negSucc 65532290639053, Int.ofNat 58811840539991, Int.negSucc 38343560610838, Int.ofNat 7383894584603, Int.ofNat 26441030116285, Int.negSucc 51177753890792, Int.ofNat 61210681802468,
    Int.negSucc 50268673849948, Int.ofNat 22549364005427, Int.ofNat 11307431150890, Int.negSucc 41019218559196, Int.ofNat 51908777066176, Int.negSucc 41471077220366, Int.ofNat 15073133579689, Int.ofNat 17788865318764,
    Int.negSucc 38382296411340, Int.ofNat 39371913664563, Int.negSucc 22458331264139, Int.negSucc 5992871438629, Int.ofNat 27041928935509, Int.negSucc 30743616563397, Int.ofNat 18972877716388, Int.ofNat 3151367031117,
    Int.negSucc 21399535061698, Int.ofNat 23213547344528, Int.negSucc 10948123084060, Int.negSucc 5378839678331, Int.ofNat 16887087106566, Int.negSucc 16525674391884, Int.ofNat 2554769013305, Int.ofNat 11335047548378,
    Int.negSucc 11849271917105, Int.ofNat 3971630420049, Int.ofNat 1827024122315, Int.negSucc 5028381622142, Int.ofNat 3586635375186, Int.negSucc 528154003524, Int.ofNat 527864214779, Int.ofNat 124112469729,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 10970368534009, Int.ofNat 22287393078850, Int.negSucc 20382073028597, Int.ofNat 19110882199639, Int.negSucc 15421178429640, Int.ofNat 12210260605224, Int.negSucc 6350404238090, Int.ofNat 803914504646,
    Int.ofNat 7443675151493, Int.negSucc 15361296000686, Int.ofNat 25445541663976, Int.negSucc 34699344278776, Int.ofNat 44518958885455, Int.negSucc 52263777084229, Int.ofNat 57724253161749, Int.negSucc 59312909065545,
    Int.ofNat 55289675750060, Int.negSucc 46203465718778, Int.ofNat 29908639769542, Int.negSucc 10024201402789, Int.negSucc 14086573306624, Int.ofNat 36297827656226, Int.negSucc 54573362343369, Int.ofNat 63663551751561,
    Int.negSucc 60417960337590, Int.ofNat 45574527867672, Int.negSucc 18900081319394, Int.negSucc 11147646871024, Int.ofNat 39608823871906, Int.negSucc 57125022434892, Int.ofNat 57704305422336, Int.negSucc 42508809566945,
    Int.ofNat 12576928262929, Int.ofNat 19121730630778, Int.negSucc 43452530743465, Int.ofNat 51711142333806, Int.negSucc 38247109343187, Int.ofNat 12305582545417, Int.ofNat 18015995834536, Int.negSucc 38950688651793,
    Int.ofNat 39371913664563, Int.negSucc 23415112898426, Int.negSucc 2964598819010, Int.ofNat 26234446338659, Int.negSucc 32331205073264, Int.ofNat 21426964797159, Int.negSucc 771656299957, Int.negSucc 19521659342804,
    Int.ofNat 25755402248249, Int.negSucc 14208050325374, Int.negSucc 3098112882640, Int.ofNat 14975750603514, Int.negSucc 17354486596521, Int.ofNat 7104046055203, Int.ofNat 7424584270227, Int.negSucc 12823524827747,
    Int.ofNat 7981131403659, Int.negSucc 135566313675, Int.negSucc 5749619009735, Int.ofNat 4350374130666, Int.negSucc 1013932596240, Int.ofNat 798233690641, Int.ofNat 190709404706, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12280751763450, Int.ofNat 24693519108727, Int.negSucc 26509624233783, Int.ofNat 28500810924322, Int.negSucc 32177871899093, Int.ofNat 35722811568845, Int.negSucc 40851559897777, Int.ofNat 45216252669085,
    Int.negSucc 50765132080639, Int.ofNat 54482495451669, Int.negSucc 58480341901142, Int.ofNat 59178825143901, Int.negSucc 58719040200401, Int.ofNat 53521665271088, Int.negSucc 45630316737878, Int.ofNat 32630092539718,
    Int.negSucc 16400670713428, Int.negSucc 2809250086213, Int.ofNat 23407627892783, Int.negSucc 41646569092039, Int.ofNat 56739747697850, Int.negSucc 62777246419507, Int.ofNat 60855305344149, Int.negSucc 47012236786083,
    Int.ofNat 25039942178057, Int.ofNat 2557030950788, Int.negSucc 30634665778724, Int.ofNat 50503295420395, Int.negSucc 59940119633916, Int.ofNat 52024297135859, Int.negSucc 31202262971264, Int.ofNat 1526086204543,
    Int.ofNat 28695455778384, Int.negSucc 47062994154033, Int.ofNat 50606427616306, Int.negSucc 34921439204584, Int.ofNat 7030222862733, Int.ofNat 20874525814409, Int.negSucc 40229685343616, Int.ofNat 40239958422126,
    Int.negSucc 22458331264139, Int.negSucc 2964598819010, Int.ofNat 26009095610158, Int.negSucc 33993589029895, Int.ofNat 22562230226384, Int.negSucc 1989361014384, Int.negSucc 17524809017057, Int.ofNat 26291992573169,
    Int.negSucc 16860827359310, Int.negSucc 929189805807, Int.ofNat 12982593677628, Int.negSucc 16839845997333, Int.ofNat 10680550828091, Int.ofNat 2643040806921, Int.negSucc 12575423694120, Int.ofNat 11749928138755,
    Int.negSucc 2559873719302, Int.negSucc 5904874263270, Int.ofNat 4998119953660, Int.negSucc 1737480894120, Int.ofNat 1159339407836, Int.ofNat 281523406948, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 29562162123989, Int.negSucc 59533676610267, Int.ofNat 59571055098900, Int.negSucc 60244585114698, Int.ofNat 60409828337853, Int.negSucc 60648718583719, Int.ofNat 60103683463592, Int.negSucc 58677518592528,
    Int.ofNat 56091449760060, Int.negSucc 51365608496365, Int.ofNat 45170126371347, Int.negSucc 35610737785037, Int.ofNat 24718899330613, Int.negSucc 9977132051463, Int.negSucc 4950465032363, Int.ofNat 22530099802915,
    Int.negSucc 37738598643011, Int.ofNat 52146448484804, Int.negSucc 60711771244050, Int.ofNat 63657326587358, Int.negSucc 58460995694307, Int.ofNat 44528942948824, Int.negSucc 24476525770469, Int.negSucc 1738415769128,
    Int.ofNat 26328258201935, Int.negSucc 47958813499720, Int.ofNat 58551576669970, Int.negSucc 56733908423545, Int.ofNat 41890326445102, Int.negSucc 15504678302775, Int.negSucc 12993189881506, Int.ofNat 38642938416450,
    Int.negSucc 51196239707701, Int.ofNat 47008422060860, Int.negSucc 28454139335323, Int.negSucc 580303370480, Int.ofNat 26848183178972, Int.negSucc 41340799742872, Int.ofNat 39419895032539, Int.negSucc 19812307335432,
    Int.negSucc 5992871438629, Int.ofNat 26234446338659, Int.negSucc 33993589029895, Int.ofNat 22867740614973, Int.negSucc 1781714694822, Int.negSucc 15987605163386, Int.ofNat 25050449149548, Int.negSucc 18928314031626,
    Int.ofNat 1936867666643, Int.ofNat 11372024849144, Int.negSucc 16463064083522, Int.ofNat 13079950609777, Int.negSucc 1618308793083, Int.negSucc 11325216773718, Int.ofNat 14507718861653, Int.negSucc 5175286665159,
    Int.negSucc 5259970397859, Int.ofNat 5433481655876, Int.negSucc 2731851397592, Int.ofNat 1617682894655, Int.ofNat 399370414507, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 21717724466243, Int.ofNat 43902945698335, Int.negSucc 41794157079051, Int.ofNat 40523227349308, Int.negSucc 36522306691061, Int.ofNat 33089965650200, Int.negSucc 26724626627576, Int.ofNat 20569674204534,
    Int.negSucc 11463615313764, Int.ofNat 2302839261150, Int.ofNat 9265602157568, Int.negSucc 20766880560785, Int.ofNat 33134713678239, Int.negSucc 44615463006450, Int.ofNat 54213323957712, Int.negSucc 61362557144138,
    Int.ofNat 63193266369147, Int.negSucc 60917863135902, Int.ofNat 50905836693330, Int.negSucc 36552708637357, Int.ofNat 15613722875003, Int.ofNat 6810001519779, Int.negSucc 29576350331849, Int.ofNat 47970620205803,
    Int.negSucc 57771603755920, Int.ofNat 57981138715809, Int.negSucc 45147322768128, Int.ofNat 23968711728937, Int.ofNat 3376198051551, Int.negSucc 29354709831180, Int.ofNat 46409320992960, Int.negSucc 51465240973728,
    Int.ofNat 39936574425560, Int.negSucc 17429348214267, Int.negSucc 9579313370389, Int.ofNat 33021414170121, Int.negSucc 41655925582067, Int.ofNat 35484893644230, Int.negSucc 15868496566777, Int.negSucc 9830527687111,
    Int.ofNat 27041928935509, Int.negSucc 32331205073264, Int.ofNat 22562230226384, Int.negSucc 1781714694822, Int.negSucc 15410039511558, Int.ofNat 23650262214681, Int.negSucc 20273732524324, Int.ofNat 5145524407958,
    Int.ofNat 10283226221379, Int.negSucc 17076068688606, Int.ofNat 14451409831772, Int.negSucc 4323679772062, Int.negSucc 9500645277492, Int.ofNat 15726421734350, Int.negSucc 7678257126193, Int.negSucc 3704810736864,
    Int.ofNat 5586144812921, Int.negSucc 3997696771841, Int.ofNat 2169165699652, Int.ofNat 544596019783, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6274607535578, Int.ofNat 12683164940876, Int.negSucc 14782748579699, Int.ofNat 17075887242494, Int.negSucc 21356050352328, Int.ofNat 25570865974948, Int.negSucc 31711787137958, Int.ofNat 37248838237148,
    Int.negSucc 44376142428552, Int.ofNat 49977232474594, Int.negSucc 56336640845170, Int.ofNat 59865708297646, Int.negSucc 62725902970158, Int.ofNat 61365856586755, Int.negSucc 57584189465098, Int.ofNat 48871264209788,
    Int.negSucc 36515690120362, Int.ofNat 20343689323866, Int.negSucc 1152504692049, Int.negSucc 18071779097188, Int.ofNat 36936966651393, Int.negSucc 50155019960771, Int.ofNat 57844711601578, Int.negSucc 55677161449959,
    Int.ofNat 44680875470279, Int.negSucc 25740078961205, Int.ofNat 992084846035, Int.ofNat 22341458838155, Int.negSucc 41903621720798, Int.ofNat 49786956504877, Int.negSucc 45421968890575, Int.ofNat 29455814256270,
    Int.negSucc 4396887163442, Int.negSucc 19012761667072, Int.ofNat 36835082573885, Int.negSucc 40905187293732, Int.ofNat 29859102536217, Int.negSucc 10674667940905, Int.negSucc 13050592824804, Int.ofNat 28599454769711,
    Int.negSucc 30743616563397, Int.ofNat 21426964797159, Int.negSucc 1989361014384, Int.negSucc 15987605163386, Int.ofNat 23650262214681, Int.negSucc 20743216109202, Int.ofNat 7350265160509, Int.ofNat 9678200538820,
    Int.negSucc 18432926005207, Int.ofNat 15114883601334, Int.negSucc 5240961836963, Int.negSucc 7584567523706, Int.ofNat 15347161712342, Int.negSucc 9812290761319, Int.negSucc 1325137226002, Int.ofNat 5436234886132,
    Int.negSucc 5490095139626, Int.ofNat 2795813568440, Int.ofNat 714025892605, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 28112819531888, Int.negSucc 56606062186086, Int.ofNat 57042094707355, Int.negSucc 58076299240130, Int.ofNat 59046204049044, Int.negSucc 60111665420462, Int.ofNat 60860165338923, Int.negSucc 60844038377854,
    Int.ofNat 60133602271872, Int.negSucc 57499652821941, Int.ofNat 53763743361300, Int.negSucc 46904771072099, Int.ofNat 38760269762397, Int.negSucc 26817223950471, Int.ofNat 14052134174607, Int.ofNat 1842940890067,
    Int.negSucc 17040537997509, Int.ofNat 32690568880219, Int.negSucc 45132834359307, Int.ofNat 53659197176061, Int.negSucc 56573569068058, Int.ofNat 51612312127317, Int.negSucc 40871639741552, Int.ofNat 22215288644567,
    Int.negSucc 1639574089507, Int.negSucc 20658684407830, Int.ofNat 38070723423073, Int.negSucc 47524132549118, Int.ofNat 47485033587356, Int.negSucc 34814214060145, Int.ofNat 15912607620048, Int.ofNat 8087297017271,
    Int.negSucc 28222360466640, Int.ofNat 38796065063907, Int.negSucc 38554582582145, Int.ofNat 24052296978834, Int.negSucc 3867776391033, Int.negSucc 16702573686741, Int.ofNat 30640332958953, Int.negSucc 30245555077796,
    Int.ofNat 18972877716388, Int.negSucc 771656299957, Int.negSucc 17524809017057, Int.ofNat 25050449149548, Int.negSucc 20273732524324, Int.ofNat 7350265160509, Int.ofNat 9486348979176, Int.negSucc 19540509686877,
    Int.ofNat 15380116592486, Int.negSucc 4960999554504, Int.negSucc 5978096180763, Int.ofNat 13842311594972, Int.negSucc 11428482694658, Int.ofNat 1570696220661, Int.ofNat 5028847580016, Int.negSucc 7112503575284,
    Int.ofNat 3464377682632, Int.ofNat 900293516763, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 24880847529475, Int.ofNat 50240124545485, Int.negSucc 48598200822713, Int.ofNat 47805563815056, Int.negSucc 44762761426142, Int.ofNat 42259309841832, Int.negSucc 37326646477970, Int.ofNat 32474280939387,
    Int.negSucc 25145925482052, Int.ofNat 17420175820559, Int.negSucc 7600184795893, Int.negSucc 2876090388675, Int.ofNat 14276360996078, Int.negSucc 26062930877733, Int.ofNat 36584923582387, Int.negSucc 46479597118037,
    Int.ofNat 52171240351326, Int.negSucc 55670759655114, Int.ofNat 52433989841768, Int.negSucc 45770399971008, Int.ofNat 32229131039281, Int.negSucc 15760317626520, Int.negSucc 3621792044172, Int.ofNat 22786969854131,
    Int.negSucc 37494239546816, Int.ofNat 47326868461942, Int.negSucc 46539092634704, Int.ofNat 38380653932859, Int.negSucc 21023041346056, Int.negSucc 293443305334, Int.ofNat 20360348094795, Int.negSucc 36034783549784,
    Int.ofNat 39746966903596, Int.negSucc 33415253100806, Int.ofNat 16887631635256, Int.ofNat 4683186557442, Int.negSucc 22216565536462, Int.ofNat 32227305845564, Int.negSucc 29444728192923, Int.ofNat 14837840893865,
    Int.ofNat 3151367031117, Int.negSucc 19521659342804, Int.ofNat 26291992573169, Int.negSucc 18928314031626, Int.ofNat 5145524407958, Int.ofNat 9678200538820, Int.negSucc 19540509686877, Int.ofNat 15446568841208,
    Int.negSucc 4460895461684, Int.negSucc 4935683491920, Int.ofNat 12058084420555, Int.negSucc 12500602418591, Int.ofNat 4491501958144, Int.ofNat 4471429854436, Int.negSucc 8721937052178, Int.ofNat 4127769153775,
    Int.ofNat 1091845328840, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r2_e0_p6 : List (List Int) := [
  [
    Int.ofNat 912484469159, Int.negSucc 1921833082942, Int.negSucc 170082457732, Int.ofNat 2012251306141, Int.negSucc 6122280136328, Int.ofNat 9787815092354, Int.negSucc 15789227730235, Int.ofNat 20940802594741,
    Int.negSucc 28309265301236, Int.ofNat 34128104094662, Int.negSucc 41628707822106, Int.ofNat 46567742766329, Int.negSucc 52054855486411, Int.ofNat 53836810015411, Int.negSucc 54489531060700, Int.ofNat 50680066766077,
    Int.negSucc 44039577950171, Int.ofNat 33416993942030, Int.negSucc 19281895184140, Int.ofNat 3678756980435, Int.ofNat 13950124441487, Int.negSucc 28625468107080, Int.ofNat 41479383512566, Int.negSucc 47002321469531,
    Int.ofNat 46417727350790, Int.negSucc 37663008213059, Int.ofNat 21898720235884, Int.negSucc 3107302528139, Int.negSucc 17432201062469, Int.ofNat 32255417102616, Int.negSucc 40082158762923, Int.ofNat 37479912630614,
    Int.negSucc 24374925119703, Int.ofNat 6238829984755, Int.ofNat 14110907533669, Int.negSucc 28459053508902, Int.ofNat 32092601568459, Int.negSucc 25884293817921, Int.ofNat 9132310518693, Int.ofNat 9036918653740,
    Int.negSucc 21399535061698, Int.ofNat 25755402248249, Int.negSucc 16860827359310, Int.ofNat 1936867666643, Int.ofNat 10283226221379, Int.negSucc 18432926005207, Int.ofNat 15380116592486, Int.negSucc 4460895461684,
    Int.negSucc 4577505483702, Int.ofNat 10883736250908, Int.negSucc 13089119971834, Int.ofNat 6869186580593, Int.ofNat 3911623398270, Int.negSucc 10146881769624, Int.ofNat 4729735488701, Int.ofNat 1273819550313,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22399147317725, Int.negSucc 45522342464989, Int.ofNat 45819824515296, Int.negSucc 47429599042474, Int.ofNat 48544004008406, Int.negSucc 50543387059671, Int.ofNat 51897253541132, Int.negSucc 53377405261767,
    Int.ofNat 53977883517469, Int.negSucc 53616850957412, Int.ofNat 52110080828111, Int.negSucc 48372007469279, Int.ofNat 43352629992403, Int.negSucc 35052502228952, Int.ofNat 25761803870387, Int.negSucc 13039747164347,
    Int.ofNat 382021879184, Int.ofNat 14233285801914, Int.negSucc 26867975389150, Int.ofNat 38184175925316, Int.negSucc 45301009170756, Int.ofNat 47163703107373, Int.negSucc 43716744834975, Int.ofNat 33093078733903,
    Int.negSucc 18815613033873, Int.ofNat 250374801322, Int.ofNat 17256056322071, Int.negSucc 31540983930880, Int.ofNat 39598763735238, Int.negSucc 37783028464707, Int.ofNat 28719540939593, Int.negSucc 11713905650605,
    Int.negSucc 7114657065191, Int.ofNat 22564139849554, Int.negSucc 32097615649908, Int.ofNat 29343795519440, Int.negSucc 18783552615154, Int.ofNat 2440982321544, Int.ofNat 14666277034438, Int.negSucc 22739815205078,
    Int.ofNat 23213547344528, Int.negSucc 14208050325374, Int.negSucc 929189805807, Int.ofNat 11372024849144, Int.negSucc 17076068688606, Int.ofNat 15114883601334, Int.negSucc 4960999554504, Int.negSucc 4935683491920,
    Int.ofNat 10883736250908, Int.negSucc 13273591561926, Int.ofNat 8204116737052, Int.ofNat 3500097223860, Int.negSucc 11215638057441, Int.ofNat 5212361558976, Int.ofNat 1429797454433, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23836611083395, Int.ofNat 48133131029467, Int.negSucc 46897868606116, Int.ofNat 46507183026933, Int.negSucc 44266183346990, Int.ofNat 42649660513065, Int.negSucc 38933709714015, Int.ofNat 35505212429101,
    Int.negSucc 29775870187067, Int.ofNat 23958956119267, Int.negSucc 15928974730250, Int.ofNat 7557279952721, Int.ofNat 2333124244923, Int.negSucc 12467073059880, Int.ofNat 22555111665415, Int.negSucc 32227221071850,
    Int.ofNat 39484085509005, Int.negSucc 45127115831406, Int.ofNat 45917750151788, Int.negSucc 43859066982654, Int.ofNat 35949966037526, Int.negSucc 24928851323589, Int.ofNat 10140265589838, Int.ofNat 6047915845858,
    Int.negSucc 20636126511562, Int.ofNat 33037463724594, Int.negSucc 38015763528651, Int.ofNat 37440573888347, Int.negSucc 28355778996666, Int.ofNat 13873282034113, Int.ofNat 2497408500109, Int.negSucc 19161239054368,
    Int.ofNat 28113332052415, Int.negSucc 30857078216794, Int.ofNat 23881587763799, Int.negSucc 9819365260246, Int.negSucc 4525116395344, Int.ofNat 18414129231539, Int.negSucc 23337665239320, Int.ofNat 19775796735647,
    Int.negSucc 10948123084060, Int.negSucc 3098112882640, Int.ofNat 12982593677628, Int.negSucc 16463064083522, Int.ofNat 14451409831772, Int.negSucc 5240961836963, Int.negSucc 5978096180763, Int.ofNat 12058084420555,
    Int.negSucc 13089119971834, Int.ofNat 8204116737052, Int.ofNat 3349095038236, Int.negSucc 11789009202352, Int.ofNat 5525103252515, Int.ofNat 1544181250788, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3393415442766, Int.negSucc 6754664431243, Int.ofNat 5171124451925, Int.negSucc 3568178057057, Int.ofNat 324972585067, Int.ofNat 2781349270081, Int.negSucc 7639813825234, Int.ofNat 12035734216436,
    Int.negSucc 18186218418995, Int.ofNat 23310346024900, Int.negSucc 29898300004617, Int.ofNat 34637533326966, Int.negSucc 40082174226771, Int.ofNat 42724372465248, Int.negSucc 44810153315219, Int.ofNat 43390165647618,
    Int.negSucc 39930149244428, Int.ofNat 33155828868922, Int.negSucc 23345617475950, Int.ofNat 11953165098312, Int.ofNat 2024529976905, Int.negSucc 14287964625217, Int.ofNat 26684998731952, Int.negSucc 33812121486532,
    Int.ofNat 37412611713491, Int.negSucc 34508899232855, Int.ofNat 25723575867752, Int.negSucc 13652123686463, Int.negSucc 2485686004466, Int.ofNat 15412122391802, Int.negSucc 26337994207875, Int.ofNat 29602100078921,
    Int.negSucc 25389405756482, Int.ofNat 16152406078923, Int.negSucc 1159802478515, Int.negSucc 11237210422193, Int.ofNat 20429634178992, Int.negSucc 22981380981126, Int.ofNat 16457944803001, Int.negSucc 6855786800899,
    Int.negSucc 5378839678331, Int.ofNat 14975750603514, Int.negSucc 16839845997333, Int.ofNat 13079950609777, Int.negSucc 4323679772062, Int.negSucc 7584567523706, Int.ofNat 13842311594972, Int.negSucc 12500602418591,
    Int.ofNat 6869186580593, Int.ofNat 3500097223860, Int.negSucc 11789009202352, Int.ofNat 5633438610407, Int.ofNat 1604737378270, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 16749487523399, Int.negSucc 34267897084519, Int.ofNat 34357533935626, Int.negSucc 35877398709655, Int.ofNat 36690290074039, Int.negSucc 38591160872015, Int.ofNat 39728562329999, Int.negSucc 41332878182581,
    Int.ofNat 42099780091893, Int.negSucc 42409506199260, Int.ofNat 41839680510281, Int.negSucc 39658864168173, Int.ofNat 36702190582623, Int.negSucc 31015298714560, Int.ofNat 24980501115476, Int.negSucc 15635207231161,
    Int.ofNat 6862137026912, Int.ofNat 4626479474028, Int.negSucc 14156463864941, Int.ofNat 24239749864484, Int.negSucc 30964914757474, Int.ofNat 34960858510094, Int.negSucc 35120279861392, Int.ofNat 29835231587533,
    Int.negSucc 22116779222499, Int.ofNat 9191830599285, Int.ofNat 2895603889272, Int.negSucc 15843587425843, Int.ofNat 24582669217318, Int.negSucc 28073880668433, Int.ofNat 26620370568210, Int.negSucc 17600658053689,
    Int.ofNat 6677882239919, Int.ofNat 6588672303699, Int.negSucc 17202836987875, Int.ofNat 21639528154979, Int.negSucc 21162691353833, Int.ofNat 12939638470038, Int.negSucc 1695420418488, Int.negSucc 8779998355327,
    Int.ofNat 16887087106566, Int.negSucc 17354486596521, Int.ofNat 10680550828091, Int.negSucc 1618308793083, Int.negSucc 9500645277492, Int.ofNat 15347161712342, Int.negSucc 11428482694658, Int.ofNat 4491501958144,
    Int.ofNat 3911623398270, Int.negSucc 11215638057441, Int.ofNat 5525103252515, Int.ofNat 1604737378270, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 18588496637606, Int.ofNat 37890397787739, Int.negSucc 36675917801626, Int.ofNat 36866261675428, Int.negSucc 34953935525602, Int.ofNat 34379380732073, Int.negSucc 31401363850141, Int.ofNat 29650494733359,
    Int.negSucc 25184300527412, Int.ofNat 21807548442256, Int.negSucc 15594961442964, Int.ofNat 10351217305309, Int.negSucc 2626723927780, Int.negSucc 4162385403340, Int.ofNat 12315900765976, Int.negSucc 19420163192734,
    Int.ofNat 25920332547438, Int.negSucc 31136362094396, Int.ofNat 33314941429811, Int.negSucc 34048911028620, Int.ofNat 29899412455492, Int.negSucc 24577440120634, Int.ofNat 14569880551352, Int.negSucc 4412902650773,
    Int.negSucc 7314757094379, Int.ofNat 17516857639628, Int.negSucc 24347260182505, Int.ofNat 28115557686069, Int.negSucc 25199087740704, Int.ofNat 19065931710644, Int.negSucc 8184408342319, Int.negSucc 3849815826598,
    Int.ofNat 13918256074274, Int.negSucc 21477818158814, Int.ofNat 21859153529324, Int.negSucc 17120422623044, Int.ofNat 7863126856299, Int.ofNat 4378026819897, Int.negSucc 13263663484340, Int.ofNat 17920889899174,
    Int.negSucc 16525674391884, Int.ofNat 7104046055203, Int.ofNat 2643040806921, Int.negSucc 11325216773718, Int.ofNat 15726421734350, Int.negSucc 9812290761319, Int.ofNat 1570696220661, Int.ofNat 4471429854436,
    Int.negSucc 10146881769624, Int.ofNat 5212361558976, Int.ofNat 1544181250788, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4185951620787, Int.negSucc 7710896984474, Int.ofNat 7217926959374, Int.negSucc 5455711833240, Int.ofNat 3739117574590, Int.negSucc 933901112124, Int.negSucc 2043263991970, Int.ofNat 5739172689509,
    Int.negSucc 9859739086667, Int.ofNat 14061046186934, Int.negSucc 18878874515536, Int.ofNat 22824462041349, Int.negSucc 27399554713915, Int.ofNat 29904632729218, Int.negSucc 32781086230085, Int.ofNat 32433785063335,
    Int.negSucc 31947771834840, Int.ofNat 27680260107311, Int.negSucc 22732302393490, Int.ofNat 14712221672961, Int.negSucc 5865516851310, Int.negSucc 3727960105113, Int.ofNat 13457924043271, Int.negSucc 20594585596111,
    Int.ofNat 26311441418805, Int.negSucc 26917075947541, Int.ofNat 24500646291633, Int.negSucc 17515693373419, Int.ofNat 7453020049548, Int.ofNat 3021912714822, Int.negSucc 13864116747585, Int.ofNat 20187768206939,
    Int.negSucc 22518496622811, Int.ofNat 19342234883022, Int.negSucc 10410426299764, Int.ofNat 445544907255, Int.ofNat 10487803659387, Int.negSucc 17323061207093, Int.ofNat 17193309665765, Int.negSucc 13212987537374,
    Int.ofNat 2554769013305, Int.ofNat 7424584270227, Int.negSucc 12575423694120, Int.ofNat 14507718861653, Int.negSucc 7678257126193, Int.negSucc 1325137226002, Int.ofNat 5028847580016, Int.negSucc 8721937052178,
    Int.ofNat 4729735488701, Int.ofNat 1429797454433, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 11767738815576, Int.negSucc 24424321451162, Int.ofNat 24214081281686, Int.negSucc 25752307250671, Int.ofNat 26090509209464, Int.negSucc 28070340186792, Int.ofNat 28656300364561, Int.negSucc 30648027425728,
    Int.ofNat 30988345580204, Int.negSucc 32307264130960, Int.ofNat 31727484170879, Int.negSucc 31477576395820, Int.ofNat 29234044167629, Int.negSucc 26516439393586, Int.ofNat 22071202626142, Int.negSucc 16420231369853,
    Int.ofNat 9877185820856, Int.negSucc 1863694457166, Int.negSucc 5589173873235, Int.ofNat 13888268933364, Int.negSucc 19889078345311, Int.ofNat 25111407894006, Int.negSucc 26830018381095, Int.ofNat 25764920752652,
    Int.negSucc 21540360385097, Int.ofNat 13605540164937, Int.negSucc 4821311759328, Int.negSucc 5979694798101, Int.ofNat 14409152572332, Int.negSucc 20628047152984, Int.ofNat 22714131543492, Int.negSucc 18925187222154,
    Int.ofNat 12491418590164, Int.negSucc 1664612175645, Int.negSucc 8153236432187, Int.ofNat 15122560742504, Int.negSucc 18789782315224, Int.ofNat 14164440991368, Int.negSucc 7423032480001, Int.negSucc 2347858696539,
    Int.ofNat 11335047548378, Int.negSucc 12823524827747, Int.ofNat 11749928138755, Int.negSucc 5175286665159, Int.negSucc 3704810736864, Int.ofNat 5436234886132, Int.negSucc 7112503575284, Int.ofNat 4127769153775,
    Int.ofNat 1273819550313, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r2_e0_M : List (List Int) := bx_HH_3_r2_e0_p0 ++ bx_HH_3_r2_e0_p1 ++ bx_HH_3_r2_e0_p2 ++ bx_HH_3_r2_e0_p3 ++ bx_HH_3_r2_e0_p4 ++ bx_HH_3_r2_e0_p5 ++ bx_HH_3_r2_e0_p6
private def bx_HH_3_r2_e0 : List (List Int) × Nat := (bx_HH_3_r2_e0_M, 9537037935527792)
private def bx_HH_3_r2 : List (List (List Int) × Nat) := [bx_HH_3_r2_e0]

private def bx_HH_3_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 6669345789703284455, Int.ofNat 11953560225198125346, Int.negSucc 8341032567402293312, Int.ofNat 3862557915335705468, Int.negSucc 47389227488535713, Int.negSucc 2083529453793603899, Int.ofNat 2371521908794176475, Int.negSucc 1413971138929090003,
    Int.ofNat 125130053060580016, Int.ofNat 752032100605303154, Int.negSucc 927306922460233374, Int.ofNat 548149175324774962, Int.ofNat 22348668739664382, Int.negSucc 458965189493197380, Int.ofNat 619026577297420339, Int.negSucc 541309956087875916,
    Int.ofNat 353724432219324801, Int.negSucc 174103937256627255, Int.ofNat 59476618639820262, Int.negSucc 9629663035772114, Int.negSucc 2122097140971071, Int.ofNat 977701877957532, Int.ofNat 601359342532846, Int.negSucc 407135949872982,
    Int.negSucc 160104856813095, Int.ofNat 224475151174988, Int.negSucc 1732738254481, Int.negSucc 99002444318917, Int.ofNat 26669973795641, Int.ofNat 51195802370248, Int.negSucc 44986601137031, Int.negSucc 1517774731972,
    Int.ofNat 20544582899053, Int.negSucc 8571165914850, Int.negSucc 1433893738901, Int.negSucc 3149978821766, Int.ofNat 10886221730645, Int.negSucc 6649211941365, Int.negSucc 5115885130228, Int.ofNat 10709098164963,
    Int.negSucc 8138923154377, Int.ofNat 1713515393424, Int.ofNat 2769679012148, Int.negSucc 3894443203641, Int.ofNat 5399601346066, Int.negSucc 5593010095803, Int.ofNat 769966906377, Int.ofNat 5739527016623,
    Int.negSucc 8583223203673, Int.ofNat 4898668444267, Int.ofNat 4159769961728, Int.negSucc 9944214684545, Int.ofNat 5633699647899, Int.ofNat 3180818350473, Int.negSucc 7851685008018, Int.ofNat 5626273664477,
    Int.ofNat 1301492264701, Int.negSucc 6930231514875, Int.ofNat 5528744382624, Int.ofNat 1542784561594, Int.negSucc 6420530607575, Int.ofNat 3660461003588, Int.ofNat 2494625023706, Int.negSucc 4447298207971,
    Int.ofNat 1326422922670, Int.ofNat 1729897477977, Int.negSucc 2041363192490, Int.ofNat 903166632719, Int.ofNat 347272010085, Int.negSucc 1289975236108, Int.ofNat 576900495294, Int.negSucc 97108165377,
    Int.negSucc 12181164798, Int.ofNat 404275594404, Int.negSucc 80766440789, Int.ofNat 182428051651, Int.negSucc 23676321962, Int.ofNat 37322089993, Int.negSucc 3377563185, Int.ofNat 4430742717
],
  [
    Int.ofNat 11953560225198125346, Int.negSucc 21317597489367255096, Int.ofNat 14581421275375740618, Int.negSucc 6282954566743855114, Int.negSucc 688971531771458376, Int.ofNat 4432140324821935055, Int.negSucc 4697492138389228740, Int.ofNat 2669802043363779272,
    Int.negSucc 113596977803408806, Int.negSucc 1564537503898004296, Int.ofNat 1845765992630947817, Int.negSucc 1053563719661156062, Int.negSucc 86835468199164164, Int.ofNat 941248816782404262, Int.negSucc 1241285777632369260, Int.ofNat 1073906271324891012,
    Int.negSucc 695978148118756616, Int.ofNat 339504989356985826, Int.negSucc 114335922281258686, Int.ofNat 17609918597894336, Int.ofNat 4519639711025248, Int.negSucc 1891815471088828, Int.negSucc 1235198614551474, Int.ofNat 798069637315178,
    Int.ofNat 333679186756981, Int.negSucc 446644574910278, Int.negSucc 1912860778513, Int.ofNat 197574244960068, Int.negSucc 50070851462277, Int.negSucc 103831252486854, Int.ofNat 88683416460689, Int.ofNat 4964680407383,
    Int.negSucc 42116321716325, Int.ofNat 17542215651639, Int.ofNat 2974761504349, Int.ofNat 5946196075668, Int.negSucc 20804973631832, Int.ofNat 12301300252713, Int.ofNat 10590836355205, Int.negSucc 20921924622149,
    Int.ofNat 15080748263859, Int.negSucc 2732244539288, Int.negSucc 5550360971041, Int.ofNat 6890225370504, Int.negSucc 9922102632712, Int.ofNat 11105014832546, Int.negSucc 2103254453784, Int.negSucc 10544809366605,
    Int.ofNat 17124745750218, Int.negSucc 10568899395607, Int.negSucc 7749602312228, Int.ofNat 19963142811400, Int.negSucc 12304822187929, Int.negSucc 6087831231395, Int.ofNat 16593140213594, Int.negSucc 11865155722380,
    Int.negSucc 3002605170399, Int.ofNat 14936263245069, Int.negSucc 10996651676276, Int.negSucc 4543792290137, Int.ofNat 12617769378764, Int.negSucc 6037133396799, Int.negSucc 4568941878997, Int.ofNat 7935646577671,
    Int.negSucc 3396118877976, Int.negSucc 3033910338507, Int.ofNat 4957648913606, Int.negSucc 1725137012924, Int.negSucc 1598403852839, Int.ofNat 1552779018780, Int.negSucc 1588906044712, Int.ofNat 438863429430,
    Int.ofNat 645265340320, Int.negSucc 180115571381, Int.ofNat 617463436178, Int.negSucc 97729288938, Int.ofNat 177254287050, Int.negSucc 19096299908, Int.ofNat 27125315938, Int.negSucc 2066728614
],
  [
    Int.negSucc 8341032567402293312, Int.ofNat 14581421275375740618, Int.negSucc 9164743673492886633, Int.ofNat 2634984894955677937, Int.ofNat 2583995267914376115, Int.negSucc 4968763028910761871, Int.ofNat 4449320770678660321, Int.negSucc 2173100112060205730,
    Int.negSucc 279032337286562912, Int.ofNat 1721771197925534822, Int.negSucc 1803516466496781925, Int.ofNat 920607308755903380, Int.ofNat 210931715516292125, Int.negSucc 1006734248942795152, Int.ofNat 1247528687062161161, Int.negSucc 1046266070208177657,
    Int.ofNat 661548784315655528, Int.negSucc 313993625934578162, Int.ofNat 101070177793024330, Int.negSucc 13003770177213494, Int.negSucc 5219280985391301, Int.ofNat 1681363835649507, Int.ofNat 1324986189993148, Int.negSucc 746059821428205,
    Int.negSucc 372072805802252, Int.ofNat 435526620448557, Int.ofNat 21312170409127, Int.negSucc 199788517922419, Int.ofNat 42575465539606, Int.ofNat 107176234668875, Int.negSucc 86346671177589, Int.negSucc 7254895856752,
    Int.ofNat 41482213774489, Int.negSucc 15775935368468, Int.negSucc 3208846877096, Int.negSucc 6979378647424, Int.ofNat 21948974132875, Int.negSucc 12449888477676, Int.negSucc 11106065651901, Int.ofNat 21533322276303,
    Int.negSucc 15823104306683, Int.ofNat 2923833000632, Int.ofNat 5768464450720, Int.negSucc 7890554818019, Int.ofNat 10894993361725, Int.negSucc 11012268009853, Int.ofNat 1069285460599, Int.ofNat 11888160420566,
    Int.negSucc 17166948282951, Int.ofNat 9289697132158, Int.ofNat 8930180767596, Int.negSucc 19977747405870, Int.ofNat 10766419025744, Int.ofNat 6906881274560, Int.negSucc 15810357506610, Int.ofNat 10896261049246,
    Int.ofNat 3081581296678, Int.negSucc 14000709459677, Int.ofNat 10721625738780, Int.ofNat 3485813547849, Int.negSucc 12865950233595, Int.ofNat 7039172642295, Int.ofNat 5214617466356, Int.negSucc 8875980177830,
    Int.ofNat 2481446518525, Int.ofNat 3588314460441, Int.negSucc 4062896486109, Int.ofNat 1708481731610, Int.ofNat 742748667695, Int.negSucc 2579812822823, Int.ofNat 1137887910740, Int.negSucc 162749128148,
    Int.negSucc 32959260164, Int.ofNat 808170340808, Int.negSucc 160419553438, Int.ofNat 358986647980, Int.negSucc 46317999332, Int.ofNat 72694453090, Int.negSucc 6536798533, Int.ofNat 8550250762
],
  [
    Int.ofNat 3862557915335705468, Int.negSucc 6282954566743855114, Int.ofNat 2634984894955677937, Int.ofNat 1549538060860986718, Int.negSucc 4490845493704678280, Int.ofNat 5178270525927648737, Int.negSucc 3765604499439043360, Int.ofNat 1318844012516572634,
    Int.ofNat 860120849693026331, Int.negSucc 1903311754833608521, Int.ofNat 1685533214797021529, Int.negSucc 687300413840597143, Int.negSucc 408059061148947253, Int.ofNat 1100725273943307191, Int.negSucc 1246933180670281047, Int.ofNat 995775617625356927,
    Int.negSucc 604444092584556679, Int.ofNat 273566329766088038, Int.negSucc 80892604974884834, Int.ofNat 6421554515955848, Int.ofNat 5988153112311548, Int.negSucc 1268551930576024, Int.negSucc 1455873492467629, Int.ofNat 650499289854709,
    Int.ofNat 432144723580045, Int.negSucc 415173776813368, Int.negSucc 50783256037819, Int.ofNat 199149303858622, Int.negSucc 28144797705756, Int.negSucc 112722434329420, Int.ofNat 81054674425647, Int.ofNat 13211705243001,
    Int.negSucc 42648886685807, Int.ofNat 14833666521240, Int.ofNat 3492206017352, Int.ofNat 7383785847667, Int.negSucc 21108890844624, Int.ofNat 10514541345427, Int.ofNat 12379426394889, Int.negSucc 21163824040343,
    Int.ofNat 14150273800076, Int.negSucc 1678997282830, Int.negSucc 6065331819548, Int.ofNat 7128668575667, Int.negSucc 10063998686887, Int.ofNat 10668316703607, Int.negSucc 1107583652461, Int.negSucc 11320819313139,
    Int.ofNat 17016476446534, Int.negSucc 9503710454768, Int.negSucc 8920300093750, Int.ofNat 20035152154856, Int.negSucc 11270798007912, Int.negSucc 7090728459031, Int.ofNat 16740895020064, Int.negSucc 11178176129534,
    Int.negSucc 3891782688575, Int.ofNat 15204334979879, Int.negSucc 10393668124293, Int.negSucc 5343371136658, Int.ofNat 12736214681912, Int.negSucc 5444327898440, Int.negSucc 5082333905453, Int.ofNat 7848879245993,
    Int.negSucc 3006609670530, Int.negSucc 3235274738650, Int.ofNat 4900684285460, Int.negSucc 1581684918781, Int.negSucc 1724530163263, Int.ofNat 1564232330173, Int.negSucc 1519847082007, Int.ofNat 405881818982,
    Int.ofNat 672235325569, Int.negSucc 183607634211, Int.ofNat 605323336372, Int.negSucc 94686580829, Int.ofNat 169720281921, Int.negSucc 18063021966, Int.ofNat 25480592801, Int.negSucc 1915118376
],
  [
    Int.negSucc 47389227488535713, Int.negSucc 688971531771458376, Int.ofNat 2583995267914376115, Int.negSucc 4490845493704678280, Int.ofNat 5305544616714372629, Int.negSucc 4533618432351380919, Int.ofNat 2519607513973122269, Int.negSucc 190646391003604434,
    Int.negSucc 1487340750042880846, Int.ofNat 1996908652960199888, Int.negSucc 1438713064198878512, Int.ofNat 349627597134275530, Int.ofNat 657938137462268209, Int.negSucc 1200320584216949104, Int.ofNat 1225039474994028962, Int.negSucc 917768252591032783,
    Int.ofNat 526134542842042611, Int.negSucc 221602186944636072, Int.ofNat 56546048584668965, Int.ofNat 714244257606986, Int.negSucc 6372796952371081, Int.ofNat 617931463538195, Int.ofNat 1586674992779157, Int.negSucc 499796575856769,
    Int.negSucc 505281939135762, Int.ofNat 377575262894413, Int.ofNat 92195602794356, Int.negSucc 197273133663301, Int.ofNat 9160636448030, Int.ofNat 118472731785917, Int.negSucc 73753257220347, Int.negSucc 19226208222377,
    Int.ofNat 41634272644324, Int.negSucc 11581290577271, Int.negSucc 3866189289470, Int.negSucc 9088044092736, Int.ofNat 22209870424355, Int.negSucc 9734619512310, Int.negSucc 13606989234988, Int.ofNat 21669541307471,
    Int.negSucc 14361742299870, Int.ofNat 1444642345537, Int.ofNat 6397583440613, Int.negSucc 8169531576205, Int.ofNat 11136333006812, Int.negSucc 10415173674225, Int.negSucc 364788627449, Int.ofNat 13045015320502,
    Int.negSucc 17053378979303, Int.ofNat 7701731221528, Int.ofNat 10702512524174, Int.negSucc 20116011989056, Int.ofNat 9201464374943, Int.ofNat 8492448804445, Int.negSucc 16037437932749, Int.ofNat 9770842265138,
    Int.ofNat 4494930106110, Int.negSucc 14342913956294, Int.ofNat 9658813353442, Int.ofNat 4661909283758, Int.negSucc 12870998071685, Int.ofNat 6162850580621, Int.ofNat 5857837166893, Int.negSucc 8777136166643,
    Int.ofNat 1961876800494, Int.ofNat 3953266489179, Int.negSucc 3987733312479, Int.ofNat 1411830338384, Int.ofNat 881539134561, Int.negSucc 2570913558421, Int.ofNat 1088244317403, Int.negSucc 70125927828,
    Int.negSucc 57521320714, Int.ofNat 805420533032, Int.negSucc 156814645869, Int.ofNat 341562525802, Int.negSucc 43293385166, Int.ofNat 67074724942, Int.negSucc 5915725318, Int.ofNat 7671491186
],
  [
    Int.negSucc 2083529453793603899, Int.ofNat 4432140324821935055, Int.negSucc 4968763028910761871, Int.ofNat 5178270525927648737, Int.negSucc 4533618432351380919, Int.ofNat 2949520843734648449, Int.negSucc 870289805207192369, Int.negSucc 970840709778286289,
    Int.ofNat 1953898371674928492, Int.negSucc 1881699450014051928, Int.ofNat 1026620792466651786, Int.ofNat 75118204945274391, Int.negSucc 924708454932688798, Int.ofNat 1275217993183848961, Int.negSucc 1166203943062876383, Int.ofNat 809400969051493900,
    Int.negSucc 430402576172957501, Int.ofNat 163074919352588357, Int.negSucc 31488953596608598, Int.negSucc 6824518228684161, Int.ofNat 5968890553497790, Int.ofNat 247537963738307, Int.negSucc 1659096772357623, Int.ofNat 286680692999940,
    Int.ofNat 578373363371909, Int.negSucc 319577370104549, Int.negSucc 139221470892852, Int.ofNat 186847827362870, Int.ofNat 16961754501274, Int.negSucc 124158833456092, Int.ofNat 62694815757875, Int.ofNat 28100418773926,
    Int.negSucc 41693271980169, Int.ofNat 9318459014114, Int.ofNat 3785529133179, Int.ofNat 10363906957818, Int.negSucc 21180732557910, Int.ofNat 6642448409282, Int.ofNat 15685127533813, Int.negSucc 21241234611100,
    Int.ofNat 12127783903882, Int.ofNat 346302789412, Int.negSucc 6980967431143, Int.ofNat 7569482488802, Int.negSucc 10268147968525, Int.ofNat 9645994780562, Int.ofNat 932432781862, Int.negSucc 12741124874999,
    Int.ofNat 16571202771620, Int.negSucc 7237923393260, Int.negSucc 11145719550596, Int.ofNat 19917422888250, Int.negSucc 9070147177643, Int.negSucc 8995551274706, Int.ofNat 16835590831967, Int.negSucc 9684912999435,
    Int.negSucc 5614193847249, Int.ofNat 15566712751622, Int.negSucc 9082990659461, Int.negSucc 6870815979039, Int.ofNat 12836277435036, Int.negSucc 4216207554927, Int.negSucc 6046204018179, Int.ofNat 7601516683047,
    Int.negSucc 2210959504541, Int.negSucc 3601404591756, Int.ofNat 4746657852078, Int.negSucc 1290982086122, Int.negSucc 1958809216017, Int.ofNat 1576215239323, Int.negSucc 1376944931688, Int.ofNat 341331642186,
    Int.ofNat 720876795617, Int.negSucc 189048364356, Int.ofNat 580249930576, Int.negSucc 88632113591, Int.ofNat 155273555560, Int.negSucc 16121325350, Int.ofNat 22434273121, Int.negSucc 1639947325
],
  [
    Int.ofNat 2371521908794176475, Int.negSucc 4697492138389228740, Int.ofNat 4449320770678660321, Int.negSucc 3765604499439043360, Int.ofNat 2519607513973122269, Int.negSucc 870289805207192369, Int.negSucc 747360447287656679, Int.ofNat 1826630878197910467,
    Int.negSucc 2056627462690234370, Int.ofNat 1481754442288935051, Int.negSucc 460304236719215352, Int.negSucc 537340242592697462, Int.ofNat 1157979715895007613, Int.negSucc 1293203464267021252, Int.ofNat 1058676252089616440, Int.negSucc 672501130294393156,
    Int.ofNat 324157652311134629, Int.negSucc 104274650892768747, Int.ofNat 9351760367648821, Int.ofNat 10571571665529720, Int.negSucc 4604782904265464, Int.negSucc 1198255994998807, Int.ofNat 1595571067611346, Int.negSucc 13390024611219,
    Int.negSucc 631585702282530, Int.ofNat 234056296041461, Int.ofNat 189585063845783, Int.negSucc 168350314145870, Int.negSucc 46376267269641, Int.ofNat 126357742347400, Int.negSucc 48376715182010, Int.negSucc 36062996567223,
    Int.ofNat 38699591431853, Int.negSucc 4690563135855, Int.negSucc 3712446944808, Int.negSucc 12654652905749, Int.ofNat 21693001181503, Int.negSucc 4752746526942, Int.negSucc 17275894895565, Int.ofNat 21213471611326,
    Int.negSucc 11663300124806, Int.negSucc 885693183124, Int.ofNat 7257485785779, Int.negSucc 8551761871250, Int.ofNat 11372300312694, Int.negSucc 9170664701959, Int.negSucc 2798171198706, Int.ofNat 14708714255583,
    Int.negSucc 16480128824955, Int.ofNat 4873473841710, Int.ofNat 13418047152325, Int.negSucc 19912524501511, Int.ofNat 6421370705428, Int.ofNat 10936386352521, Int.negSucc 16101267722076, Int.ofNat 7729952748846,
    Int.ofNat 6749539548169, Int.negSucc 14647194378418, Int.ofNat 7724543635281, Int.ofNat 6519474376512, Int.negSucc 12649780703009, Int.ofNat 4615106199210, Int.ofNat 6810879444149, Int.negSucc 8472751681434,
    Int.ofNat 1086648575900, Int.ofNat 4488467824303, Int.negSucc 3812701304476, Int.ofNat 911422348228, Int.ofNat 1092362467314, Int.negSucc 2528749479846, Int.ofNat 1000038346179, Int.ofNat 77607996629,
    Int.negSucc 94353265613, Int.ofNat 795788555975, Int.negSucc 150029764060, Int.ofNat 313230767468, Int.negSucc 38522938571, Int.ofNat 58448797511, Int.negSucc 4987431855, Int.ofNat 6377175193
],
  [
    Int.negSucc 1413971138929090003, Int.ofNat 2669802043363779272, Int.negSucc 2173100112060205730, Int.ofNat 1318844012516572634, Int.negSucc 190646391003604434, Int.negSucc 970840709778286289, Int.ofNat 1826630878197910467, Int.negSucc 2093069580123352882,
    Int.ofNat 1695241044743196930, Int.negSucc 817483966033372582, Int.negSucc 184836018462327722, Int.ofNat 957818542734850554, Int.negSucc 1302640065769850693, Int.ofNat 1229385625273668419, Int.negSucc 900188657074607199, Int.ofNat 515593529140101176,
    Int.negSucc 217317646397348348, Int.ofNat 51966957490181601, Int.ofNat 6793120589490890, Int.negSucc 11231847682972883, Int.ofNat 2437942255339232, Int.ofNat 2019067669988824, Int.negSucc 1335951507706463, Int.negSucc 294316725233244,
    Int.ofNat 640234943535079, Int.negSucc 122496386233753, Int.negSucc 232084534782236, Int.ofNat 134411976003887, Int.ofNat 80113480892689, Int.negSucc 124572719231065, Int.ofNat 30210667974950, Int.ofNat 44953897473384,
    Int.negSucc 35810940711788, Int.ofNat 1607179309266, Int.ofNat 2380101526727, Int.ofNat 14719126636614, Int.negSucc 19863748161442, Int.ofNat 323167964352, Int.ofNat 19785056713540, Int.negSucc 20377758492522,
    Int.ofNat 8812909184715, Int.ofNat 3115198288522, Int.negSucc 8076120100875, Int.ofNat 8143642655348, Int.negSucc 10352543809076, Int.ofNat 7756598579042, Int.ofNat 4047134385020, Int.negSucc 14487757763457,
    Int.ofNat 15341797719886, Int.negSucc 3576922253184, Int.negSucc 14120039351783, Int.ofNat 19094284482733, Int.negSucc 5510657463716, Int.negSucc 11545283926876, Int.ofNat 16479320431558, Int.negSucc 7192097660862,
    Int.negSucc 8011745325170, Int.ofNat 15669344760792, Int.negSucc 6893335271020, Int.negSucc 8942781165984, Int.ofNat 12645840617306, Int.negSucc 2302044261764, Int.negSucc 7312770909855, Int.ofNat 7056351838452,
    Int.negSucc 995845175878, Int.negSucc 4053652273021, Int.ofNat 4421471899708, Int.negSucc 851722643872, Int.negSucc 2262353789082, Int.ofNat 1568187054877, Int.negSucc 1153542862275, Int.ofNat 248847844007,
    Int.ofNat 780725175562, Int.negSucc 193624514913, Int.ofNat 541123623399, Int.negSucc 79711567552, Int.ofNat 135159189511, Int.negSucc 13508168983, Int.ofNat 18428763712, Int.negSucc 1290399998
]
]

private def bx_HH_3_r3_e0_p1 : List (List Int) := [
  [
    Int.ofNat 125130053060580016, Int.negSucc 113596977803408806, Int.negSucc 279032337286562912, Int.ofNat 860120849693026331, Int.negSucc 1487340750042880846, Int.ofNat 1953898371674928492, Int.negSucc 2056627462690234370, Int.ofNat 1695241044743196930,
    Int.negSucc 940490050361501609, Int.ofNat 19472282017971432, Int.ofNat 782407519418540844, Int.negSucc 1248670090879302990, Int.ofNat 1316393847375984701, Int.negSucc 1076498859584967063, Int.ofNat 701780204022832818, Int.negSucc 353827991978339025,
    Int.ofNat 121321027214294815, Int.negSucc 11993746839364355, Int.negSucc 15225552755244589, Int.ofNat 8967032279263320, Int.ofNat 33037469271133, Int.negSucc 2456220582680706, Int.ofNat 859494214586142, Int.ofNat 588058025766641,
    Int.negSucc 581471436741012, Int.negSucc 10193157887387, Int.ofNat 258752699832840, Int.negSucc 87410087859778, Int.negSucc 111122441078379, Int.ofNat 114312235781049, Int.negSucc 8820504617638, Int.negSucc 50971101754551,
    Int.ofNat 29217496833452, Int.ofNat 3410567035951, Int.negSucc 1012928377412, Int.negSucc 17103422843383, Int.ofNat 18893786995230, Int.ofNat 2748378719676, Int.negSucc 21089223453410, Int.ofNat 19244111798460,
    Int.negSucc 7552032688123, Int.negSucc 3769185987981, Int.ofNat 8095559846916, Int.negSucc 8922342474910, Int.ofNat 11310725118736, Int.negSucc 6930714760656, Int.negSucc 6183181946478, Int.ofNat 16390898156520,
    Int.negSucc 14888965313040, Int.ofNat 664639974329, Int.ofNat 16592016095354, Int.negSucc 18730844634522, Int.ofNat 2296813419518, Int.ofNat 13840723055671, Int.negSucc 15536965798703, Int.ofNat 4612908016171,
    Int.ofNat 9607219850876, Int.negSucc 14509845775277, Int.ofNat 4754114644119, Int.ofNat 8837681685297, Int.negSucc 11875028064183, Int.ofNat 2324773728880, Int.ofNat 7867472552238, Int.negSucc 7770871044326,
    Int.negSucc 128508123791, Int.ofNat 5071871201674, Int.negSucc 3473102707445, Int.ofNat 213112201637, Int.ofNat 1341470818656, Int.negSucc 2416261414808, Int.ofNat 868104425092, Int.ofNat 268310479233,
    Int.negSucc 137371411619, Int.ofNat 772813064671, Int.negSucc 139254214985, Int.ofNat 275340753638, Int.negSucc 32425257124, Int.ofNat 47836940620, Int.negSucc 3890965407, Int.ofNat 4880589709
],
  [
    Int.ofNat 752032100605303154, Int.negSucc 1564537503898004296, Int.ofNat 1721771197925534822, Int.negSucc 1903311754833608521, Int.ofNat 1996908652960199888, Int.negSucc 1881699450014051928, Int.ofNat 1481754442288935051, Int.negSucc 817483966033372582,
    Int.ofNat 19472282017971432, Int.ofNat 713980540437776264, Int.negSucc 1199349916780147260, Int.ofNat 1346172235794809723, Int.negSucc 1187859244906960076, Int.ofNat 851161844748651876, Int.negSucc 487233875585105463, Int.ofNat 206015301508880907,
    Int.negSucc 46400523827861013, Int.negSucc 12290256613131059, Int.ofNat 16109022419992079, Int.negSucc 4807178114755737, Int.negSucc 2131358889438378, Int.ofNat 2333908334870733, Int.negSucc 228941104634700, Int.negSucc 795522169173125,
    Int.ofNat 440817882317069, Int.ofNat 146375337469879, Int.negSucc 255843590158357, Int.ofNat 24819341659821, Int.ofNat 137748430504355, Int.negSucc 96351495379826, Int.negSucc 13864888701209, Int.ofNat 54770155912375,
    Int.negSucc 22215523514162, Int.negSucc 5721408620640, Int.negSucc 2446719621351, Int.ofNat 19269233007504, Int.negSucc 15452236702984, Int.negSucc 8321807267786, Int.ofNat 23257842624863, Int.negSucc 17600898848360,
    Int.ofNat 4210249627426, Int.ofNat 6168387075847, Int.negSucc 9057673717433, Int.ofNat 8741812938478, Int.negSucc 9990429679212, Int.ofNat 4646570656337, Int.ofNat 8103067066268, Int.negSucc 15969593230106,
    Int.ofNat 12720754689521, Int.ofNat 1562829813491, Int.negSucc 17223316889199, Int.ofNat 16851899749268, Int.negSucc 499647049840, Int.negSucc 14237175129627, Int.ofNat 15112236722003, Int.negSucc 3534761566378,
    Int.negSucc 10743567295377, Int.ofNat 14988207187913, Int.negSucc 3672986655769, Int.negSucc 11197580177279, Int.ofNat 11777452889784, Int.ofNat 287136146946, Int.negSucc 8615434751559, Int.ofNat 6040989212925,
    Int.ofNat 609497604871, Int.negSucc 4465294683317, Int.ofNat 3832531414855, Int.negSucc 276848192994, Int.negSucc 2571691861605, Int.ofNat 1513303994753, Int.negSucc 846734645814, Int.ofNat 135554791983,
    Int.ofNat 836781018389, Int.negSucc 193830849529, Int.ofNat 487342833017, Int.negSucc 68316478714, Int.ofNat 111211419719, Int.negSucc 10543567246, Int.ofNat 14022984132, Int.negSucc 924612799
],
  [
    Int.negSucc 927306922460233374, Int.ofNat 1845765992630947817, Int.negSucc 1803516466496781925, Int.ofNat 1685533214797021529, Int.negSucc 1438713064198878512, Int.ofNat 1026620792466651786, Int.negSucc 460304236719215352, Int.negSucc 184836018462327722,
    Int.ofNat 782407519418540844, Int.negSucc 1199349916780147260, Int.ofNat 1351380045239870957, Int.negSucc 1239268632073968020, Int.ofNat 945136054091366316, Int.negSucc 591450526977529255, Int.ofNat 287043140511551481, Int.negSucc 89327980923992355,
    Int.negSucc 1475849229336916, Int.ofNat 21099542350675517, Int.negSucc 11484013506056928, Int.ofNat 326851659006787, Int.ofNat 3246526371603044, Int.negSucc 1640898674907701, Int.negSucc 420727355249980, Int.ofNat 850137629356464,
    Int.negSucc 228259871749885, Int.negSucc 260991287978541, Int.ofNat 216675624360128, Int.ofNat 43787252361125, Int.negSucc 150070210126838, Int.ofNat 67259826372426, Int.ofNat 36515990770021, Int.negSucc 53395479603472,
    Int.ofNat 12204244308541, Int.ofNat 8802059006718, Int.ofNat 5602241465331, Int.negSucc 20447698664375, Int.ofNat 11996026926407, Int.ofNat 12164343961585, Int.negSucc 23286903038283, Int.ofNat 14848513414437,
    Int.negSucc 2203943355176, Int.negSucc 6681656966121, Int.ofNat 8647008246052, Int.negSucc 9117570466911, Int.ofNat 10473061924662, Int.negSucc 3312015411559, Int.negSucc 10216779228608, Int.ofNat 17275136212037,
    Int.negSucc 11601635992366, Int.negSucc 4835291540129, Int.ofNat 19344048683793, Int.negSucc 15779608780517, Int.negSucc 3083988001828, Int.ofNat 16491797658437, Int.negSucc 13753230204829, Int.ofNat 381958267873,
    Int.ofNat 12584125543530, Int.negSucc 13393438305865, Int.ofNat 690802811589, Int.ofNat 11194528395635, Int.negSucc 10152320615549, Int.negSucc 684012972301, Int.ofNat 8702709287622, Int.negSucc 6453023564835,
    Int.negSucc 1605954296700, Int.ofNat 5518137421518, Int.negSucc 2901950913310, Int.negSucc 647156596692, Int.ofNat 1578402725858, Int.negSucc 2191266995357, Int.ofNat 690965241878, Int.ofNat 481713873287,
    Int.negSucc 178544616808, Int.ofNat 729731644557, Int.negSucc 123988953670, Int.ofNat 230204984042, Int.negSucc 25583728134, Int.ofNat 36477253344, Int.negSucc 2781086048, Int.ofNat 3406300144
],
  [
    Int.ofNat 548149175324774962, Int.negSucc 1053563719661156062, Int.ofNat 920607308755903380, Int.negSucc 687300413840597143, Int.ofNat 349627597134275530, Int.ofNat 75118204945274391, Int.negSucc 537340242592697462, Int.ofNat 957818542734850554,
    Int.negSucc 1248670090879302990, Int.ofNat 1346172235794809723, Int.negSucc 1239268632073968020, Int.ofNat 976859516568896413, Int.negSucc 648010823993261104, Int.ofNat 344936526610332773, Int.negSucc 128574914118293392, Int.ofNat 13669308348288642,
    Int.ofNat 22616678218806407, Int.negSucc 18177412070025183, Int.ofNat 4568638702398340, Int.ofNat 2945737610328459, Int.negSucc 3115234056395622, Int.ofNat 587597036369292, Int.ofNat 903348124576284, Int.negSucc 711840654607866,
    Int.negSucc 22152499905849, Int.ofNat 324349535913885, Int.negSucc 138621074643100, Int.negSucc 111012448890906, Int.ofNat 146131492651248, Int.negSucc 32011426105047, Int.negSucc 54083324026509, Int.ofNat 46927657053833,
    Int.negSucc 2778792698477, Int.negSucc 7722015542825, Int.negSucc 11049589524613, Int.ofNat 21096028853526, Int.negSucc 6393335973551, Int.negSucc 17857734285270, Int.ofNat 23964203007192, Int.negSucc 12195011750128,
    Int.negSucc 1172292967712, Int.ofNat 8814960637122, Int.negSucc 9637653122383, Int.ofNat 9166476584666, Int.negSucc 8670985348450, Int.ofNat 48828177832, Int.ofNat 12578534810528, Int.negSucc 16264243605373,
    Int.ofNat 8114415574486, Int.ofNat 7878275665769, Int.negSucc 19412180337277, Int.ofNat 12454245497186, Int.ofNat 5706392649958, Int.negSucc 16250239696231, Int.ofNat 12128933131158, Int.ofNat 1253848569686,
    Int.negSucc 13203459540687, Int.ofNat 12901659340204, Int.ofNat 566317947937, Int.negSucc 13035397707303, Int.ofNat 9797695995128, Int.ofNat 3378124655663, Int.negSucc 9545920331000, Int.ofNat 4404693405889,
    Int.ofNat 2479991508989, Int.negSucc 4664678778180, Int.ofNat 2898395957550, Int.ofNat 391861305389, Int.negSucc 2798766920232, Int.ofNat 1384689866640, Int.negSucc 464880236007, Int.ofNat 13088614703,
    Int.ofNat 871227931065, Int.negSucc 186357471017, Int.ofNat 419839230245, Int.negSucc 55195781975, Int.ofNat 85720928838, Int.negSucc 7582185157, Int.ofNat 9783118337, Int.negSucc 595413681
],
  [
    Int.ofNat 22348668739664382, Int.negSucc 86835468199164164, Int.ofNat 210931715516292125, Int.negSucc 408059061148947253, Int.ofNat 657938137462268209, Int.negSucc 924708454932688798, Int.ofNat 1157979715895007613, Int.negSucc 1302640065769850693,
    Int.ofNat 1316393847375984701, Int.negSucc 1187859244906960076, Int.ofNat 945136054091366316, Int.negSucc 648010823993261104, Int.ofNat 365873313296016312, Int.negSucc 151927834006402729, Int.ofNat 26761754734231093, Int.ofNat 21545853456547497,
    Int.negSucc 23370469516927672, Int.ofNat 9421399134176180, Int.ofNat 1424577965270298, Int.negSucc 4121706253979191, Int.ofNat 1949549055925502, Int.ofNat 464072943696630, Int.negSucc 1070446200738560, Int.ofNat 407506895908487,
    Int.ofNat 246660632239250, Int.negSucc 312237460862931, Int.ofNat 32484015404255, Int.ofNat 159797557555119, Int.negSucc 119034094032393, Int.negSucc 8683724781205, Int.ofNat 65460321261611, Int.negSucc 35190645906429,
    Int.negSucc 6581580646559, Int.ofNat 6045126731339, Int.ofNat 14925726417092, Int.negSucc 18984304691184, Int.ofNat 93488189552, Int.ofNat 21189558253157, Int.negSucc 21647693883374, Int.ofNat 7758732498437,
    Int.ofNat 3573799051317, Int.negSucc 8952851153959, Int.ofNat 8739071946599, Int.negSucc 8870283361951, Int.ofNat 8193649822953, Int.ofNat 1882311738412, Int.negSucc 14117731176766, Int.ofNat 16230342348282,
    Int.negSucc 6068975326062, Int.negSucc 11014731438688, Int.ofNat 20350762046705, Int.negSucc 10361877351897, Int.negSucc 9156090638897, Int.ofNat 17824777758308, Int.negSucc 10187582595104, Int.negSucc 4684520266496,
    Int.ofNat 14872088373453, Int.negSucc 10736112825604, Int.negSucc 4228294214662, Int.ofNat 12915632777315, Int.negSucc 7143174849005, Int.negSucc 4172206080291, Int.ofNat 8884842452985, Int.negSucc 4353261180075,
    Int.negSucc 3164752640837, Int.ofNat 5588944328198, Int.negSucc 2059194232715, Int.negSucc 1582511696030, Int.ofNat 1739007346061, Int.negSucc 1819198103669, Int.ofNat 475427902288, Int.ofNat 688716547059,
    Int.negSucc 209015546571, Int.ofNat 661714169091, Int.negSucc 104491945840, Int.ofNat 181200966502, Int.negSucc 18692286490, Int.ofNat 25628994701, Int.negSucc 1795772122, Int.ofNat 2138928282
],
  [
    Int.negSucc 458965189493197380, Int.ofNat 941248816782404262, Int.negSucc 1006734248942795152, Int.ofNat 1100725273943307191, Int.negSucc 1200320584216949104, Int.ofNat 1275217993183848961, Int.negSucc 1293203464267021252, Int.ofNat 1229385625273668419,
    Int.negSucc 1076498859584967063, Int.ofNat 851161844748651876, Int.negSucc 591450526977529255, Int.ofNat 344936526610332773, Int.negSucc 151927834006402729, Int.ofNat 31910472553300262, Int.ofNat 20116817992806802, Int.negSucc 26436471052638369,
    Int.ofNat 13523337477027919, Int.negSucc 675025612003087, Int.negSucc 4460098223038573, Int.ofNat 3277298299163325, Int.negSucc 363766537790129, Int.negSucc 1138114538867315, Int.ofNat 872493916691842, Int.negSucc 24654480880313,
    Int.negSucc 382024678291558, Int.ofNat 221544759833087, Int.ofNat 79241241549846, Int.negSucc 178353830862750, Int.ofNat 73925228792822, Int.ofNat 44331090568334, Int.negSucc 64686092476598, Int.ofNat 19040469218412,
    Int.ofNat 12684622040685, Int.ofNat 98823389411, Int.negSucc 19883506497269, Int.ofNat 16010690032655, Int.ofNat 6997951674562, Int.negSucc 24908928471084, Int.ofNat 19722889610965, Int.negSucc 4434552385607,
    Int.negSucc 6185768063432, Int.ofNat 10326747825985, Int.negSucc 9614062324666, Int.ofNat 9014265759463, Int.negSucc 5738459411987, Int.negSucc 5900873422092, Int.ofNat 16321499317451, Int.negSucc 14209242111577,
    Int.ofNat 1303147127743, Int.ofNat 14348415430529, Int.negSucc 19255495356447, Int.ofNat 5511456629985, Int.ofNat 12211005367698, Int.negSucc 16483785044806, Int.ofNat 7126866903423, Int.ofNat 6721413144645,
    Int.negSucc 14500229374782, Int.ofNat 8880526163759, Int.ofNat 5459782555438, Int.negSucc 13628254785474, Int.ofNat 6380128223606, Int.ofNat 6531177239661, Int.negSucc 9580963253539, Int.ofNat 2109532435637,
    Int.ofNat 4344155041790, Int.negSucc 4460575687450, Int.ofNat 1594494862236, Int.ofNat 1072136215020, Int.negSucc 2840535109816, Int.ofNat 1164936919897, Int.negSucc 34952010168, Int.negSucc 102591968202,
    Int.ofNat 866727534737, Int.negSucc 169175509253, Int.ofNat 341918170366, Int.negSucc 41467836479, Int.ofNat 61156933290, Int.negSucc 4948962138, Int.ofNat 6169261965, Int.negSucc 338202902
],
  [
    Int.ofNat 619026577297420339, Int.negSucc 1241285777632369260, Int.ofNat 1247528687062161161, Int.negSucc 1246933180670281047, Int.ofNat 1225039474994028962, Int.negSucc 1166203943062876383, Int.ofNat 1058676252089616440, Int.negSucc 900188657074607199,
    Int.ofNat 701780204022832818, Int.negSucc 487233875585105463, Int.ofNat 287043140511551481, Int.negSucc 128574914118293392, Int.ofNat 26761754734231093, Int.ofNat 20116817992806802, Int.negSucc 27417550042711922, Int.ofNat 15831503676205799,
    Int.negSucc 2439295096411505, Int.negSucc 4330639930580549, Int.ofNat 4279034123334929, Int.negSucc 1318952995651308, Int.negSucc 920469288794413, Int.ofNat 1229377034566422, Int.negSucc 412492530109877, Int.negSucc 301568831690826,
    Int.ofNat 380018554292342, Int.negSucc 72379182545400, Int.negSucc 167465279943663, Int.ofNat 157237995857293, Int.negSucc 15644666225104, Int.negSucc 70819834315774, Int.ofNat 54501052009979, Int.negSucc 2744862399181,
    Int.negSucc 14276624264591, Int.negSucc 6784742086642, Int.ofNat 21009675427744, Int.negSucc 8999763084503, Int.negSucc 14683040714575, Int.ofNat 25660482392974, Int.negSucc 14643302064658, Int.negSucc 877486726361,
    Int.ofNat 8371221620085, Int.negSucc 10039871285570, Int.ofNat 8332827497437, Int.negSucc 7698589458118, Int.ofNat 3786904155676, Int.ofNat 8255188704695, Int.negSucc 16465748415099, Int.ofNat 12076330040491,
    Int.ofNat 1665390258257, Int.negSucc 16469065158984, Int.ofNat 18053152758564, Int.negSucc 2341004618291, Int.negSucc 14654901057595, Int.ofNat 16577724927449, Int.negSucc 4601145993940, Int.negSucc 9796379386799,
    Int.ofNat 15373311038605, Int.negSucc 6183829402922, Int.negSucc 9273365806732, Int.ofNat 13118420805894, Int.negSucc 2775297910225, Int.negSucc 7573750165584, Int.ofNat 7957723381173, Int.negSucc 1479824071515,
    Int.negSucc 4499305853340, Int.ofNat 5039012292287, Int.negSucc 969417645865, Int.negSucc 2443039899562, Int.ofNat 1756748657287, Int.negSucc 1290609983445, Int.ofNat 240029680213, Int.ofNat 853812801760,
    Int.negSucc 221037574816, Int.ofNat 568254967217, Int.negSucc 82056814136, Int.ofNat 132535685409, Int.negSucc 12445636931, Int.ofNat 16345361879, Int.negSucc 1027312249, Int.ofNat 1185742974
],
  [
    Int.negSucc 541309956087875916, Int.ofNat 1073906271324891012, Int.negSucc 1046266070208177657, Int.ofNat 995775617625356927, Int.negSucc 917768252591032783, Int.ofNat 809400969051493900, Int.negSucc 672501130294393156, Int.ofNat 515593529140101176,
    Int.negSucc 353827991978339025, Int.ofNat 206015301508880907, Int.negSucc 89327980923992355, Int.ofNat 13669308348288642, Int.ofNat 21545853456547497, Int.negSucc 26436471052638369, Int.ofNat 15831503676205799, Int.negSucc 3123433102757979,
    Int.negSucc 4118538178910135, Int.ofNat 4857716098376329, Int.negSucc 2117675051426941, Int.negSucc 553914741353032, Int.ofNat 1420064483362282, Int.negSucc 799463366410957, Int.negSucc 101744361835497, Int.ofNat 457743570494951,
    Int.negSucc 248330716290060, Int.negSucc 85046187339075, Int.ofNat 202881260689758, Int.negSucc 99632031156830, Int.negSucc 40103686293711, Int.ofNat 78194540750788, Int.negSucc 32917772248855, Int.negSucc 12020416841070,
    Int.ofNat 10917174677421, Int.ofNat 15068768713432, Int.negSucc 20795573966976, Int.ofNat 1733603575727, Int.ofNat 20476936026915, Int.negSucc 24893892225169, Int.ofNat 9945743093315, Int.ofNat 3827071501223,
    Int.negSucc 9392602659155, Int.ofNat 10313637637764, Int.negSucc 8833635048849, Int.ofNat 7534197694703, Int.negSucc 662257269274, Int.negSucc 12201698666333, Int.ofNat 17484455376171, Int.negSucc 8808477400364,
    Int.negSucc 7022593138770, Int.ofNat 19030633287759, Int.negSucc 15299638405053, Int.negSucc 3467224809744, Int.ofNat 17304509476167, Int.negSucc 13828076160067, Int.ofNat 289136155285, Int.ofNat 11805820389293,
    Int.negSucc 13597091878813, Int.ofNat 2826956412273, Int.ofNat 10118946398946, Int.negSucc 12086340369354, Int.ofNat 1551954996928, Int.ofNat 8994493601622, Int.negSucc 8204915425846, Int.negSucc 658696283143,
    Int.ofNat 5770150496372, Int.negSucc 3700292073532, Int.ofNat 7392882146, Int.ofNat 1641782905231, Int.negSucc 2603270127086, Int.ofNat 857196837592, Int.ofNat 393932546872, Int.negSucc 193506638208,
    Int.ofNat 811202400243, Int.negSucc 142521664739, Int.ofNat 259484792727, Int.negSucc 28473750068, Int.ofNat 39753452640, Int.negSucc 2872903105, Int.ofNat 3448304725, Int.negSucc 164967018
]
]

private def bx_HH_3_r3_e0_p2 : List (List Int) := [
  [
    Int.ofNat 353724432219324801, Int.negSucc 695978148118756616, Int.ofNat 661548784315655528, Int.negSucc 604444092584556679, Int.ofNat 526134542842042611, Int.negSucc 430402576172957501, Int.ofNat 324157652311134629, Int.negSucc 217317646397348348,
    Int.ofNat 121321027214294815, Int.negSucc 46400523827861013, Int.negSucc 1475849229336916, Int.ofNat 22616678218806407, Int.negSucc 23370469516927672, Int.ofNat 13523337477027919, Int.negSucc 2439295096411505, Int.negSucc 4118538178910135,
    Int.ofNat 5043032279651909, Int.negSucc 2565172465154201, Int.negSucc 230658243106205, Int.ofNat 1473999268655974, Int.negSucc 1104630757587857, Int.ofNat 142370716568008, Int.ofNat 444694017780514, Int.negSucc 397168628074236,
    Int.ofNat 40774955646075, Int.ofNat 198348003642490, Int.negSucc 175880189838522, Int.ofNat 22246358644254, Int.ofNat 79619568725406, Int.negSucc 67102982223607, Int.ofNat 9393573214049, Int.ofNat 18465595790952,
    Int.negSucc 1578568535917, Int.negSucc 21199627834096, Int.ofNat 15126514337580, Int.ofNat 8688455484307, Int.negSucc 25777830631616, Int.ofNat 21391079852326, Int.negSucc 3306079541082, Int.negSucc 8315312015773,
    Int.ofNat 10803683921288, Int.negSucc 9835370940336, Int.ofNat 7340170374915, Int.negSucc 4848108837336, Int.negSucc 2941242331041, Int.ofNat 14304092919843, Int.negSucc 15359263219674, Int.ofNat 4254931578275,
    Int.ofNat 10365112348296, Int.negSucc 19002854526214, Int.ofNat 11303795329312, Int.ofNat 7248450640890, Int.negSucc 17643608177880, Int.ofNat 11762053232859, Int.ofNat 2519380825326, Int.negSucc 13583532487008,
    Int.ofNat 12968258187617, Int.ofNat 57233301751, Int.negSucc 13130252905428, Int.ofNat 10940372144364, Int.ofNat 2494910582518, Int.negSucc 9972980597414, Int.ofNat 5622274215504, Int.ofNat 1847572576631,
    Int.negSucc 5212179866712, Int.ofNat 3709145150542, Int.ofNat 244690303853, Int.negSucc 3027516692674, Int.ofNat 1583678201190, Int.negSucc 639044184759, Int.ofNat 14878935398, Int.ofNat 941968404585,
    Int.negSucc 210415705343, Int.ofNat 454888335535, Int.negSucc 58938993595, Int.ofNat 88589417392, Int.negSucc 7392838189, Int.ofNat 9272930467, Int.negSucc 506555310, Int.ofNat 564891423
],
  [
    Int.negSucc 174103937256627255, Int.ofNat 339504989356985826, Int.negSucc 313993625934578162, Int.ofNat 273566329766088038, Int.negSucc 221602186944636072, Int.ofNat 163074919352588357, Int.negSucc 104274650892768747, Int.ofNat 51966957490181601,
    Int.negSucc 11993746839364355, Int.negSucc 12290256613131059, Int.ofNat 21099542350675517, Int.negSucc 18177412070025183, Int.ofNat 9421399134176180, Int.negSucc 675025612003087, Int.negSucc 4330639930580549, Int.ofNat 4857716098376329,
    Int.negSucc 2565172465154201, Int.negSucc 105757334807778, Int.ofNat 1472699823070992, Int.negSucc 1289891595653371, Int.ofNat 354761641691909, Int.ofNat 380974557679230, Int.negSucc 494136612484403, Int.ofNat 176756396836210,
    Int.ofNat 148680371521090, Int.negSucc 223705480449218, Int.ofNat 94511017613921, Int.ofNat 51775233177349, Int.negSucc 91160452503918, Int.ofNat 39449163916936, Int.ofNat 12718802692243, Int.negSucc 17683457744279,
    Int.negSucc 8915437135103, Int.ofNat 23168202833916, Int.negSucc 6730593581845, Int.negSucc 16965525553047, Int.ofNat 26122546857146, Int.negSucc 15176378240074, Int.negSucc 2562211377463, Int.ofNat 9615692408862,
    Int.negSucc 10000626228980, Int.ofNat 8962022595277, Int.negSucc 6933725676277, Int.ofNat 3708555757603, Int.ofNat 6302179733336, Int.negSucc 16616994982292, Int.ofNat 13989094909539, Int.negSucc 51243164459,
    Int.negSucc 14775188506933, Int.ofNat 19337142016254, Int.negSucc 6899220751580, Int.negSucc 12548763164942, Int.ofNat 18693310273696, Int.negSucc 7741136083627, Int.negSucc 7220667020971, Int.ofNat 14845493803778,
    Int.negSucc 9699730224881, Int.negSucc 4498941438406, Int.ofNat 13121191596908, Int.negSucc 7849007898046, Int.negSucc 4024939067546, Int.ofNat 9814785702077, Int.negSucc 5154450090608, Int.negSucc 3410303669103,
    Int.ofNat 6235543639850, Int.negSucc 2357062493085, Int.negSucc 1625737261663, Int.ofNat 1961541209073, Int.negSucc 2041276595811, Int.ofNat 493417297698, Int.ofNat 755306853008, Int.negSucc 244277261474,
    Int.ofNat 702962384898, Int.negSucc 109321289561, Int.ofNat 180285026642, Int.negSucc 17477236914, Int.ofNat 23055244867, Int.negSucc 1441987182, Int.ofNat 1662040306, Int.negSucc 66398543
],
  [
    Int.ofNat 59476618639820262, Int.negSucc 114335922281258686, Int.ofNat 101070177793024330, Int.negSucc 80892604974884834, Int.ofNat 56546048584668965, Int.negSucc 31488953596608598, Int.ofNat 9351760367648821, Int.ofNat 6793120589490890,
    Int.negSucc 15225552755244589, Int.ofNat 16109022419992079, Int.negSucc 11484013506056928, Int.ofNat 4568638702398340, Int.ofNat 1424577965270298, Int.negSucc 4460098223038573, Int.ofNat 4279034123334929, Int.negSucc 2117675051426941,
    Int.negSucc 230658243106205, Int.ofNat 1472699823070992, Int.negSucc 1349007267238153, Int.ofNat 473738790579952, Int.ofNat 315605472744854, Int.negSucc 544832632050911, Int.ofNat 286889075310908, Int.ofNat 77956968799389,
    Int.negSucc 242885540764436, Int.ofNat 161512842985615, Int.ofNat 4241815225002, Int.negSucc 94657900318829, Int.ofNat 72135883817298, Int.negSucc 6208246418961, Int.negSucc 22981579060639, Int.ofNat 6601657821117,
    Int.ofNat 20123876146249, Int.negSucc 20074102367266, Int.negSucc 4940349855901, Int.ofNat 24645695126103, Int.negSucc 24932955511601, Int.ofNat 8211596339127, Int.ofNat 7785109959757, Int.negSucc 11557697976691,
    Int.ofNat 10525874250514, Int.negSucc 8563729247752, Int.ofNat 5213767131095, Int.ofNat 384690975767, Int.negSucc 10794296026000, Int.ofNat 17208038653075, Int.negSucc 9237137547866, Int.negSucc 6149170934065,
    Int.ofNat 17231832099799, Int.negSucc 16270375917213, Int.ofNat 462587567705, Int.ofNat 15779294315982, Int.negSucc 16071883939758, Int.ofNat 3450022779852, Int.ofNat 9629986530620, Int.negSucc 14349788386398,
    Int.ofNat 7095840346240, Int.ofNat 6863473143337, Int.negSucc 14112168936702, Int.ofNat 5999961613928, Int.ofNat 7499652102553, Int.negSucc 10287762357940, Int.ofNat 1996040033084, Int.ofNat 4921062948342,
    Int.negSucc 4932412679333, Int.ofNat 1653117837839, Int.ofNat 1357057924107, Int.negSucc 3132952046115, Int.ofNat 1216647223347, Int.ofNat 49969128718, Int.negSucc 164275457543, Int.ofNat 929435222080,
    Int.negSucc 178551100864, Int.ofNat 333168950736, Int.negSucc 37839684203, Int.ofNat 52950666856, Int.negSucc 3806006012, Int.ofNat 4549755435, Int.negSucc 206747529, Int.ofNat 222209070
],
  [
    Int.negSucc 9629663035772114, Int.ofNat 17609918597894336, Int.negSucc 13003770177213494, Int.ofNat 6421554515955848, Int.ofNat 714244257606986, Int.negSucc 6824518228684161, Int.ofNat 10571571665529720, Int.negSucc 11231847682972883,
    Int.ofNat 8967032279263320, Int.negSucc 4807178114755737, Int.ofNat 326851659006787, Int.ofNat 2945737610328459, Int.negSucc 4121706253979191, Int.ofNat 3277298299163325, Int.negSucc 1318952995651308, Int.negSucc 553914741353032,
    Int.ofNat 1473999268655974, Int.negSucc 1289891595653371, Int.ofNat 473738790579952, Int.ofNat 287109947488425, Int.negSucc 561952638675868, Int.ofNat 356360502735848, Int.ofNat 15418515484024, Int.negSucc 237849824440146,
    Int.ofNat 211347277160760, Int.negSucc 45773784136822, Int.negSucc 82837958519925, Int.ofNat 97037945572212, Int.negSucc 34299960711145, Int.negSucc 19589261317645, Int.ofNat 20404745236290, Int.ofNat 7345516246816,
    Int.negSucc 23920552241069, Int.ofNat 9496806832743, Int.ofNat 16944593326408, Int.negSucc 27247437033121, Int.ofNat 17905497463658, Int.ofNat 740518475722, Int.negSucc 11926613948113, Int.ofNat 10880660543057,
    Int.negSucc 8653340300958, Int.ofNat 6629878006264, Int.negSucc 3098688437626, Int.negSucc 2992493936064, Int.ofNat 13184458328599, Int.negSucc 15994131591038, Int.ofNat 4849317245005, Int.ofNat 10085809041029,
    Int.negSucc 18570640375613, Int.ofNat 13177011371812, Int.ofNat 4638660532370, Int.negSucc 18384458991106, Int.ofNat 14425485511189, Int.ofNat 987801057255, Int.negSucc 13153937409722, Int.ofNat 14016136870708,
    Int.negSucc 2881181876038, Int.negSucc 11196207527757, Int.ofNat 12853205260195, Int.negSucc 1255570970816, Int.negSucc 8911256259107, Int.ofNat 8190769025840, Int.negSucc 738984679106, Int.negSucc 5389861586936,
    Int.ofNat 5316434077521, Int.negSucc 615362941363, Int.negSucc 2931029048196, Int.ofNat 1923818931257, Int.negSucc 1198738637767, Int.ofNat 133176598336, Int.ofNat 981455277015, Int.negSucc 247896438654,
    Int.ofNat 553895817062, Int.negSucc 74625323809, Int.ofNat 112123822455, Int.negSucc 9309154149, Int.ofNat 11591871109, Int.negSucc 600602083, Int.ofNat 663375760, Int.negSucc 20686912
],
  [
    Int.negSucc 2122097140971071, Int.ofNat 4519639711025248, Int.negSucc 5219280985391301, Int.ofNat 5988153112311548, Int.negSucc 6372796952371081, Int.ofNat 5968890553497790, Int.negSucc 4604782904265464, Int.ofNat 2437942255339232,
    Int.ofNat 33037469271133, Int.negSucc 2131358889438378, Int.ofNat 3246526371603044, Int.negSucc 3115234056395622, Int.ofNat 1949549055925502, Int.negSucc 363766537790129, Int.negSucc 920469288794413, Int.ofNat 1420064483362282,
    Int.negSucc 1104630757587857, Int.ofNat 354761641691909, Int.ofNat 315605472744854, Int.negSucc 561952638675868, Int.ofNat 381393500229905, Int.negSucc 22449206858627, Int.negSucc 226292570886542, Int.ofNat 239811163227996,
    Int.negSucc 90825342190971, Int.negSucc 62067936131705, Int.ofNat 108604233089297, Int.negSucc 60501531490428, Int.negSucc 7004006572248, Int.ofNat 29632767822462, Int.negSucc 5922886603146, Int.negSucc 20565459987586,
    Int.ofNat 21401204931643, Int.ofNat 3454314777645, Int.negSucc 25473897898591, Int.ofNat 25167328800609, Int.negSucc 10161534548600, Int.negSucc 7107596007458, Int.ofNat 12855180993425, Int.negSucc 9963026199871,
    Int.ofNat 8506752545537, Int.negSucc 5989622286696, Int.ofNat 860789347660, Int.ofNat 7579569779448, Int.negSucc 16408639558830, Int.ofNat 13688756862225, Int.ofNat 1535011843639, Int.negSucc 15616813376443,
    Int.ofNat 18455433022400, Int.negSucc 7270851075342, Int.negSucc 11530771170203, Int.ofNat 19425366366915, Int.negSucc 8993558152856, Int.negSucc 6436940154059, Int.ofNat 14214030613131, Int.negSucc 10801018292943,
    Int.negSucc 1458347931810, Int.ofNat 12108268855415, Int.negSucc 10855753512877, Int.negSucc 1008932773643, Int.ofNat 10490993101494, Int.negSucc 7742300718268, Int.negSucc 2165766122444, Int.ofNat 6747300351135,
    Int.negSucc 3514983393928, Int.negSucc 757679075832, Int.ofNat 2088034523800, Int.negSucc 2641705511814, Int.ofNat 716320689148, Int.ofNat 650312380615, Int.negSucc 267709567583, Int.ofNat 815017901811,
    Int.negSucc 132826778891, Int.ofNat 218187198715, Int.negSucc 21069316317, Int.ofNat 27482572515, Int.negSucc 1628867995, Int.ofNat 1853113725, Int.negSucc 65486142, Int.ofNat 67700671
],
  [
    Int.ofNat 977701877957532, Int.negSucc 1891815471088828, Int.ofNat 1681363835649507, Int.negSucc 1268551930576024, Int.ofNat 617931463538195, Int.ofNat 247537963738307, Int.negSucc 1198255994998807, Int.ofNat 2019067669988824,
    Int.negSucc 2456220582680706, Int.ofNat 2333908334870733, Int.negSucc 1640898674907701, Int.ofNat 587597036369292, Int.ofNat 464072943696630, Int.negSucc 1138114538867315, Int.ofNat 1229377034566422, Int.negSucc 799463366410957,
    Int.ofNat 142370716568008, Int.ofNat 380974557679230, Int.negSucc 544832632050911, Int.ofNat 356360502735848, Int.negSucc 22449206858627, Int.negSucc 222388136422673, Int.ofNat 253837033744592, Int.negSucc 120052234270085,
    Int.negSucc 40218638972325, Int.ofNat 113769876087393, Int.negSucc 81633031872789, Int.ofNat 11402212489586, Int.ofNat 30081681655205, Int.negSucc 18843661338954, Int.negSucc 13060739970409, Int.ofNat 24973962398294,
    Int.negSucc 8908193012799, Int.negSucc 18912346397701, Int.ofNat 29716954516388, Int.negSucc 18497515118841, Int.negSucc 25016318601, Int.ofNat 13181986336276, Int.negSucc 13429471944120, Int.ofNat 8650697236448,
    Int.negSucc 6666638344370, Int.ofNat 2900139860958, Int.ofNat 3362831593870, Int.negSucc 11024786450711, Int.ofNat 15961361548043, Int.negSucc 8019175412162, Int.negSucc 7892235032676, Int.ofNat 17285988266034,
    Int.negSucc 15093156083488, Int.ofNat 937744354422, Int.ofNat 15317147509273, Int.negSucc 17389473494108, Int.ofNat 4478444541584, Int.ofNat 9745381723666, Int.negSucc 14770262646346, Int.ofNat 8317090127092,
    Int.ofNat 5300706391233, Int.negSucc 14493542819359, Int.ofNat 8330032284657, Int.ofNat 5980614322191, Int.negSucc 11155712240648, Int.ofNat 4041011903237, Int.ofNat 3935080181990, Int.negSucc 5818184530264,
    Int.ofNat 2971128006593, Int.ofNat 1108642571783, Int.negSucc 3501946150009, Int.ofNat 1514352114943, Int.negSucc 230498081170, Int.negSucc 152049563035, Int.ofNat 1028513997357, Int.negSucc 209901286909,
    Int.ofNat 388109510647, Int.negSucc 44006840912, Int.ofNat 60582031590, Int.negSucc 4125034596, Int.ofNat 4847276690, Int.negSucc 194528874, Int.ofNat 205577541, Int.negSucc 4436149
],
  [
    Int.ofNat 601359342532846, Int.negSucc 1235198614551474, Int.ofNat 1324986189993148, Int.negSucc 1455873492467629, Int.ofNat 1586674992779157, Int.negSucc 1659096772357623, Int.ofNat 1595571067611346, Int.negSucc 1335951507706463,
    Int.ofNat 859494214586142, Int.negSucc 228941104634700, Int.negSucc 420727355249980, Int.ofNat 903348124576284, Int.negSucc 1070446200738560, Int.ofNat 872493916691842, Int.negSucc 412492530109877, Int.negSucc 101744361835497,
    Int.ofNat 444694017780514, Int.negSucc 494136612484403, Int.ofNat 286889075310908, Int.ofNat 15418515484024, Int.negSucc 226292570886542, Int.ofNat 253837033744592, Int.negSucc 128608300649980, Int.negSucc 28674450991797,
    Int.ofNat 113769004371822, Int.negSucc 96856026168095, Int.ofNat 25922658644914, Int.ofNat 26387690142455, Int.negSucc 29688411943654, Int.negSucc 1608296113327, Int.ofNat 24749450012927, Int.negSucc 17752444306625,
    Int.negSucc 7399185215729, Int.ofNat 28033954114400, Int.negSucc 25217678579295, Int.ofNat 7322146299615, Int.ofNat 8318174633551, Int.negSucc 14715530281401, Int.ofNat 10351047543520, Int.negSucc 6321500415390,
    Int.ofNat 5487709923405, Int.negSucc 852576708572, Int.negSucc 6101673808174, Int.ofNat 13732340222183, Int.negSucc 14974143381340, Int.ofNat 2557078457889, Int.ofNat 13087369174990, Int.negSucc 18834246186381,
    Int.ofNat 11303076311070, Int.ofNat 5762136178698, Int.negSucc 19228202666586, Int.ofNat 14962371027278, Int.ofNat 1964748762013, Int.negSucc 14063786398333, Int.ofNat 13658583881130, Int.negSucc 3137557387686,
    Int.negSucc 10012335286730, Int.ofNat 13224336289835, Int.negSucc 3442696616798, Int.negSucc 7944536757227, Int.ofNat 9812132254861, Int.negSucc 2547109884244, Int.negSucc 5505171366049, Int.ofNat 6425982959336,
    Int.negSucc 1242118251068, Int.negSucc 2848979957196, Int.ofNat 2217123923897, Int.negSucc 1616326266357, Int.ofNat 201696641537, Int.ofNat 1033489969732, Int.negSucc 285065084746, Int.ofNat 625602490248,
    Int.negSucc 84440898809, Int.ofNat 123966965013, Int.negSucc 9751506417, Int.ofNat 11876841143, Int.negSucc 542807203, Int.ofNat 587195776, Int.negSucc 14307331, Int.ofNat 14205084
],
  [
    Int.negSucc 407135949872982, Int.ofNat 798069637315178, Int.negSucc 746059821428205, Int.ofNat 650499289854709, Int.negSucc 499796575856769, Int.ofNat 286680692999940, Int.negSucc 13390024611219, Int.negSucc 294316725233244,
    Int.ofNat 588058025766641, Int.negSucc 795522169173125, Int.ofNat 850137629356464, Int.negSucc 711840654607866, Int.ofNat 407506895908487, Int.negSucc 24654480880313, Int.negSucc 301568831690826, Int.ofNat 457743570494951,
    Int.negSucc 397168628074236, Int.ofNat 176756396836210, Int.ofNat 77956968799389, Int.negSucc 237849824440146, Int.ofNat 239811163227996, Int.negSucc 120052234270085, Int.negSucc 28674450991797, Int.ofNat 111786927055117,
    Int.negSucc 102718416217264, Int.ofNat 36465091847714, Int.ofNat 22650112697677, Int.negSucc 33910511693692, Int.ofNat 8084835311375, Int.ofNat 22454027041900, Int.negSucc 24899781978827, Int.ofNat 2158801913441,
    Int.ofNat 22569955901656, Int.negSucc 30791341973412, Int.ofNat 16315196518586, Int.ofNat 2582164043519, Int.negSucc 13492485340334, Int.ofNat 14390721580041, Int.negSucc 8569770442746, Int.ofNat 5907276014845,
    Int.negSucc 3658730305620, Int.negSucc 3318553848669, Int.ofNat 11002549986171, Int.negSucc 15564189488145, Int.ofNat 10373730665896, Int.ofNat 5699786282043, Int.negSucc 18122868558196, Int.ofNat 16450787351007,
    Int.negSucc 3819814166160, Int.negSucc 12770176819219, Int.ofNat 19365250842649, Int.negSucc 8247416015104, Int.negSucc 7801852830790, Int.ofNat 14599426490092, Int.negSucc 10318836012378, Int.negSucc 1151277540051,
    Int.ofNat 11728593193116, Int.negSucc 11957892806403, Int.ofNat 300459749565, Int.ofNat 10923092884505, Int.negSucc 9176655720555, Int.negSucc 1483261533812, Int.ofNat 7119080868422, Int.negSucc 4329499315509,
    Int.negSucc 217140495964, Int.ofNat 2279463000233, Int.negSucc 3091061586396, Int.ofNat 852570022228, Int.ofNat 626795406976, Int.negSucc 307248954024, Int.ofNat 900320789519, Int.negSucc 147736046197,
    Int.ofNat 234831989047, Int.negSucc 21497708958, Int.ofNat 27257940710, Int.negSucc 1423816160, Int.ofNat 1579221452, Int.negSucc 43528910, Int.ofNat 43964782, Int.negSucc 491152
]
]

private def bx_HH_3_r3_e0_p3 : List (List Int) := [
  [
    Int.negSucc 160104856813095, Int.ofNat 333679186756981, Int.negSucc 372072805802252, Int.ofNat 432144723580045, Int.negSucc 505281939135762, Int.ofNat 578373363371909, Int.negSucc 631585702282530, Int.ofNat 640234943535079,
    Int.negSucc 581471436741012, Int.ofNat 440817882317069, Int.negSucc 228259871749885, Int.negSucc 22152499905849, Int.ofNat 246660632239250, Int.negSucc 382024678291558, Int.ofNat 380018554292342, Int.negSucc 248330716290060,
    Int.ofNat 40774955646075, Int.ofNat 148680371521090, Int.negSucc 242885540764436, Int.ofNat 211347277160760, Int.negSucc 90825342190971, Int.negSucc 40218638972325, Int.ofNat 113769004371822, Int.negSucc 102718416217264,
    Int.ofNat 41585578964727, Int.ofNat 18483020433651, Int.negSucc 36332682949406, Int.ofNat 13980231628198, Int.ofNat 16611030589154, Int.negSucc 27768509826247, Int.ofNat 9189777414441, Int.ofNat 17467038636959,
    Int.negSucc 31082101134404, Int.ofNat 23674576362564, Int.negSucc 2641483332546, Int.negSucc 12265758921960, Int.ofNat 15862530837440, Int.negSucc 11655464263981, Int.ofNat 5216330490901, Int.negSucc 3425245975547,
    Int.ofNat 182857751884, Int.ofNat 7372043942920, Int.negSucc 12807617134554, Int.ofNat 13395995004361, Int.negSucc 3858883319651, Int.negSucc 12007850034424, Int.ofNat 18462869709472, Int.negSucc 11834879143469,
    Int.negSucc 2698635687163, Int.ofNat 16644921795078, Int.negSucc 17147732696693, Int.ofNat 2710539958864, Int.ofNat 12070082947004, Int.negSucc 15156062118645, Int.ofNat 6949950683106, Int.ofNat 6082276643702,
    Int.negSucc 14450766556838, Int.ofNat 8612984198577, Int.ofNat 5630797708906, Int.negSucc 11639005499816, Int.ofNat 5056363061172, Int.ofNat 3597184239468, Int.negSucc 6561033768937, Int.ofNat 3747679921544,
    Int.ofNat 1132977581151, Int.negSucc 3865905881503, Int.ofNat 1719873340652, Int.negSucc 340046999975, Int.negSucc 190595071018, Int.ofNat 1124665097247, Int.negSucc 232653700745, Int.ofNat 410021611222,
    Int.negSucc 44114763302, Int.ofNat 58566922386, Int.negSucc 3512323520, Int.ofNat 4002033904, Int.negSucc 125088694, Int.ofNat 128612614, Int.negSucc 1616710, Int.ofNat 1539690
],
  [
    Int.ofNat 224475151174988, Int.negSucc 446644574910278, Int.ofNat 435526620448557, Int.negSucc 415173776813368, Int.ofNat 377575262894413, Int.negSucc 319577370104549, Int.ofNat 234056296041461, Int.negSucc 122496386233753,
    Int.negSucc 10193157887387, Int.ofNat 146375337469879, Int.negSucc 260991287978541, Int.ofNat 324349535913885, Int.negSucc 312237460862931, Int.ofNat 221544759833087, Int.negSucc 72379182545400, Int.negSucc 85046187339075,
    Int.ofNat 198348003642490, Int.negSucc 223705480449218, Int.ofNat 161512842985615, Int.negSucc 45773784136822, Int.negSucc 62067936131705, Int.ofNat 113769876087393, Int.negSucc 96856026168095, Int.ofNat 36465091847714,
    Int.ofNat 18483020433651, Int.negSucc 38336439589854, Int.ofNat 18493692261875, Int.ofNat 13150567007250, Int.negSucc 27699800221006, Int.ofNat 16312300276621, Int.ofNat 11288656791737, Int.negSucc 29019426640504,
    Int.ofNat 27225609195859, Int.negSucc 10107256299333, Int.negSucc 9054451917549, Int.ofNat 15270630902940, Int.negSucc 13085622235015, Int.ofNat 7485078112016, Int.negSucc 3371737839524, Int.ofNat 2809754329296,
    Int.ofNat 2819643645460, Int.negSucc 10922734269999, Int.ofNat 14444807735566, Int.negSucc 10569547358897, Int.negSucc 3482912082532, Int.ofNat 17604721230909, Int.negSucc 18032622875959, Int.ofNat 5644912254853,
    Int.ofNat 10420086303113, Int.negSucc 19847285558581, Int.ofNat 12676747561266, Int.ofNat 5502144287812, Int.negSucc 16047976866564, Int.ofNat 12280876030968, Int.negSucc 879574340224, Int.negSucc 10489772335664,
    Int.ofNat 12813182145205, Int.negSucc 3502497326089, Int.negSucc 8079673918735, Int.ofNat 10689424553223, Int.negSucc 3082179824841, Int.negSucc 6054040614511, Int.ofNat 7177337261484, Int.negSucc 1398447372618,
    Int.negSucc 3072235172106, Int.ofNat 2496162972972, Int.negSucc 1808931084022, Int.ofNat 168223128495, Int.ofNat 1143752617760, Int.negSucc 321878042625, Int.ofNat 655300165739, Int.negSucc 84004574385,
    Int.ofNat 117680426102, Int.negSucc 8148961633, Int.ofNat 9561220121, Int.negSucc 339901016, Int.ofNat 356035782, Int.negSucc 5044136, Int.ofNat 4865421, Int.ofNat 0
],
  [
    Int.negSucc 1732738254481, Int.negSucc 1912860778513, Int.ofNat 21312170409127, Int.negSucc 50783256037819, Int.ofNat 92195602794356, Int.negSucc 139221470892852, Int.ofNat 189585063845783, Int.negSucc 232084534782236,
    Int.ofNat 258752699832840, Int.negSucc 255843590158357, Int.ofNat 216675624360128, Int.negSucc 138621074643100, Int.ofNat 32484015404255, Int.ofNat 79241241549846, Int.negSucc 167465279943663, Int.ofNat 202881260689758,
    Int.negSucc 175880189838522, Int.ofNat 94511017613921, Int.ofNat 4241815225002, Int.negSucc 82837958519925, Int.ofNat 108604233089297, Int.negSucc 81633031872789, Int.ofNat 25922658644914, Int.ofNat 22650112697677,
    Int.negSucc 36332682949406, Int.ofNat 18493692261875, Int.ofNat 13174054163194, Int.negSucc 28791520670765, Int.ofNat 19434006722520, Int.ofNat 5842228977842, Int.negSucc 28586661683163, Int.ofNat 30319419608025,
    Int.negSucc 16306968055364, Int.negSucc 3810318420321, Int.ofNat 16018727845595, Int.negSucc 15145166291579, Int.ofNat 10455896954855, Int.negSucc 5092028861623, Int.ofNat 2140459581217, Int.ofNat 543588309699,
    Int.negSucc 8399947622675, Int.ofNat 14460558632009, Int.negSucc 12597386830326, Int.ofNat 2972902086862, Int.ofNat 12149223833648, Int.negSucc 20091022697439, Int.ofNat 11962973526833, Int.ofNat 3299540632633,
    Int.negSucc 15975822048326, Int.ofNat 17796279579850, Int.negSucc 4473017773496, Int.negSucc 11370207309679, Int.ofNat 15329088592752, Int.negSucc 8001155266598, Int.negSucc 3592016153297, Int.ofNat 12306256864352,
    Int.negSucc 11331447356136, Int.negSucc 550549162800, Int.ofNat 11748005415507, Int.negSucc 9521423256640, Int.negSucc 1920080758716, Int.ofNat 7801904356815, Int.negSucc 4683778429464, Int.negSucc 319610726706,
    Int.ofNat 2654309747398, Int.negSucc 3380019693778, Int.ofNat 838077945017, Int.ofNat 761700649943, Int.negSucc 370779325106, Int.ofNat 947689571152, Int.negSucc 147698890659, Int.ofNat 220718885998,
    Int.negSucc 17776008874, Int.ofNat 21539797051, Int.negSucc 874127366, Int.ofNat 933639125, Int.negSucc 14938404, Int.ofNat 14596263, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 99002444318917, Int.ofNat 197574244960068, Int.negSucc 199788517922419, Int.ofNat 199149303858622, Int.negSucc 197273133663301, Int.ofNat 186847827362870, Int.negSucc 168350314145870, Int.ofNat 134411976003887,
    Int.negSucc 87410087859778, Int.ofNat 24819341659821, Int.ofNat 43787252361125, Int.negSucc 111012448890906, Int.ofNat 159797557555119, Int.negSucc 178353830862750, Int.ofNat 157237995857293, Int.negSucc 99632031156830,
    Int.ofNat 22246358644254, Int.ofNat 51775233177349, Int.negSucc 94657900318829, Int.ofNat 97037945572212, Int.negSucc 60501531490428, Int.ofNat 11402212489586, Int.ofNat 26387690142455, Int.negSucc 33910511693692,
    Int.ofNat 13980231628198, Int.ofNat 13150567007250, Int.negSucc 28791520670765, Int.ofNat 19178669471787, Int.ofNat 4460110166986, Int.negSucc 26740712776750, Int.ofNat 32502222004562, Int.negSucc 18720328759125,
    Int.negSucc 504802952172, Int.ofNat 15361473804453, Int.negSucc 17722276760276, Int.ofNat 11138242241246, Int.negSucc 5825022980046, Int.ofNat 1641797795406, Int.ofNat 484210751380, Int.negSucc 4217183806632,
    Int.ofNat 11865674354962, Int.negSucc 13584524987046, Int.ofNat 7333401302855, Int.ofNat 4393519554203, Int.negSucc 17111594909620, Int.ofNat 17497109942527, Int.negSucc 4811869689396, Int.negSucc 9810591680341,
    Int.ofNat 18272486566189, Int.negSucc 13743756759691, Int.negSucc 2489825621288, Int.ofNat 15597335768645, Int.negSucc 14363450845023, Int.ofNat 2998824646113, Int.ofNat 8898068537641, Int.negSucc 14148412540642,
    Int.ofNat 6843950775456, Int.ofNat 7024972359221, Int.negSucc 12101100236664, Int.ofNat 4666200137463, Int.ofNat 4424595474322, Int.negSucc 7232010113518, Int.ofNat 3771540613556, Int.ofNat 1629969970213,
    Int.negSucc 4315526314979, Int.ofNat 1769670252020, Int.negSucc 177344281950, Int.negSucc 300885662896, Int.ofNat 1214866028811, Int.negSucc 237818748485, Int.ofNat 385282482682, Int.negSucc 36427181055,
    Int.ofNat 45754643982, Int.negSucc 2129113424, Int.ofNat 2321218688, Int.negSucc 42048843, Int.ofNat 41626382, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 26669973795641, Int.negSucc 50070851462277, Int.ofNat 42575465539606, Int.negSucc 28144797705756, Int.ofNat 9160636448030, Int.ofNat 16961754501274, Int.negSucc 46376267269641, Int.ofNat 80113480892689,
    Int.negSucc 111122441078379, Int.ofNat 137748430504355, Int.negSucc 150070210126838, Int.ofNat 146131492651248, Int.negSucc 119034094032393, Int.ofNat 73925228792822, Int.negSucc 15644666225104, Int.negSucc 40103686293711,
    Int.ofNat 79619568725406, Int.negSucc 91160452503918, Int.ofNat 72135883817298, Int.negSucc 34299960711145, Int.negSucc 7004006572248, Int.ofNat 30081681655205, Int.negSucc 29688411943654, Int.ofNat 8084835311375,
    Int.ofNat 16611030589154, Int.negSucc 27699800221006, Int.ofNat 19434006722520, Int.ofNat 4460110166986, Int.negSucc 24845397588569, Int.ofNat 31950402067999, Int.negSucc 21368316067300, Int.ofNat 1571365613449,
    Int.ofNat 12449552857654, Int.negSucc 17897342445133, Int.ofNat 12664985133637, Int.negSucc 5967284803974, Int.ofNat 3333563620474, Int.negSucc 487993435987, Int.negSucc 2022501030757, Int.ofNat 8423063112179,
    Int.negSucc 14722902919455, Int.ofNat 11475891012330, Int.negSucc 1040072482379, Int.negSucc 12376281581436, Int.ofNat 20190063390119, Int.negSucc 12711187565305, Int.negSucc 4065460034415, Int.ofNat 16560766566693,
    Int.negSucc 18188227405461, Int.ofNat 6355821843892, Int.ofNat 11371172191805, Int.negSucc 17656244192833, Int.ofNat 8787553971438, Int.ofNat 3849052720796, Int.negSucc 12165634746675, Int.ofNat 11297871781098,
    Int.negSucc 1122851065130, Int.negSucc 9524520694857, Int.ofNat 10649956277792, Int.negSucc 1958816744832, Int.negSucc 7274275371659, Int.ofNat 7512847287295, Int.negSucc 824529038161, Int.negSucc 3785496553221,
    Int.ofNat 2713245803785, Int.negSucc 1661082541597, Int.negSucc 8967656539, Int.ofNat 1322740625922, Int.negSucc 345738050267, Int.ofNat 623069922667, Int.negSucc 70019286079, Int.ofNat 91602665647,
    Int.negSucc 4914233513, Int.ofNat 5475379476, Int.negSucc 112630829, Int.ofNat 112985894, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 51195802370248, Int.negSucc 103831252486854, Int.ofNat 107176234668875, Int.negSucc 112722434329420, Int.ofNat 118472731785917, Int.negSucc 124158833456092, Int.ofNat 126357742347400, Int.negSucc 124572719231065,
    Int.ofNat 114312235781049, Int.negSucc 96351495379826, Int.ofNat 67259826372426, Int.negSucc 32011426105047, Int.negSucc 8683724781205, Int.ofNat 44331090568334, Int.negSucc 70819834315774, Int.ofNat 78194540750788,
    Int.negSucc 67102982223607, Int.ofNat 39449163916936, Int.negSucc 6208246418961, Int.negSucc 19589261317645, Int.ofNat 29632767822462, Int.negSucc 18843661338954, Int.negSucc 1608296113327, Int.ofNat 22454027041900,
    Int.negSucc 27768509826247, Int.ofNat 16312300276621, Int.ofNat 5842228977842, Int.negSucc 26740712776750, Int.ofNat 31950402067999, Int.negSucc 23383530618284, Int.ofNat 4148454646982, Int.ofNat 11824843173092,
    Int.negSucc 17539922503432, Int.ofNat 15544264826499, Int.negSucc 7897523408733, Int.ofNat 3673105030716, Int.negSucc 1563351916057, Int.negSucc 2411440319039, Int.ofNat 7050252418450, Int.negSucc 13335421060056,
    Int.ofNat 14002653885067, Int.negSucc 4240152981239, Int.negSucc 8568047092988, Int.ofNat 18217794075831, Int.negSucc 17324716899354, Int.ofNat 2404784256149, Int.ofNat 13005841521385, Int.negSucc 18224155220538,
    Int.ofNat 12319602144555, Int.ofNat 3147328724460, Int.negSucc 15936582601855, Int.ofNat 14178878706483, Int.negSucc 2783675583838, Int.negSucc 8070784487984, Int.ofNat 12760419161501, Int.negSucc 8526631757310,
    Int.negSucc 3567245462521, Int.ofNat 12808105790832, Int.negSucc 8448691433204, Int.negSucc 3840214882614, Int.ofNat 8844705355982, Int.negSucc 4271470812897, Int.negSucc 1330937249903, Int.ofNat 3202314344412,
    Int.negSucc 3386095184894, Int.ofNat 597024453726, Int.ofNat 1088520092148, Int.negSucc 441625528931, Int.ofNat 926766327471, Int.negSucc 125932873163, Int.ofNat 172695579874, Int.negSucc 10751949057,
    Int.ofNat 12260699360, Int.negSucc 287402806, Int.ofNat 292204900, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 44986601137031, Int.ofNat 88683416460689, Int.negSucc 86346671177589, Int.ofNat 81054674425647, Int.negSucc 73753257220347, Int.ofNat 62694815757875, Int.negSucc 48376715182010, Int.ofNat 30210667974950,
    Int.negSucc 8820504617638, Int.negSucc 13864888701209, Int.ofNat 36515990770021, Int.negSucc 54083324026509, Int.ofNat 65460321261611, Int.negSucc 64686092476598, Int.ofNat 54501052009979, Int.negSucc 32917772248855,
    Int.ofNat 9393573214049, Int.ofNat 12718802692243, Int.negSucc 22981579060639, Int.ofNat 20404745236290, Int.negSucc 5922886603146, Int.negSucc 13060739970409, Int.ofNat 24749450012927, Int.negSucc 24899781978827,
    Int.ofNat 9189777414441, Int.ofNat 11288656791737, Int.negSucc 28586661683163, Int.ofNat 32502222004562, Int.negSucc 21368316067300, Int.ofNat 4148454646982, Int.ofNat 12666445264363, Int.negSucc 18717761398229,
    Int.ofNat 15820278731055, Int.negSucc 9423718998276, Int.ofNat 2539584131352, Int.negSucc 718971281471, Int.negSucc 1567875689051, Int.ofNat 6263209961329, Int.negSucc 10359223175217, Int.ofNat 13592797536074,
    Int.negSucc 8128833562312, Int.negSucc 4488751142880, Int.ofNat 14466605247502, Int.negSucc 18281942613637, Int.ofNat 9767852372602, Int.ofNat 6835172305838, Int.negSucc 17070661008850, Int.ofNat 16137342270351,
    Int.negSucc 5276289188690, Int.negSucc 10367226271330, Int.ofNat 17769471181378, Int.negSucc 10177140202195, Int.negSucc 3620912040860, Int.ofNat 12354312109756, Int.negSucc 12410441613535, Int.ofNat 2688739524795,
    Int.ofNat 9925495165157, Int.negSucc 12008063381695, Int.ofNat 2325795941068, Int.ofNat 6541327439682, Int.negSucc 7482715737962, Int.ofNat 2675246704169, Int.ofNat 2671273696708, Int.negSucc 4731521634408,
    Int.ofNat 1532723822068, Int.ofNat 335284274314, Int.negSucc 465344164071, Int.ofNat 1252727802405, Int.negSucc 211104417660, Int.ofNat 306141637445, Int.negSucc 22301474664, Int.ofNat 26072925719,
    Int.negSucc 699346828, Int.ofNat 720772088, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1517774731972, Int.ofNat 4964680407383, Int.negSucc 7254895856752, Int.ofNat 13211705243001, Int.negSucc 19226208222377, Int.ofNat 28100418773926, Int.negSucc 36062996567223, Int.ofNat 44953897473384,
    Int.negSucc 50971101754551, Int.ofNat 54770155912375, Int.negSucc 53395479603472, Int.ofNat 46927657053833, Int.negSucc 35190645906429, Int.ofNat 19040469218412, Int.negSucc 2744862399181, Int.negSucc 12020416841070,
    Int.ofNat 18465595790952, Int.negSucc 17683457744279, Int.ofNat 6601657821117, Int.ofNat 7345516246816, Int.negSucc 20565459987586, Int.ofNat 24973962398294, Int.negSucc 17752444306625, Int.ofNat 2158801913441,
    Int.ofNat 17467038636959, Int.negSucc 29019426640504, Int.ofNat 30319419608025, Int.negSucc 18720328759125, Int.ofNat 1571365613449, Int.ofNat 11824843173092, Int.negSucc 18717761398229, Int.ofNat 14876940076342,
    Int.negSucc 8826757753476, Int.ofNat 3470906099496, Int.negSucc 216863658610, Int.ofNat 152425184656, Int.ofNat 4255132452943, Int.negSucc 9539559902417, Int.ofNat 12836768924828, Int.negSucc 11619736742437,
    Int.ofNat 441492375851, Int.ofNat 12293094928381, Int.negSucc 18420326714957, Int.ofNat 14939594395668, Int.negSucc 199411272439, Int.negSucc 15487557998151, Int.ofNat 19072474106937, Int.negSucc 10695832782139,
    Int.negSucc 4245753193995, Int.ofNat 17256977930625, Int.negSucc 15822530960374, Int.ofNat 1596300340460, Int.ofNat 10215239211518, Int.negSucc 13045989906479, Int.ofNat 7390656614300, Int.ofNat 3656606485613,
    Int.negSucc 11440532733856, Int.ofNat 8808264093943, Int.ofNat 1145821060612, Int.negSucc 8827593702460, Int.ofNat 6911664988226, Int.ofNat 722294482842, Int.negSucc 4914857413730, Int.ofNat 2660147737440,
    Int.negSucc 1011029915180, Int.negSucc 325160770645, Int.ofNat 1505539877644, Int.negSucc 327786836508, Int.ofNat 509154784106, Int.negSucc 43844637077, Int.ofNat 52666131991, Int.negSucc 1624289408,
    Int.ofNat 1697302014, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 20544582899053, Int.negSucc 42116321716325, Int.ofNat 41482213774489, Int.negSucc 42648886685807, Int.ofNat 41634272644324, Int.negSucc 41693271980169, Int.ofNat 38699591431853, Int.negSucc 35810940711788,
    Int.ofNat 29217496833452, Int.negSucc 22215523514162, Int.ofNat 12204244308541, Int.negSucc 2778792698477, Int.negSucc 6581580646559, Int.ofNat 12684622040685, Int.negSucc 14276624264591, Int.ofNat 10917174677421,
    Int.negSucc 1578568535917, Int.negSucc 8915437135103, Int.ofNat 20123876146249, Int.negSucc 23920552241069, Int.ofNat 21401204931643, Int.negSucc 8908193012799, Int.negSucc 7399185215729, Int.ofNat 22569955901656,
    Int.negSucc 31082101134404, Int.ofNat 27225609195859, Int.negSucc 16306968055364, Int.negSucc 504802952172, Int.ofNat 12449552857654, Int.negSucc 17539922503432, Int.ofNat 15820278731055, Int.negSucc 8826757753476,
    Int.ofNat 4770683315985, Int.negSucc 1335636666735, Int.negSucc 486089643943, Int.ofNat 3241939560191, Int.negSucc 9913751736253, Int.ofNat 13453229708043, Int.negSucc 12056209544707, Int.ofNat 3740141817657,
    Int.ofNat 10403610982571, Int.negSucc 18750126553004, Int.ofNat 16419973901928, Int.negSucc 5145933806240, Int.negSucc 11669459541225, Int.ofNat 20111360011631, Int.negSucc 13841454885015, Int.ofNat 757234901651,
    Int.ofNat 12776567729969, Int.negSucc 17691310164345, Int.ofNat 8059851075475, Int.ofNat 5649739706209, Int.negSucc 12349969688074, Int.ofNat 10702197760440, Int.negSucc 2821914055112, Int.negSucc 7925203562347,
    Int.ofNat 12777305626911, Int.negSucc 5162853423300, Int.negSucc 7100265984595, Int.ofNat 9570838655886, Int.negSucc 2548606842221, Int.negSucc 3334953205021, Int.ofNat 3640200324007, Int.negSucc 2810590643057,
    Int.ofNat 86715013463, Int.ofNat 1535494483199, Int.negSucc 466577619249, Int.ofNat 791713803902, Int.negSucc 81660179684, Int.ofNat 101052532872, Int.negSucc 3603892125, Int.ofNat 3818929531,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 8571165914850, Int.ofNat 17542215651639, Int.negSucc 15775935368468, Int.ofNat 14833666521240, Int.negSucc 11581290577271, Int.ofNat 9318459014114, Int.negSucc 4690563135855, Int.ofNat 1607179309266,
    Int.ofNat 3410567035951, Int.negSucc 5721408620640, Int.ofNat 8802059006718, Int.negSucc 7722015542825, Int.ofNat 6045126731339, Int.ofNat 98823389411, Int.negSucc 6784742086642, Int.ofNat 15068768713432,
    Int.negSucc 21199627834096, Int.ofNat 23168202833916, Int.negSucc 20074102367266, Int.ofNat 9496806832743, Int.ofNat 3454314777645, Int.negSucc 18912346397701, Int.ofNat 28033954114400, Int.negSucc 30791341973412,
    Int.ofNat 23674576362564, Int.negSucc 10107256299333, Int.negSucc 3810318420321, Int.ofNat 15361473804453, Int.negSucc 17897342445133, Int.ofNat 15544264826499, Int.negSucc 9423718998276, Int.ofNat 3470906099496,
    Int.negSucc 1335636666735, Int.negSucc 1626570710131, Int.ofNat 4091443378496, Int.negSucc 8467151585456, Int.ofNat 13331834806589, Int.negSucc 11392496385404, Int.ofNat 4657326490818, Int.ofNat 6808833946612,
    Int.negSucc 17550722320678, Int.ofNat 16988792816660, Int.negSucc 8055227479327, Int.negSucc 5964170027143, Int.ofNat 18169529686012, Int.negSucc 17032088020402, Int.ofNat 5608734899994, Int.ofNat 7427076232318,
    Int.negSucc 16544783237993, Int.ofNat 14176673176670, Int.negSucc 884259043219, Int.negSucc 11209861707258, Int.ofNat 13324444167967, Int.negSucc 7293201599784, Int.negSucc 3647803428832, Int.ofNat 12732516118791,
    Int.negSucc 9862046940115, Int.negSucc 2351074354621, Int.ofNat 9274754621543, Int.negSucc 6358897218461, Int.ofNat 28575995741, Int.ofNat 3968881848733, Int.negSucc 4644218672072, Int.ofNat 855202817799,
    Int.ofNat 1162012647948, Int.negSucc 597550989827, Int.ofNat 1144918942227, Int.negSucc 143945671343, Int.ofNat 184137715386, Int.negSucc 7644619659, Int.ofNat 8216484750, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1433893738901, Int.ofNat 2974761504349, Int.negSucc 3208846877096, Int.ofNat 3492206017352, Int.negSucc 3866189289470, Int.ofNat 3785529133179, Int.negSucc 3712446944808, Int.ofNat 2380101526727,
    Int.negSucc 1012928377412, Int.negSucc 2446719621351, Int.ofNat 5602241465331, Int.negSucc 11049589524613, Int.ofNat 14925726417092, Int.negSucc 19883506497269, Int.ofNat 21009675427744, Int.negSucc 20795573966976,
    Int.ofNat 15126514337580, Int.negSucc 6730593581845, Int.negSucc 4940349855901, Int.ofNat 16944593326408, Int.negSucc 25473897898591, Int.ofNat 29716954516388, Int.negSucc 25217678579295, Int.ofNat 16315196518586,
    Int.negSucc 2641483332546, Int.negSucc 9054451917549, Int.ofNat 16018727845595, Int.negSucc 17722276760276, Int.ofNat 12664985133637, Int.negSucc 7897523408733, Int.ofNat 2539584131352, Int.negSucc 216863658610,
    Int.negSucc 486089643943, Int.ofNat 4091443378496, Int.negSucc 7125476964111, Int.ofNat 11954308620964, Int.negSucc 12595317802873, Int.ofNat 5716506075058, Int.ofNat 3750208901517, Int.negSucc 15051284099762,
    Int.ofNat 18802077050361, Int.negSucc 11107411192893, Int.negSucc 1614496903917, Int.ofNat 14980042622974, Int.negSucc 19970398036169, Int.ofNat 10900110501885, Int.ofNat 3705336861501, Int.negSucc 14797362939915,
    Int.ofNat 17416915629211, Int.negSucc 7144426522967, Int.negSucc 8695261947916, Int.ofNat 14843606489919, Int.negSucc 9864396927563, Int.ofNat 134571898281, Int.ofNat 9416024550684, Int.negSucc 11653749669117,
    Int.ofNat 3888761240793, Int.ofNat 5916347480817, Int.negSucc 9380578993332, Int.ofNat 4399247221116, Int.ofNat 3131671644735, Int.negSucc 5862858517117, Int.ofNat 1982919549478, Int.ofNat 230768619809,
    Int.negSucc 662361168593, Int.ofNat 1526816140295, Int.negSucc 239774960007, Int.ofNat 318493199637, Int.negSucc 15514081072, Int.ofNat 16916292133, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3149978821766, Int.ofNat 5946196075668, Int.negSucc 6979378647424, Int.ofNat 7383785847667, Int.negSucc 9088044092736, Int.ofNat 10363906957818, Int.negSucc 12654652905749, Int.ofNat 14719126636614,
    Int.negSucc 17103422843383, Int.ofNat 19269233007504, Int.negSucc 20447698664375, Int.ofNat 21096028853526, Int.negSucc 18984304691184, Int.ofNat 16010690032655, Int.negSucc 8999763084503, Int.ofNat 1733603575727,
    Int.ofNat 8688455484307, Int.negSucc 16965525553047, Int.ofNat 24645695126103, Int.negSucc 27247437033121, Int.ofNat 25167328800609, Int.negSucc 18497515118841, Int.ofNat 7322146299615, Int.ofNat 2582164043519,
    Int.negSucc 12265758921960, Int.ofNat 15270630902940, Int.negSucc 15145166291579, Int.ofNat 11138242241246, Int.negSucc 5967284803974, Int.ofNat 3673105030716, Int.negSucc 718971281471, Int.ofNat 152425184656,
    Int.ofNat 3241939560191, Int.negSucc 8467151585456, Int.ofNat 11954308620964, Int.negSucc 13780711257396, Int.ofNat 7440576846567, Int.ofNat 3627717342954, Int.negSucc 13924380507705, Int.ofNat 19930975409706,
    Int.negSucc 14198430349838, Int.ofNat 57975391160, Int.ofNat 13063187514470, Int.negSucc 20478138364273, Int.ofNat 15016854865171, Int.ofNat 856245013394, Int.negSucc 13385049817857, Int.ofNat 17346090660023,
    Int.negSucc 11123953275988, Int.negSucc 3941980652357, Int.ofNat 14067603405543, Int.negSucc 11989285027022, Int.ofNat 3706998473435, Int.ofNat 5075370669279, Int.negSucc 11070079971268, Int.ofNat 9315662436312,
    Int.ofNat 805512043773, Int.negSucc 10266119406556, Int.ofNat 8385419986546, Int.ofNat 851552301780, Int.negSucc 5786617255924, Int.ofNat 3328593795639, Int.negSucc 1302552177627, Int.negSucc 572408998302,
    Int.ofNat 1850537893206, Int.negSucc 376505896105, Int.ofNat 522449548555, Int.negSucc 30141643227, Int.ofNat 33349261634, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10886221730645, Int.negSucc 20804973631832, Int.ofNat 21948974132875, Int.negSucc 21108890844624, Int.ofNat 22209870424355, Int.negSucc 21180732557910, Int.ofNat 21693001181503, Int.negSucc 19863748161442,
    Int.ofNat 18893786995230, Int.negSucc 15452236702984, Int.ofNat 11996026926407, Int.negSucc 6393335973551, Int.ofNat 93488189552, Int.ofNat 6997951674562, Int.negSucc 14683040714575, Int.ofNat 20476936026915,
    Int.negSucc 25777830631616, Int.ofNat 26122546857146, Int.negSucc 24932955511601, Int.ofNat 17905497463658, Int.negSucc 10161534548600, Int.negSucc 25016318601, Int.ofNat 8318174633551, Int.negSucc 13492485340334,
    Int.ofNat 15862530837440, Int.negSucc 13085622235015, Int.ofNat 10455896954855, Int.negSucc 5825022980046, Int.ofNat 3333563620474, Int.negSucc 1563351916057, Int.negSucc 1567875689051, Int.ofNat 4255132452943,
    Int.negSucc 9913751736253, Int.ofNat 13331834806589, Int.negSucc 12595317802873, Int.ofNat 7440576846567, Int.ofNat 4329543336357, Int.negSucc 14493588719524, Int.ofNat 18766367647210, Int.negSucc 15297226265779,
    Int.ofNat 1413202034133, Int.ofNat 12164701618102, Int.negSucc 18727925033445, Int.ofNat 16570236978196, Int.negSucc 2999865803933, Int.negSucc 11190259807136, Int.ofNat 16251958549154, Int.negSucc 13113567642778,
    Int.ofNat 1894363630600, Int.ofNat 10849542535270, Int.negSucc 14328375010182, Int.ofNat 7733387418864, Int.ofNat 1621429021870, Int.negSucc 9623876131240, Int.ofNat 12164361807094, Int.negSucc 4096554750453,
    Int.negSucc 8349852411000, Int.ofNat 10570676919361, Int.negSucc 2671639169335, Int.negSucc 4007893515942, Int.ofNat 4576612516153, Int.negSucc 3290034291865, Int.negSucc 219259447102, Int.ofNat 1982485325828,
    Int.negSucc 555226659579, Int.ofNat 811691647021, Int.negSucc 56096947117, Int.ofNat 62993049753, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 6649211941365, Int.ofNat 12301300252713, Int.negSucc 12449888477676, Int.ofNat 10514541345427, Int.negSucc 9734619512310, Int.ofNat 6642448409282, Int.negSucc 4752746526942, Int.ofNat 323167964352,
    Int.ofNat 2748378719676, Int.negSucc 8321807267786, Int.ofNat 12164343961585, Int.negSucc 17857734285270, Int.ofNat 21189558253157, Int.negSucc 24908928471084, Int.ofNat 25660482392974, Int.negSucc 24893892225169,
    Int.ofNat 21391079852326, Int.negSucc 15176378240074, Int.ofNat 8211596339127, Int.ofNat 740518475722, Int.negSucc 7107596007458, Int.ofNat 13181986336276, Int.negSucc 14715530281401, Int.ofNat 14390721580041,
    Int.negSucc 11655464263981, Int.ofNat 7485078112016, Int.negSucc 5092028861623, Int.ofNat 1641797795406, Int.negSucc 487993435987, Int.negSucc 2411440319039, Int.ofNat 6263209961329, Int.negSucc 9539559902417,
    Int.ofNat 13453229708043, Int.negSucc 11392496385404, Int.ofNat 5716506075058, Int.ofNat 3627717342954, Int.negSucc 14493588719524, Int.ofNat 17674357212974, Int.negSucc 14685721341000, Int.ofNat 3912668689943,
    Int.ofNat 10517304745654, Int.negSucc 17626916668177, Int.ofNat 16839360680264, Int.negSucc 7310460869798, Int.negSucc 7696278868283, Int.ofNat 16257704495865, Int.negSucc 14890247254446, Int.ofNat 6348783913896,
    Int.ofNat 6848379357548, Int.negSucc 15860727408850, Int.ofNat 11823971721731, Int.negSucc 730599827926, Int.negSucc 8309568599714, Int.ofNat 12236608032828, Int.negSucc 7385199050744, Int.negSucc 4111823233712,
    Int.ofNat 10234446688655, Int.negSucc 6679879464452, Int.negSucc 663347869849, Int.ofNat 5274214347163, Int.negSucc 5355901721478, Int.ofNat 498243128800, Int.ofNat 1758910826194, Int.negSucc 764390262575,
    Int.ofNat 1191966448877, Int.negSucc 100064824588, Int.ofNat 114068495500, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5115885130228, Int.ofNat 10590836355205, Int.negSucc 11106065651901, Int.ofNat 12379426394889, Int.negSucc 13606989234988, Int.ofNat 15685127533813, Int.negSucc 17275894895565, Int.ofNat 19785056713540,
    Int.negSucc 21089223453410, Int.ofNat 23257842624863, Int.negSucc 23286903038283, Int.ofNat 23964203007192, Int.negSucc 21647693883374, Int.ofNat 19722889610965, Int.negSucc 14643302064658, Int.ofNat 9945743093315,
    Int.negSucc 3306079541082, Int.negSucc 2562211377463, Int.ofNat 7785109959757, Int.negSucc 11926613948113, Int.ofNat 12855180993425, Int.negSucc 13429471944120, Int.ofNat 10351047543520, Int.negSucc 8569770442746,
    Int.ofNat 5216330490901, Int.negSucc 3371737839524, Int.ofNat 2140459581217, Int.ofNat 484210751380, Int.negSucc 2022501030757, Int.ofNat 7050252418450, Int.negSucc 10359223175217, Int.ofNat 12836768924828,
    Int.negSucc 12056209544707, Int.ofNat 4657326490818, Int.ofNat 3750208901517, Int.negSucc 13924380507705, Int.ofNat 18766367647210, Int.negSucc 14685721341000, Int.ofNat 5366828822154, Int.ofNat 8613336944636,
    Int.negSucc 18510914422128, Int.ofNat 17869971607872, Int.negSucc 9639618734874, Int.negSucc 4541824958926, Int.ofNat 16818818708101, Int.negSucc 17105300480204, Int.ofNat 8281739820180, Int.ofNat 3999819264536,
    Int.negSucc 15225468014017, Int.ofNat 14606622483735, Int.negSucc 3132080600298, Int.negSucc 6873298696694, Int.ofNat 10848096153561, Int.negSucc 8978561540450, Int.ofNat 962658902242, Int.ofNat 7756661474232,
    Int.negSucc 10046603849167, Int.ofNat 3496669925244, Int.ofNat 4954248262212, Int.negSucc 6950681524591, Int.ofNat 1631430264829, Int.ofNat 1025507745247, Int.negSucc 972766470987, Int.ofNat 1649517993118,
    Int.negSucc 171163515742, Int.ofNat 198118965868, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 10709098164963, Int.negSucc 20921924622149, Int.ofNat 21533322276303, Int.negSucc 21163824040343, Int.ofNat 21669541307471, Int.negSucc 21241234611100, Int.ofNat 21213471611326, Int.negSucc 20377758492522,
    Int.ofNat 19244111798460, Int.negSucc 17600898848360, Int.ofNat 14848513414437, Int.negSucc 12195011750128, Int.ofNat 7758732498437, Int.negSucc 4434552385607, Int.negSucc 877486726361, Int.ofNat 3827071501223,
    Int.negSucc 8315312015773, Int.ofNat 9615692408862, Int.negSucc 11557697976691, Int.ofNat 10880660543057, Int.negSucc 9963026199871, Int.ofNat 8650697236448, Int.negSucc 6321500415390, Int.ofNat 5907276014845,
    Int.negSucc 3425245975547, Int.ofNat 2809754329296, Int.ofNat 543588309699, Int.negSucc 4217183806632, Int.ofNat 8423063112179, Int.negSucc 13335421060056, Int.ofNat 13592797536074, Int.negSucc 11619736742437,
    Int.ofNat 3740141817657, Int.ofNat 6808833946612, Int.negSucc 15051284099762, Int.ofNat 19930975409706, Int.negSucc 15297226265779, Int.ofNat 3912668689943, Int.ofNat 8613336944636, Int.negSucc 19352824727562,
    Int.ofNat 19311107675728, Int.negSucc 9404740177551, Int.negSucc 3437979070648, Int.ofNat 16071414079807, Int.negSucc 18546553182114, Int.ofNat 9048615657176, Int.ofNat 2544416882513, Int.negSucc 12657043696731,
    Int.ofNat 15245431906080, Int.negSucc 6482182067598, Int.negSucc 4500768375394, Int.ofNat 9686002459263, Int.negSucc 9848029908612, Int.ofNat 5148936041316, Int.ofNat 4391439366995, Int.negSucc 11718222952868,
    Int.ofNat 7343738137555, Int.ofNat 3320688609800, Int.negSucc 7508164336983, Int.ofNat 3134094281052, Int.negSucc 304315183913, Int.negSucc 1124043362364, Int.ofNat 2141368720051, Int.negSucc 280883718142,
    Int.ofNat 330198276447, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r3_e0_p5 : List (List Int) := [
  [
    Int.negSucc 8138923154377, Int.ofNat 15080748263859, Int.negSucc 15823104306683, Int.ofNat 14150273800076, Int.negSucc 14361742299870, Int.ofNat 12127783903882, Int.negSucc 11663300124806, Int.ofNat 8812909184715,
    Int.negSucc 7552032688123, Int.ofNat 4210249627426, Int.negSucc 2203943355176, Int.negSucc 1172292967712, Int.ofNat 3573799051317, Int.negSucc 6185768063432, Int.ofNat 8371221620085, Int.negSucc 9392602659155,
    Int.ofNat 10803683921288, Int.negSucc 10000626228980, Int.ofNat 10525874250514, Int.negSucc 8653340300958, Int.ofNat 8506752545537, Int.negSucc 6666638344370, Int.ofNat 5487709923405, Int.negSucc 3658730305620,
    Int.ofNat 182857751884, Int.ofNat 2819643645460, Int.negSucc 8399947622675, Int.ofNat 11865674354962, Int.negSucc 14722902919455, Int.ofNat 14002653885067, Int.negSucc 8128833562312, Int.ofNat 441492375851,
    Int.ofNat 10403610982571, Int.negSucc 17550722320678, Int.ofNat 18802077050361, Int.negSucc 14198430349838, Int.ofNat 1413202034133, Int.ofNat 10517304745654, Int.negSucc 18510914422128, Int.ofNat 19311107675728,
    Int.negSucc 8811531985867, Int.negSucc 3769403589900, Int.ofNat 14016810218387, Int.negSucc 18244950315837, Int.ofNat 10594065560768, Int.ofNat 1173540242472, Int.negSucc 10120884414654, Int.ofNat 14538959390475,
    Int.negSucc 10208392940347, Int.negSucc 1109741005602, Int.ofNat 9479103330654, Int.negSucc 10962381045625, Int.ofNat 7445296340101, Int.ofNat 1499538492544, Int.negSucc 11219178149113, Int.ofNat 9850109693357,
    Int.ofNat 426923846263, Int.negSucc 6665158083650, Int.ofNat 4828779661847, Int.negSucc 2188815135273, Int.negSucc 1136359203391, Int.ofNat 2589141716635, Int.negSucc 442391856074, Int.ofNat 528317242316,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1713515393424, Int.negSucc 2732244539288, Int.ofNat 2923833000632, Int.negSucc 1678997282830, Int.ofNat 1444642345537, Int.ofNat 346302789412, Int.negSucc 885693183124, Int.ofNat 3115198288522,
    Int.negSucc 3769185987981, Int.ofNat 6168387075847, Int.negSucc 6681656966121, Int.ofNat 8814960637122, Int.negSucc 8952851153959, Int.ofNat 10326747825985, Int.negSucc 10039871285570, Int.ofNat 10313637637764,
    Int.negSucc 9835370940336, Int.ofNat 8962022595277, Int.negSucc 8563729247752, Int.ofNat 6629878006264, Int.negSucc 5989622286696, Int.ofNat 2900139860958, Int.negSucc 852576708572, Int.negSucc 3318553848669,
    Int.ofNat 7372043942920, Int.negSucc 10922734269999, Int.ofNat 14460558632009, Int.negSucc 13584524987046, Int.ofNat 11475891012330, Int.negSucc 4240152981239, Int.negSucc 4488751142880, Int.ofNat 12293094928381,
    Int.negSucc 18750126553004, Int.ofNat 16988792816660, Int.negSucc 11107411192893, Int.ofNat 57975391160, Int.ofNat 12164701618102, Int.negSucc 17626916668177, Int.ofNat 17869971607872, Int.negSucc 9404740177551,
    Int.negSucc 3769403589900, Int.ofNat 12866813192453, Int.negSucc 17224214047730, Int.ofNat 12887465561092, Int.negSucc 893379947286, Int.negSucc 9364673209866, Int.ofNat 14166520489472, Int.negSucc 12731519037746,
    Int.ofNat 2204848242682, Int.ofNat 9589243459749, Int.negSucc 12382880407413, Int.ofNat 8090859721574, Int.negSucc 261937956174, Int.negSucc 8937459799600, Int.ofNat 10577047663893, Int.negSucc 3248330592594,
    Int.negSucc 4452881703164, Int.ofNat 6409710234771, Int.negSucc 4421031269137, Int.negSucc 910067661482, Int.ofNat 2880989384025, Int.negSucc 668982806746, Int.ofNat 811804543071, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2769679012148, Int.negSucc 5550360971041, Int.ofNat 5768464450720, Int.negSucc 6065331819548, Int.ofNat 6397583440613, Int.negSucc 6980967431143, Int.ofNat 7257485785779, Int.negSucc 8076120100875,
    Int.ofNat 8095559846916, Int.negSucc 9057673717433, Int.ofNat 8647008246052, Int.negSucc 9637653122383, Int.ofNat 8739071946599, Int.negSucc 9614062324666, Int.ofNat 8332827497437, Int.negSucc 8833635048849,
    Int.ofNat 7340170374915, Int.negSucc 6933725676277, Int.ofNat 5213767131095, Int.negSucc 3098688437626, Int.ofNat 860789347660, Int.ofNat 3362831593870, Int.negSucc 6101673808174, Int.ofNat 11002549986171,
    Int.negSucc 12807617134554, Int.ofNat 14444807735566, Int.negSucc 12597386830326, Int.ofNat 7333401302855, Int.negSucc 1040072482379, Int.negSucc 8568047092988, Int.ofNat 14466605247502, Int.negSucc 18420326714957,
    Int.ofNat 16419973901928, Int.negSucc 8055227479327, Int.negSucc 1614496903917, Int.ofNat 13063187514470, Int.negSucc 18727925033445, Int.ofNat 16839360680264, Int.negSucc 9639618734874, Int.negSucc 3437979070648,
    Int.ofNat 14016810218387, Int.negSucc 17224214047730, Int.ofNat 14036970863963, Int.negSucc 2673689894483, Int.negSucc 10140881930352, Int.ofNat 14894782862630, Int.negSucc 13121768739503, Int.ofNat 4104309132637,
    Int.ofNat 8857258359597, Int.negSucc 13315799672009, Int.ofNat 8250428665350, Int.negSucc 1218093976982, Int.negSucc 5980878666978, Int.ofNat 9884414160899, Int.negSucc 6899654121572, Int.negSucc 1354019471176,
    Int.ofNat 7497989452014, Int.negSucc 6642248122333, Int.negSucc 345546092401, Int.ofNat 2885470403364, Int.negSucc 971617885988, Int.ofNat 1198378135010, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3894443203641, Int.ofNat 6890225370504, Int.negSucc 7890554818019, Int.ofNat 7128668575667, Int.negSucc 8169531576205, Int.ofNat 7569482488802, Int.negSucc 8551761871250, Int.ofNat 8143642655348,
    Int.negSucc 8922342474910, Int.ofNat 8741812938478, Int.negSucc 9117570466911, Int.ofNat 9166476584666, Int.negSucc 8870283361951, Int.ofNat 9014265759463, Int.negSucc 7698589458118, Int.ofNat 7534197694703,
    Int.negSucc 4848108837336, Int.ofNat 3708555757603, Int.ofNat 384690975767, Int.negSucc 2992493936064, Int.ofNat 7579569779448, Int.negSucc 11024786450711, Int.ofNat 13732340222183, Int.negSucc 15564189488145,
    Int.ofNat 13395995004361, Int.negSucc 10569547358897, Int.ofNat 2972902086862, Int.ofNat 4393519554203, Int.negSucc 12376281581436, Int.ofNat 18217794075831, Int.negSucc 18281942613637, Int.ofNat 14939594395668,
    Int.negSucc 5145933806240, Int.negSucc 5964170027143, Int.ofNat 14980042622974, Int.negSucc 20478138364273, Int.ofNat 16570236978196, Int.negSucc 7310460869798, Int.negSucc 4541824958926, Int.ofNat 16071414079807,
    Int.negSucc 18244950315837, Int.ofNat 12887465561092, Int.negSucc 2673689894483, Int.negSucc 10728111586843, Int.ofNat 15876525866322, Int.negSucc 12146834231741, Int.ofNat 4314348822956, Int.ofNat 6909313689109,
    Int.negSucc 13037746961383, Int.ofNat 9069103721824, Int.negSucc 2220807623590, Int.negSucc 3629040434461, Int.ofNat 8705472462883, Int.negSucc 9665546008900, Int.ofNat 1836043727834, Int.ofNat 7746233590871,
    Int.negSucc 8419053191531, Int.ofNat 630262991518, Int.ofNat 2478351111540, Int.negSucc 1355745887425, Int.ofNat 1700024796177, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5399601346066, Int.negSucc 9922102632712, Int.ofNat 10894993361725, Int.negSucc 10063998686887, Int.ofNat 11136333006812, Int.negSucc 10268147968525, Int.ofNat 11372300312694, Int.negSucc 10352543809076,
    Int.ofNat 11310725118736, Int.negSucc 9990429679212, Int.ofNat 10473061924662, Int.negSucc 8670985348450, Int.ofNat 8193649822953, Int.negSucc 5738459411987, Int.ofNat 3786904155676, Int.negSucc 662257269274,
    Int.negSucc 2941242331041, Int.ofNat 6302179733336, Int.negSucc 10794296026000, Int.ofNat 13184458328599, Int.negSucc 16408639558830, Int.ofNat 15961361548043, Int.negSucc 14974143381340, Int.ofNat 10373730665896,
    Int.negSucc 3858883319651, Int.negSucc 3482912082532, Int.ofNat 12149223833648, Int.negSucc 17111594909620, Int.ofNat 20190063390119, Int.negSucc 17324716899354, Int.ofNat 9767852372602, Int.negSucc 199411272439,
    Int.negSucc 11669459541225, Int.ofNat 18169529686012, Int.negSucc 19970398036169, Int.ofNat 15016854865171, Int.negSucc 2999865803933, Int.negSucc 7696278868283, Int.ofNat 16818818708101, Int.negSucc 18546553182114,
    Int.ofNat 10594065560768, Int.negSucc 893379947286, Int.negSucc 10140881930352, Int.ofNat 15876525866322, Int.negSucc 11527360878774, Int.ofNat 3846480354525, Int.ofNat 4691586925639, Int.negSucc 11771012542396,
    Int.ofNat 10792070263903, Int.negSucc 3823383518436, Int.negSucc 2669975309054, Int.ofNat 7994259821417, Int.negSucc 10972604430457, Int.ofNat 4311104055104, Int.ofNat 6965281485653, Int.negSucc 9371640699044,
    Int.ofNat 2033940598939, Int.ofNat 1578600737878, Int.negSucc 1817931985411, Int.ofNat 2318215631151, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5593010095803, Int.ofNat 11105014832546, Int.negSucc 11012268009853, Int.ofNat 10668316703607, Int.negSucc 10415173674225, Int.ofNat 9645994780562, Int.negSucc 9170664701959, Int.ofNat 7756598579042,
    Int.negSucc 6930714760656, Int.ofNat 4646570656337, Int.negSucc 3312015411559, Int.ofNat 48828177832, Int.ofNat 1882311738412, Int.negSucc 5900873422092, Int.ofNat 8255188704695, Int.negSucc 12201698666333,
    Int.ofNat 14304092919843, Int.negSucc 16616994982292, Int.ofNat 17208038653075, Int.negSucc 15994131591038, Int.ofNat 13688756862225, Int.negSucc 8019175412162, Int.ofNat 2557078457889, Int.ofNat 5699786282043,
    Int.negSucc 12007850034424, Int.ofNat 17604721230909, Int.negSucc 20091022697439, Int.ofNat 17497109942527, Int.negSucc 12711187565305, Int.ofNat 2404784256149, Int.ofNat 6835172305838, Int.negSucc 15487557998151,
    Int.ofNat 20111360011631, Int.negSucc 17032088020402, Int.ofNat 10900110501885, Int.ofNat 856245013394, Int.negSucc 11190259807136, Int.ofNat 16257704495865, Int.negSucc 17105300480204, Int.ofNat 9048615657176,
    Int.ofNat 1173540242472, Int.negSucc 9364673209866, Int.ofNat 14894782862630, Int.negSucc 12146834231741, Int.ofNat 3846480354525, Int.ofNat 3711692510352, Int.negSucc 10624122643664, Int.ofNat 12620404473867,
    Int.negSucc 5752420356085, Int.negSucc 3019263731444, Int.ofNat 8178718515480, Int.negSucc 10792093009789, Int.ofNat 5588956045234, Int.ofNat 5226283808248, Int.negSucc 9312859405175, Int.ofNat 3801160881499,
    Int.ofNat 184707937480, Int.negSucc 2343112336752, Int.ofNat 3039438271953, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 769966906377, Int.negSucc 2103254453784, Int.ofNat 1069285460599, Int.negSucc 1107583652461, Int.negSucc 364788627449, Int.ofNat 932432781862, Int.negSucc 2798171198706, Int.ofNat 4047134385020,
    Int.negSucc 6183181946478, Int.ofNat 8103067066268, Int.negSucc 10216779228608, Int.ofNat 12578534810528, Int.negSucc 14117731176766, Int.ofNat 16321499317451, Int.negSucc 16465748415099, Int.ofNat 17484455376171,
    Int.negSucc 15359263219674, Int.ofNat 13989094909539, Int.negSucc 9237137547866, Int.ofNat 4849317245005, Int.ofNat 1535011843639, Int.negSucc 7892235032676, Int.ofNat 13087369174990, Int.negSucc 18122868558196,
    Int.ofNat 18462869709472, Int.negSucc 18032622875959, Int.ofNat 11962973526833, Int.negSucc 4811869689396, Int.negSucc 4065460034415, Int.ofNat 13005841521385, Int.negSucc 17070661008850, Int.ofNat 19072474106937,
    Int.negSucc 13841454885015, Int.ofNat 5608734899994, Int.ofNat 3705336861501, Int.negSucc 13385049817857, Int.ofNat 16251958549154, Int.negSucc 14890247254446, Int.ofNat 8281739820180, Int.ofNat 2544416882513,
    Int.negSucc 10120884414654, Int.ofNat 14166520489472, Int.negSucc 13121768739503, Int.ofNat 4314348822956, Int.ofNat 4691586925639, Int.negSucc 10624122643664, Int.ofNat 13406631237773, Int.negSucc 7106616735140,
    Int.negSucc 3870118678576, Int.ofNat 8970519526880, Int.negSucc 9665521659564, Int.ofNat 5709175288847, Int.ofNat 2889452431305, Int.negSucc 8341380761281, Int.ofNat 5777679046696, Int.negSucc 1600903782326,
    Int.negSucc 2903421808585, Int.ofNat 3832335212463, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5739527016623, Int.negSucc 10544809366605, Int.ofNat 11888160420566, Int.negSucc 11320819313139, Int.ofNat 13045015320502, Int.negSucc 12741124874999, Int.ofNat 14708714255583, Int.negSucc 14487757763457,
    Int.ofNat 16390898156520, Int.negSucc 15969593230106, Int.ofNat 17275136212037, Int.negSucc 16264243605373, Int.ofNat 16230342348282, Int.negSucc 14209242111577, Int.ofNat 12076330040491, Int.negSucc 8808477400364,
    Int.ofNat 4254931578275, Int.negSucc 51243164459, Int.negSucc 6149170934065, Int.ofNat 10085809041029, Int.negSucc 15616813376443, Int.ofNat 17285988266034, Int.negSucc 18834246186381, Int.ofNat 16450787351007,
    Int.negSucc 11834879143469, Int.ofNat 5644912254853, Int.ofNat 3299540632633, Int.negSucc 9810591680341, Int.ofNat 16560766566693, Int.negSucc 18224155220538, Int.ofNat 16137342270351, Int.negSucc 10695832782139,
    Int.ofNat 757234901651, Int.ofNat 7427076232318, Int.negSucc 14797362939915, Int.ofNat 17346090660023, Int.negSucc 13113567642778, Int.ofNat 6348783913896, Int.ofNat 3999819264536, Int.negSucc 12657043696731,
    Int.ofNat 14538959390475, Int.negSucc 12731519037746, Int.ofNat 4104309132637, Int.ofNat 6909313689109, Int.negSucc 11771012542396, Int.ofNat 12620404473867, Int.negSucc 7106616735140, Int.negSucc 4288755018730,
    Int.ofNat 9654835228350, Int.negSucc 8459846121760, Int.ofNat 5178281816490, Int.ofNat 532001268250, Int.negSucc 6840381999110, Int.ofNat 7733046531040, Int.negSucc 3570971608288, Int.negSucc 3459396197463,
    Int.ofNat 4647725683200, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 8583223203673, Int.ofNat 17124745750218, Int.negSucc 17166948282951, Int.ofNat 17016476446534, Int.negSucc 17053378979303, Int.ofNat 16571202771620, Int.negSucc 16480128824955, Int.ofNat 15341797719886,
    Int.negSucc 14888965313040, Int.ofNat 12720754689521, Int.negSucc 11601635992366, Int.ofNat 8114415574486, Int.negSucc 6068975326062, Int.ofNat 1303147127743, Int.ofNat 1665390258257, Int.negSucc 7022593138770,
    Int.ofNat 10365112348296, Int.negSucc 14775188506933, Int.ofNat 17231832099799, Int.negSucc 18570640375613, Int.ofNat 18455433022400, Int.negSucc 15093156083488, Int.ofNat 11303076311070, Int.negSucc 3819814166160,
    Int.negSucc 2698635687163, Int.ofNat 10420086303113, Int.negSucc 15975822048326, Int.ofNat 18272486566189, Int.negSucc 18188227405461, Int.ofNat 12319602144555, Int.negSucc 5276289188690, Int.negSucc 4245753193995,
    Int.ofNat 12776567729969, Int.negSucc 16544783237993, Int.ofNat 17416915629211, Int.negSucc 11123953275988, Int.ofNat 1894363630600, Int.ofNat 6848379357548, Int.negSucc 15225468014017, Int.ofNat 15245431906080,
    Int.negSucc 10208392940347, Int.ofNat 2204848242682, Int.ofNat 8857258359597, Int.negSucc 13037746961383, Int.ofNat 10792070263903, Int.negSucc 5752420356085, Int.negSucc 3870118678576, Int.ofNat 9654835228350,
    Int.negSucc 7954312050293, Int.ofNat 4676682580810, Int.negSucc 1213185112954, Int.negSucc 5366848227490, Int.ofNat 9398089495750, Int.negSucc 5442092301495, Int.negSucc 3963891476259, Int.ofNat 5422346630400,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4898668444267, Int.negSucc 10568899395607, Int.ofNat 9289697132158, Int.negSucc 9503710454768, Int.ofNat 7701731221528, Int.negSucc 7237923393260, Int.ofNat 4873473841710, Int.negSucc 3576922253184,
    Int.ofNat 664639974329, Int.ofNat 1562829813491, Int.negSucc 4835291540129, Int.ofNat 7878275665769, Int.negSucc 11014731438688, Int.ofNat 14348415430529, Int.negSucc 16469065158984, Int.ofNat 19030633287759,
    Int.negSucc 19002854526214, Int.ofNat 19337142016254, Int.negSucc 16270375917213, Int.ofNat 13177011371812, Int.negSucc 7270851075342, Int.ofNat 937744354422, Int.ofNat 5762136178698, Int.negSucc 12770176819219,
    Int.ofNat 16644921795078, Int.negSucc 19847285558581, Int.ofNat 17796279579850, Int.negSucc 13743756759691, Int.ofNat 6355821843892, Int.ofNat 3147328724460, Int.negSucc 10367226271330, Int.ofNat 17256977930625,
    Int.negSucc 17691310164345, Int.ofNat 14176673176670, Int.negSucc 7144426522967, Int.negSucc 3941980652357, Int.ofNat 10849542535270, Int.negSucc 15860727408850, Int.ofNat 14606622483735, Int.negSucc 6482182067598,
    Int.negSucc 1109741005602, Int.ofNat 9589243459749, Int.negSucc 13315799672009, Int.ofNat 9069103721824, Int.negSucc 3823383518436, Int.negSucc 3019263731444, Int.ofNat 8970519526880, Int.negSucc 8459846121760,
    Int.ofNat 4676682580810, Int.negSucc 1856293203550, Int.negSucc 4463507759478, Int.ofNat 10519083252913, Int.negSucc 6909838067422, Int.negSucc 4368370198327, Int.ofNat 6086307442285, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4159769961728, Int.negSucc 7749602312228, Int.ofNat 8930180767596, Int.negSucc 8920300093750, Int.ofNat 10702512524174, Int.negSucc 11145719550596, Int.ofNat 13418047152325, Int.negSucc 14120039351783,
    Int.ofNat 16592016095354, Int.negSucc 17223316889199, Int.ofNat 19344048683793, Int.negSucc 19412180337277, Int.ofNat 20350762046705, Int.negSucc 19255495356447, Int.ofNat 18053152758564, Int.negSucc 15299638405053,
    Int.ofNat 11303795329312, Int.negSucc 6899220751580, Int.ofNat 462587567705, Int.ofNat 4638660532370, Int.negSucc 11530771170203, Int.ofNat 15317147509273, Int.negSucc 19228202666586, Int.ofNat 19365250842649,
    Int.negSucc 17147732696693, Int.ofNat 12676747561266, Int.negSucc 4473017773496, Int.negSucc 2489825621288, Int.ofNat 11371172191805, Int.negSucc 15936582601855, Int.ofNat 17769471181378, Int.negSucc 15822530960374,
    Int.ofNat 8059851075475, Int.negSucc 884259043219, Int.negSucc 8695261947916, Int.ofNat 14067603405543, Int.negSucc 14328375010182, Int.ofNat 11823971721731, Int.negSucc 3132080600298, Int.negSucc 4500768375394,
    Int.ofNat 9479103330654, Int.negSucc 12382880407413, Int.ofNat 8250428665350, Int.negSucc 2220807623590, Int.negSucc 2669975309054, Int.ofNat 8178718515480, Int.negSucc 9665521659564, Int.ofNat 5178281816490,
    Int.negSucc 1213185112954, Int.negSucc 4463507759478, Int.ofNat 10914683814381, Int.negSucc 7717244013554, Int.negSucc 4630472410226, Int.ofNat 6573212037668, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 9944214684545, Int.ofNat 19963142811400, Int.negSucc 19977747405870, Int.ofNat 20035152154856, Int.negSucc 20116011989056, Int.ofNat 19917422888250, Int.negSucc 19912524501511, Int.ofNat 19094284482733,
    Int.negSucc 18730844634522, Int.ofNat 16851899749268, Int.negSucc 15779608780517, Int.ofNat 12454245497186, Int.negSucc 10361877351897, Int.ofNat 5511456629985, Int.negSucc 2341004618291, Int.negSucc 3467224809744,
    Int.ofNat 7248450640890, Int.negSucc 12548763164942, Int.ofNat 15779294315982, Int.negSucc 18384458991106, Int.ofNat 19425366366915, Int.negSucc 17389473494108, Int.ofNat 14962371027278, Int.negSucc 8247416015104,
    Int.ofNat 2710539958864, Int.ofNat 5502144287812, Int.negSucc 11370207309679, Int.ofNat 15597335768645, Int.negSucc 17656244192833, Int.ofNat 14178878706483, Int.negSucc 10177140202195, Int.ofNat 1596300340460,
    Int.ofNat 5649739706209, Int.negSucc 11209861707258, Int.ofNat 14843606489919, Int.negSucc 11989285027022, Int.ofNat 7733387418864, Int.negSucc 730599827926, Int.negSucc 6873298696694, Int.ofNat 9686002459263,
    Int.negSucc 10962381045625, Int.ofNat 8090859721574, Int.negSucc 1218093976982, Int.negSucc 3629040434461, Int.ofNat 7994259821417, Int.negSucc 10792093009789, Int.ofNat 5709175288847, Int.ofNat 532001268250,
    Int.negSucc 5366848227490, Int.ofNat 10519083252913, Int.negSucc 7717244013554, Int.negSucc 4721265986898, Int.ofNat 6830985058753, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5633699647899, Int.negSucc 12304822187929, Int.ofNat 10766419025744, Int.negSucc 11270798007912, Int.ofNat 9201464374943, Int.negSucc 9070147177643, Int.ofNat 6421370705428, Int.negSucc 5510657463716,
    Int.ofNat 2296813419518, Int.negSucc 499647049840, Int.negSucc 3083988001828, Int.ofNat 5706392649958, Int.negSucc 9156090638897, Int.ofNat 12211005367698, Int.negSucc 14654901057595, Int.ofNat 17304509476167,
    Int.negSucc 17643608177880, Int.ofNat 18693310273696, Int.negSucc 16071883939758, Int.ofNat 14425485511189, Int.negSucc 8993558152856, Int.ofNat 4478444541584, Int.ofNat 1964748762013, Int.negSucc 7801852830790,
    Int.ofNat 12070082947004, Int.negSucc 16047976866564, Int.ofNat 15329088592752, Int.negSucc 14363450845023, Int.ofNat 8787553971438, Int.negSucc 2783675583838, Int.negSucc 3620912040860, Int.ofNat 10215239211518,
    Int.negSucc 12349969688074, Int.ofNat 13324444167967, Int.negSucc 9864396927563, Int.ofNat 3706998473435, Int.ofNat 1621429021870, Int.negSucc 8309568599714, Int.ofNat 10848096153561, Int.negSucc 9848029908612,
    Int.ofNat 7445296340101, Int.negSucc 261937956174, Int.negSucc 5980878666978, Int.ofNat 8705472462883, Int.negSucc 10972604430457, Int.ofNat 5588956045234, Int.ofNat 2889452431305, Int.negSucc 6840381999110,
    Int.ofNat 9398089495750, Int.negSucc 6909838067422, Int.negSucc 4630472410226, Int.ofNat 6830985058753, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3180818350473, Int.negSucc 6087831231395, Int.ofNat 6906881274560, Int.negSucc 7090728459031, Int.ofNat 8492448804445, Int.negSucc 8995551274706, Int.ofNat 10936386352521, Int.negSucc 11545283926876,
    Int.ofNat 13840723055671, Int.negSucc 14237175129627, Int.ofNat 16491797658437, Int.negSucc 16250239696231, Int.ofNat 17824777758308, Int.negSucc 16483785044806, Int.ofNat 16577724927449, Int.negSucc 13828076160067,
    Int.ofNat 11762053232859, Int.negSucc 7741136083627, Int.ofNat 3450022779852, Int.ofNat 987801057255, Int.negSucc 6436940154059, Int.ofNat 9745381723666, Int.negSucc 14063786398333, Int.ofNat 14599426490092,
    Int.negSucc 15156062118645, Int.ofNat 12280876030968, Int.negSucc 8001155266598, Int.ofNat 2998824646113, Int.ofNat 3849052720796, Int.negSucc 8070784487984, Int.ofNat 12354312109756, Int.negSucc 13045989906479,
    Int.ofNat 10702197760440, Int.negSucc 7293201599784, Int.ofNat 134571898281, Int.ofNat 5075370669279, Int.negSucc 9623876131240, Int.ofNat 12236608032828, Int.negSucc 8978561540450, Int.ofNat 5148936041316,
    Int.ofNat 1499538492544, Int.negSucc 8937459799600, Int.ofNat 9884414160899, Int.negSucc 9665546008900, Int.ofNat 4311104055104, Int.ofNat 5226283808248, Int.negSucc 8341380761281, Int.ofNat 7733046531040,
    Int.negSucc 5442092301495, Int.negSucc 4368370198327, Int.ofNat 6573212037668, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7851685008018, Int.ofNat 16593140213594, Int.negSucc 15810357506610, Int.ofNat 16740895020064, Int.negSucc 16037437932749, Int.ofNat 16835590831967, Int.negSucc 16101267722076, Int.ofNat 16479320431558,
    Int.negSucc 15536965798703, Int.ofNat 15112236722003, Int.negSucc 13753230204829, Int.ofNat 12128933131158, Int.negSucc 10187582595104, Int.ofNat 7126866903423, Int.negSucc 4601145993940, Int.ofNat 289136155285,
    Int.ofNat 2519380825326, Int.negSucc 7220667020971, Int.ofNat 9629986530620, Int.negSucc 13153937409722, Int.ofNat 14214030613131, Int.negSucc 14770262646346, Int.ofNat 13658583881130, Int.negSucc 10318836012378,
    Int.ofNat 6949950683106, Int.negSucc 879574340224, Int.negSucc 3592016153297, Int.ofNat 8898068537641, Int.negSucc 12165634746675, Int.ofNat 12760419161501, Int.negSucc 12410441613535, Int.ofNat 7390656614300,
    Int.negSucc 2821914055112, Int.negSucc 3647803428832, Int.ofNat 9416024550684, Int.negSucc 11070079971268, Int.ofNat 12164361807094, Int.negSucc 7385199050744, Int.ofNat 962658902242, Int.ofNat 4391439366995,
    Int.negSucc 11219178149113, Int.ofNat 10577047663893, Int.negSucc 6899654121572, Int.ofNat 1836043727834, Int.ofNat 6965281485653, Int.negSucc 9312859405175, Int.ofNat 5777679046696, Int.negSucc 3570971608288,
    Int.negSucc 3963891476259, Int.ofNat 6086307442285, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5626273664477, Int.negSucc 11865155722380, Int.ofNat 10896261049246, Int.negSucc 11178176129534, Int.ofNat 9770842265138, Int.negSucc 9684912999435, Int.ofNat 7729952748846, Int.negSucc 7192097660862,
    Int.ofNat 4612908016171, Int.negSucc 3534761566378, Int.ofNat 381958267873, Int.ofNat 1253848569686, Int.negSucc 4684520266496, Int.ofNat 6721413144645, Int.negSucc 9796379386799, Int.ofNat 11805820389293,
    Int.negSucc 13583532487008, Int.ofNat 14845493803778, Int.negSucc 14349788386398, Int.ofNat 14016136870708, Int.negSucc 10801018292943, Int.ofNat 8317090127092, Int.negSucc 3137557387686, Int.negSucc 1151277540051,
    Int.ofNat 6082276643702, Int.negSucc 10489772335664, Int.ofNat 12306256864352, Int.negSucc 14148412540642, Int.ofNat 11297871781098, Int.negSucc 8526631757310, Int.ofNat 2688739524795, Int.ofNat 3656606485613,
    Int.negSucc 7925203562347, Int.ofNat 12732516118791, Int.negSucc 11653749669117, Int.ofNat 9315662436312, Int.negSucc 4096554750453, Int.negSucc 4111823233712, Int.ofNat 7756661474232, Int.negSucc 11718222952868,
    Int.ofNat 9850109693357, Int.negSucc 3248330592594, Int.negSucc 1354019471176, Int.ofNat 7746233590871, Int.negSucc 9371640699044, Int.ofNat 3801160881499, Int.negSucc 1600903782326, Int.negSucc 3459396197463,
    Int.ofNat 5422346630400, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def bx_HH_3_r3_e0_M : List (List Int) := bx_HH_3_r3_e0_p0 ++ bx_HH_3_r3_e0_p1 ++ bx_HH_3_r3_e0_p2 ++ bx_HH_3_r3_e0_p3 ++ bx_HH_3_r3_e0_p4 ++ bx_HH_3_r3_e0_p5 ++ bx_HH_3_r3_e0_p6
private def bx_HH_3_r3_e0 : List (List Int) × Nat := (bx_HH_3_r3_e0_M, 8851725207173892)
private def bx_HH_3_r3 : List (List (List Int) × Nat) := [bx_HH_3_r3_e0]

private def bx_HH_3_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x199b9191b4e1316e70 0x3396bfe46d91dfb63c9f true 0x8c8982b0f2bc333ad298abfcb82c977fc5beb3ab8ba211d7d70a2ebada5c644fd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005eedc9eecf6a9bc466d160c42264f04c765c2a1ec5ea9795b2ef5673b090a14bab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009aee9277a692e71582c9353eedd1232c29e7b0f154fcea1ca33d3d734f4a30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128571cb97a3fcda892a59684a878f9ed410c294962981fc74855120ad4f713c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013cddb625d581a153ab8ec20f2b993cd543165153276e02b235e5e15a5fca1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a725f9fe2e8b779835c72aa097fbf78fe2cfa64e685f6090ce0eb888019a753cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067b64da7a8de7fc2a2191281bb49fbf3c5cfb6690444f9effd05114be09d9880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000151b22a1c5f6c847cfa67728c6cce51dc0099b260f6cf2a5b4e1ed57477d016ee2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d01073273197a770b2a68350b6a1f5f7026a25258c057419253e67df7e60d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8888f52f666fcfc252b0b680436072f3d0e3fe4c28120b6c27c9a7b90bbd3610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d58a25a61c56d952f3a978802bf4caae641856bed287d1848c93b26dfe0380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000387c9004374c0b81c981610b2862bd8f28f549a126edc306bcf03d0b57bb9690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081ce5354eba7edb275a5fa0b3282950e2c5fc0bc6e20ce463e02dbb77cdc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d593e11da6727e5a57dbeaf6edf2ff39b9d1bd61a76df06af4516f41c4c0de000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003307919d421352f44c633ed72568eaa9173b9b03ed4174d16290633f5cb900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024d7a2d0801dd35142dde45db60a1927ebe8d3ccf60d00ab4b3b6ac38d0ef4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbee2fa3d0dad7f0855b68615fce447532faf6a60a0ae0b856961d1eba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c223ac817a0edd92794e7f2bd021928dbd39f4e851f41ba02fc0c49925200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a40e028751a25eeaff5fd4993d952aa1d23d2f5fd2e769713f982d5e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078052b3222bf084a009e641d51ba964653c85dbea830a5bf181f0bbaf38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f54a92ab0a42e7fba6feadb058b8221349c588e88e358109856ce06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009253dbcbedc5d58cb3469783b9abe15346bd0fc23af675fd47a648bb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a127f3a0276ff9ad8d5f63aaa69cff0fc39e1aa9765e6328d0168920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b511281ea3ddd4fe71b8c6c3cc70898d11ee5bd2141ae2878dc6b0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf2657027c38ca2d715d961b0bdb1b34b5efb1ac02617785aea5940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000683de41d5a69ed9805b2814b1a2cf736875d8d68ee6f3ae579d76a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc7e3ef2cea9de22f4a0fee0880dc467192face90ad178864fc90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d81a5c24825a92d4724b8facac0115f94ec70d5bbe4f4ce78d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009bf8695d92208732d9d654f8e479bcb19b5264df07f0e22d33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca359584061db76294aebfd553e1ffe1def04a7fcdab89809a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c24535991ce9e79907f612b7db5dd75b4da90ceef168c9520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80a84ef606a2431a0380f3b52dbd4222ec3c2bedecb3f52c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a20b7e7bd440fbfd8a4f7bc27567e11d7d244f6e49b6738000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003053656775cbfa392b6fee09be2c55b86a3587bf0cefcb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed87786ed52d5fc6dc7cc2cf71a78f76e65288cda738000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad2a21ce2c2a7e353c91d2cbe23f963710d50d929338800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040081402c566c35dc549ab822c4e5a6bc81c9889bf100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dea6a687611e404f7743ff0ffb5366d9d43aeb0768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0e54371a98eb4b09e26f6f34d61966f043b96fcb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f05fae0b563c83e7255a849d575fdb99628e336c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb62a859a92bc1f89ce55244cd6576e92f629400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063b2f2ba903079fb934e60f955d75dbf527a580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000381cd3d4d907d82047da4d6c366b2f15c6d6600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000743a0bfb42cdd3091e19a8d824f5a6a8b7b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004624c341f7277ae4886cabbc6504d86acb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006131165916ad131d5d133c3ebc392fa680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b1ac7f9879d4e20f4dd7433e5cadb6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037880bcca3cb908548d8f0d62c7c678000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef65bd2e3999fc3ee720b555018c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001372f6f6ff12d7bbe1cbfe7a7ab400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089dfe6e2851547f20f759ffe500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000320171965c0c58dcf94ffb7f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df5d138ca436597c2ada460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044a9dd085f0d2dd46c2d 0x1137b841c90db4617f120bc4a7730ede4b68c6505e45aec0c018042404eaacbbb080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023874ecd06ff017c227dcfb6cb7d82bd45230be00102993b3df5ef38e3d46809d38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc700c007897391d7e36a4f4a7252ec336278b427413e06ead4d30ea74a781bfdd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004eb905f4adbfb6a1e8413f49179651674807fb2ce1396b7694e3e00a3959b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018079272be003a359a9b0c58d7f92245e449bbb1c00296c0714ab5a4e22b447c3f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000349b19bd205cc92e06467fa643298cff562292e5b9f9a96aa71464d5e98c54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001932a2f329378582cb3334b4981edb3c5bf60292aabf34e617cf5441d503d27574800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1d142b58af2f9f4fbe583c9316b45d607216f63800f58303fd1f41959b5fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbafd27c18c1f0c4d8d67aace18a63403d67ebd8d7513fcd79ec027522dc68694000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2aefba86f1775e87b8dedad10a720994b96855b74b155955f0bfbc9fd7c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000663221c6ff9778e6748b70a1e4698629058ebcb0c286f70d6d84a188be306eaf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b09e25150952a4290e2a602e06e9782f556d6f0f87d19c157376267c62f2c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9da900c671b844e71ddaea7266e2d09788f0cd555702cf5e84f905550dd598000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055972c9035e928c6a05f51bc083e30ac3ef0767f152d38c69c9dbb7c59e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c1a424f450f2ce8ff4aeab2903f67965ee3204a05c3c464f3bab0088ce461000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb010615f605ee6d2f97b25302cf74e482e98fa884ccdf8f4b9714780200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000db5d4f5615be86ee13eeb5ce8b786e1b20cf89a5fc94e5e1ae5ad42c94ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000645b577bc97a520c0f313bce990287324e83aa7d2b5df284d294a8150c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018b2453607b7b33c1fd19a3b3597a1940a2c23a499c8676757cf791672e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001077e238408b55a72fb734783ac2aa3d945c6af9f5badac9a3949fa0f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022304679d707efd769f2427785f0ca0098c806324cfdff7fde66436b98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201790c4918c66aaa2d09810b418e7d6e9e21efbb2d624c1742c6d380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024cc4ee7eccbe8fee7f75522c515e45f308d7bd32fd942ecb3464be6500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f3c255d5d6b84f0050c8cf997235435590902f915e0bfb1d6e1f880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f0a3bf0283e2e7433d2b09b0b83c3386a83649c75f882e17e85da24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003527e7255c1d74d1f4dd71238daeecbfe7d186ddafd124e56893e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149e7f8e5523beca516a6879fc4e02f4efe4eea4a8bdb79f76615f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e19a2ea225875594f7fcab15599f303936016ba5c291ee2b0b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acee7b679a00ea4d16ba32dd0a5d52151fee7d578c850e02f108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef1212a478fc5ff0f741baf695c6a36143c512750cf3146f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000477ce96c3f7946fc8fe1aac27ec1271e1ccd0f7ef02dcfdd4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001015f8dfdf0e681807253039d1b98a7652ed07bc3609d09cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000173b8d63b717ad0b73c1a9751e243fddd641eec0fb51da9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006761e21bc550a3a8e670753febddcc3f7e46abfd81828200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e6ef41eaa525234dacee97a4b9082ca793a9e708b0f08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe6ac21c1fb30908fae02b10674d35201b96fb62c8d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012999095d777507e266d2dce2afa5bc0fa03357f1b710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077ddcbf3e8dc22910d622682c8b7583b55989adbe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cf585cfb31200edc82d34315ea3234e32d966ab8d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152322982ca4d5dcfa8b0466e1a237c0d77d3576c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000523e9792a8fe2433b98f9f9117e7e03d18f5d6d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bf5aa4438b49a5fd6db564bd104103228ee3a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ffd7f5a8bc3069e3ef772e33e8f774c233da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041ae592e20481ea91897d08a96c6196c18e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f0acf220b33dbef7a32ccbec781442f680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043e88d67c2e049784af5146ed901c31440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d67e0c6a8ced3a317907a4de6ef3b4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dba9926d484cb81f5b6552b3d24ed800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235529a6de6cf4435fa91cde3565e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011f17493c1184b00cff20bdb5ad40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e26f76dae6b307c4e8766052c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003424c2116a613d1c4eec3f520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba7fc5a002e0396ee95e62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d987d0bdd584d215c0a 0x928aff5422e86819385a1f9a8f9a824d6e365c7346c9ea718c399b1964db6b0b1b820e0c560f83dbeaa2dea15d3727df93ce5d763 0x137c0c5080692405039741000536798e96501732f95a3f7615aa45ab78b3ac2e55c5d7b26b960476f76339d62e7e8d1370965f364c,
  BSMonomPM.mk 56 0x2973b14d6a34173604 0x240cea4c659b4238acb8 true 0x4bfec4a70c5a121db8afef5e4904ab08d12b531ded95bd6385f9feb7bc083cb9f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000353010a59e47b0870468c6e55b273ecc72e24146ad687a1be77c667721a820f67400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dd60e94ffbe01d450a2225dfdf83aa1725c58aee055d80b81a4ea746f6a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac0ec54d8292583a6fecaf2c77265606c9e90974fc4f675c7e29d90c38522d59780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008574ca25435de78520236e6d01226f2761cf928affdf87ff1ae7d07378d1e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fea1a1e0bb78c2f0f74357b8ea45ee8d7738bb048cb556bf27c613fa5bd8e162c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e0f8f53a2150cef076482a1cf2e9f9069cc8831d9ca710cfcad3e36961f07800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2a64776721d72f93500498ef478c645011b5e3bb5e3598008707d14bf4a6ed9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000615f4dbb8fa6a4dead416b7de9bfdf23565483d0d5acecb8b38af103e365540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d0026204522534e57765766e9e3f05babb0aea12bc6d876f67aa2631f876d240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000693cb720eca7f66f03c25c855fc108872449776dc6da34fa09f935e75a019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025e3533361663fde0ac4a09d0d935e61f6b40bb9c58d40686ec0de7a89a80de80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000435314d1d9b309554980b6541b6201bd99f841d13986f9530b6042f8ac80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000949bbe51dc2fcc06dd331231eed28f5ab45a4cab48ad5845d79c0d2c212f48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bd6963a21d414d96221b4b5cab625c77638bd2e8e6e72d07b470da9edba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a99cc767a29f6e09ab195ca08d350be7dcd0bd46feb9086b2998d9f705e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e210abedcaef7e41dcadb4dd61c2c85c4d777f547e0e78ed5a82e32f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000390f07b996b2df6150958290aef42d854ac91638199e4bd0faa14914ac400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000197628b8d08f27381b28820911ec467a5ce88817ed873e44a03470d7480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d661637586bfed158ff3b5fdd20eff0dec5e94c302a643b50257f1da10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c54ca7a2c1abecd4d4a6d75d25fde62edc9f29e09326c7444eb21b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007646e1a727a0e085cc78eb205073b2c64a0a65f357ffda945b585a7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b1007df52338020e8535cde55bab1c0c6d9cf6b7482acd5b0543ae8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007500f61ac6a46299c88b42bf0c42e8aa1d0b306cbf79a172747c0ec80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090647a953cbcbbaf3e4e6c4c493551188c271d95cf317d5c47cc1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005afc4f99d1f9be43599e0fce6f78f929c02aa05016c6a482678544000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095796ec494bc039e2593e72dd23a380d21f42e50e5680473d87700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037cd29442c3cc59e038259837218b361fb14ab35b6b44bbec9cdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007778307a3e32a6519a2129e2d8840009174ccd41c8671857bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b00fed2d4dc478d84cd78a011a704b6f7fcf1763b109d1a4d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049e4047e253176832c31b940f8f594268a8576c422bd93de60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a49be60a3452eb586875f807e76d84daefccf0a096133009400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000235203edd8e0b1e841f9ae5fe04249a8389e8256b3b5c50800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000311fb1f8e10b0e7defc81356ed7998a40fc4809fd8d1a6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cfc7e7c841b075828dbb8f077c2c555b49017375748c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b644d552602cf38d61c88f750fb28447c6e9460c6c2280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a4239c23ea7b5276c6df2de56c31f6f86fa3db08080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000207b1f3d41d523868fc5dad68e74edc2c31b0ab76b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4c15da763a74684e471ce0be0dad745f47256bea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004620f59f9b60365dd6fdd99092767ca39e972adf800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eb423b41deb7b61a819ddeb13d3b490c8a213c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007081b03b56ea45a1caf9398fe595efb14ecfb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000374610c65b5bfb9b45617a99e86f312da475e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082d742eed50a8be1b19e2a9aad7fe11fd5e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045406ad0f64fb67f1c2bdd0602cdd15393000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a8979deac28a2457ecff6204c0ddd1a40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003940cf4fa23a7aad13c04e174ff43f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000396515c46b7fa874622076583d94db8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8f53795e874ce7bd8a15315b9f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125e1ce58bbf52c520ee7ae0a4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072c85afd6c3d1e5e62fdb9f09800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c83bbe0a95eb29cd97ebd2900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b635ddc6a5cc7ff281c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000363980db674dea0432c6 0x9259c110dd25c623accf3ca5d9e3410f7eac16f6eb77bcb1156529caab9989d0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138e4a48eb83c8a43e12f8baf5866e8f60e81c21b10fc1096ed8b5d95d3b61c408c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b79af74afcecc61873db02b7fd83d1748a17b22aff924ace9fca89c69ceab43a7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204780af12c26a3969e87998b1c88015b0c4c571afacbd36c132340ba4921400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3409a0d3c3388135b2d01de5d35692820075f24f150752c582c9c04432e6a84880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c0fed20538aefcd196fc6e6327188f323301f9fdfc2dfd96c31d1a731cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f700436e159824ef4c71a6402c8f5ce7183a2d935e6783d481fad144695f6ef4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049c760b59847b41b7c6dc4b94fa379888c0d8ac3b4f7c32b707c937b4f8a720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009fdbdebc6d0fb0a6c6a8af5042642a0c2eb7e22557d6c1f13b0569526da9f52fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cdf605d8b079d940c491e12fe440fb42d585496b78fbde01735ee1dd9bb60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000434eedf060df1ee17f36b6f164641970451622af1b68cda88c31b97e8c6a06840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000594cc6da022da0f781852a3f50d4cbd228ecf6675f8d5e5651e2f4a5257340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138c6a083384ac8da24c1419faa711c1f43d5501a29de047bb933c2e6b9d764000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d87dee67325a560c2171a2be9c26bc12e2441ce367b2c80fa10c60d4a04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000414761debf2ee52a70dcb0ddd5275112f88ed5c59f2ed6d5ad92fcbe8be2f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7ce207a4672ebab4c61948bddb9b5d0a3e04da8645a8812d78366349800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a15c0c531567f99c4fa8a015513c505fa61092098cf365275e4d021717e880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003affeb83439754a6aa1a6d9fb01b396e0265265ed6bf1a144045f60a040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012dc09efb97a3570033f730373e4336f7deaaf430a40c193fca092ed9cd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2ba2de83d7aace0a9998532a1ab25e4d23901e6863284fd38bdd7f700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1d2e7a10da81008ee832bb22112ff00cd5da18ead98067c5cdab90a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014cf60814b861016b11a2cd75c9572cca0407bea705aeab112a04b94000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e514c3caa40e410017fbc6f7b77868184de0ac342b3523fbe85ac4e8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020252fbb0ccbe0115e8a9d7659cd8e407172a6607f923b54a07ec6a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a9334e07260e982e1b5c3378236d0c51edd7369f621f04e9f4639cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025f20099463a2ab84e9ec41db37ff50f7ffc2c1fbeb0fd2c06fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125929049cddae3a6f0b6b2750847116b6417793636859f749f63a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000227f8b24f7c75b2a24357aee2c24967974fb667b8cecaca48c9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ff3ccdc7ea1fd7cc6d5b790966dbad21421a4e72814591180c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001840ff271c49a848f34d9a3a2b8f6cf91758e5b83b7e3c6a8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044b6435d7320c42cb0209239e4ce16805ca4055839b4c59a4c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3148b0461f923f34088d3d39c003a5511bbb6b5dea31da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017300bf78267741dc86bb8777dfeba9f575aed442a8984e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005890413bdb094b8a40fb687a345e978f26519ed8380fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061b72db6104218dda5211fd2741472411a700452aced4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c792fd6b8cbd7bbd6b49c4785770b4c90f00534064780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013e56a63a693dcd3aa34ac76cd37d00574db9fce1c96000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f0aec18782aaa9c553ac1175d4e0b30f6b4db1d58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003177cc504932b6767563a4d2e9cd5fc35969cf4b6a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001434e3be644e9d63edfca49ccc96e4494c180de2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c4fed2214798c64beffab4cafefc16b94ca4a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aff4a81b2edbe4f5eaee6766a1d1ab802974800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e8a6b03e1699d4b7b49b96a354e5a4beff160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040eaa8cc59dade0f65bd3f324fff25369fb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bca725b2fbd3638e4dcb004ee46ac506000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429e373ad123384c03d7a74198666be7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052c0f293da20427f4f4a25ed9d5141ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b6b3eae5834086b9613fe0d292014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230148d3655b5c1a01ef7a4619fcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe2a3025b6ba9bd45b57c6d8b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008081b52fdea1d269ce06caf89000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002729a670520d3c0915ddc7160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af3f39496653efc8707fe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fb4a669b9e3b5ecfd26 0x4f5c96996c28638da0013862376a12c0a20a9d4ec8d53ae54c8a32074415e5e8ee8a6ab475b3698a6e8bfdb317efb5065da16bae6 0xa6546943934c87750ae56c753829a3dfacd19193e3f25c48909adb0daa71ddc733f5e8f8345374182ae3add76dbe52c77916f976e,
  BSMonomPM.mk 56 0x3805bfb2f2710e1da3 0x18c93f51a9e3979002aa true 0x32550465ee1a1ed2e166dcf2a8da1aaac64ecc55c65d0395524d62e3c158b3cc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002115da44e327585e29142e8a0532d0cf99dea3a942a47a1f837716fc38d1d5e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063bb6c453b59aedabea12794f93e643f6c7fb154a0c1c9787869ee9d5ded6444200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044a07469f730814f412f1410b04185c94ea93d049beaf53003c91de98aaf8a2fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fb30a2641904597dda83aeb4c8ebad5e880408e93286c3535d8cf96dd8cb4dc300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016dbc6ea9b60192ed4d5454f8a8c05db9085562eb123ff74816b6663c6513dd918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003debff2c1c83b1b6c6e087fed9143e565d9127e1a84e059929bc9fb4fca44ec970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ed79c494df60d2142659d1dffac5745fc96482cff1cb98cce804d01c5f48b6740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e129c3819573253c897b41fec5b514c4c41486107097aee730a3133701118e5b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000314f1550718801e5a4151c5f3c93ff598f8069d1d64289934987686129ac4820800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024fd2eafaf1d736291fa0e9ff31bccf93b98048356df9e20221e524ff4b79914c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee213d6c5f8632f29fec1af65b7b54ba1ad767d5d19c6c96908efed76bece6e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e50f957b1d508d0d830b049578363b28447cf3b83daac4b87a1dc021285161900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9284f5ae9545dab79498f5bb54a1de0a5c094346c3d60147cf313e0d371f98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d10c9aedf5e40de114457f4095801346f4390959d3eed1909f36ae5784ed4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000386d4192174238c3c50f486fe6d5c457e7739456dd0ca0806ac3997ec41b540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bafd5dd5cb4e576ca868f8c64a6575d10c20da1d4b05a37fcd83620e13a160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5c4608ae3515dab4e7ce0610dd49e325fb77e759d88156c4bf7530a6266800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a7c5446b72b7fc2353759e990b79dbcf2d4cebd738a50a8f53f36c22934800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0cc4319ddd38a1eeb26c87edee07a21398fdddde403ee221eb7c90018e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d7921528af6a0b78174a1e8814cb88349c498e35bc72b8efa9498d53be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030a51c12b74b96b9f6aafe6f95150688ec4f2de9c269d2dcb4c41d3267000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c4360b0a17f48bde7e14f4f7921467727e70a351947d4e3048d4479d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000431edad0d3129aa38dc1c9a1438938070aa3e5b18fec0f1a6f98d83c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ea200d683a99616293fb7fd44463f4bc58b3f512a32a218f26083ea80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047dc3629c9ec670dc99699f13e072f22e6c25fb23e9b63c8b784bc14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033cbec957ca7d7a1daa8e8e1060cce2c640bf3818c182f9a2e7b48400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c244cc1919c86e971c994b6f9359aa2b904810062be7af1ccd293000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000229069f9af325fd752a21ce8be209b8877ee886222596ebc305b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000278312c7a0c3d5945dcbed051ce2014fc33145d3f7f06c24d3e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012dc5606e23010a137c948471ebca68d05a38b0dea9c7bec76a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146666d71812217df03519369a95d4a6bd3f7e0193f57ff16580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000881af994a45e8240bd471aa5ec5e19c4dd83a8262115293b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000842f8a8edec6638516fa63af26fe450cf4d0f234b67d97d080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032f738acb62e8af63de1eafe5bf73eac63dd5cc6a3b998e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029c85f60fa210d162f4df32170d84c7e59f02c27a231d7200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc19e3a550ccf0232aa83e1d03c2586c38d488fbc59e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a392388a1ba456b57bbbdac0bd9568b5cbe1fc6ef26a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f4181e5bd2e80942474583b3d6aa1161022e54201300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e9bf164d073ad754f527c534137cba9b834e3f4d38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8a006a51e0ed5896fac7e6c634ea2566df2f903500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044f321a2bc99e08f6b886388638b7da7337a2e25c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e5c4ba7c5a320429e1d29de60566f3f2ce3c10800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000724ef351120860a424f5f60cec67cc75b8fc62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035e0c2f48901bf60d04740a1a6d7d96de244a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000875f617b448fefd34d911ad605516b543fe800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042aa0f4f12fc4760050ad54777bef31970000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006dbcc01162627c83a9d4c06f89219d80400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035cbe83af2ddc8fb24673fb40c775692000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038eebdea0e65b4503dbb3920a68fc5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199c769a74a04157d857bf3a97ebb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010bafca88dbd63948518ac8da9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006131f5b7fad75a93becd612bb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218ca99850681a9478388b1500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d74148b59e2c335a4ae560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d55340cac3b1e95999 0x192a8232f70d0f6970b36e79546d0d556327662ae32e81caa926b171e0ac59e6200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010ec513584f0af3c41d921f6159280839cc2f3af7df57e09bfd73049dd3a65634c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104fb333fef0c2e0c90c007e0c0dcb03320b5071217837ae0556b56183663a4490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7d06c361f9f3787b41d8abfd61958f887ec88478ad974ccbd99b067fa73cbf570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c96f7aee695875201d44fc9744ba482b0f0056a34831f8af7974a254324929b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002407355d8234ba04b052ac60fa7169d13107e1c96473497db67e6c114b7e5429980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a54ecd59b7699376f761e251b9ab5b655abd045f4d4f23389f9c2702dffbae600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033a83194b915d8b2193f21381d09499ed1b2dbd0d39516126936f39cb8418610c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032ce7e2818bcd4a66e8cf947b812ec27ada03b423f9efec54becfc25ba35ac870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000295f5c0fc69b4c791653fbba9936f1619c743f0f38ceb75a455ffbaf3932b2398000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182f9979d7f1746f7ad17d2a5d3abb29bd304fa9fa9d3a11e6652b6d5da710c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b55d97c386d2bdb55082df5ea53ac4537535979b3b18d6527c57ecd257b8a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b8d9cf8d1d1b01730ffacb19d53ef64e12ce599493dfb90af97f5e09bb0170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f4bffe4aa4b6ce413092215f3a92cfbd6a1a25e0a0905383ede1c1f1fd8658000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc932463f7663052895bf0429c6d3843c2ff71a2e541f120bce0a6b5f08d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a560f710adfa4a758ab5d7fe842a3a5637290f44245fd228b423a5b92d5b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048f4bbc496529c6aa4e8abf4520935b6f4166ca15d5078f16723d0e3b8b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048b5cd46742fc86126ab2557275ba374f6f824e27d93b7995974ce53b5b78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f89f310f0887a1cedbf358813d3c00f28193c18427499f795a1f8e100c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000961d0bcd1421cefe1f9a81901decdf7c2fe514349f9d0653b4de1b760520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d80e847bc8c8f3735865983568a7e32deaf520a3a00aee5724b2c0c5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec122d7a504d59bafdfa54ff030ef45978ccd0bc4ce4ca50095a72759000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fd179b2438196f44f047bcedaf9bf916cd64b59ac6541e14545827440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e98135275b35f60d3cfd7a738936f101a461010e3a80822069e07a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea39db1bd69c13aa1ace6c6b499fffd197d716556f9607b68f9a0f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f175e4a92b76e129e798d68f9103ae307318ed1ddc3a7d969e722000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adb2d9803570fea361a2baa517e52fb3e6d5902ef4f8a106b6f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8f3e7e385595f954204b4d666a4fbcfc755868bda5f89fa38b42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068a69607c0e8ad3c5dfb2286671cb13081aa7c82f23b8df33d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000750abbe5da00d1d28bb0a8071079534edaa6699f0ae817b1d1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033dcbca3c35fda57d38359ebc32c5154f5451223c938b75f7e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000358ab51d5b10c17ad948cdbc942e0bdd5fe2715950c15e2dc200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001550356f412de8aa5609b3dbd6eca4e556d5311643e941d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000132c1790f3cf2c9c06103429ccce7ecb8d1b6e9b8d81422f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000743163f90733646d129f1b4a67ab0893e696a561526fe40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000556a8a41e84ff027ea49b1d1a4c6f824e8c16c0fe0d606000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002073f8fcfcb88543103374d8514707afa7f605147d62800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124f2dcd5fb8324dc0f42ffdbdeeaa778609ea9093bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007440c3934178d05766802124a92e83c1de311baa98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fa977d17c3c4ab449eac1761641b54a87e5e862f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000143aa94ac2bc832b55db9561a092c0b4bb71aff7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c65c3221827b03ecf9770c06cc7afc9d0a22668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2a879d40c36d21d106bc9fc9eb5a575aaf6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082088e5c0a7e393ec87eff028d2bbf379c7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eec5aa3f29ed9a4d5b0fd83968fb0b51fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000803be52909d1d5b7525af0d318bd09c160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f806144f7b60e75fa9dc8cfb85590b24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540ef5edb25739d58e35d900b56f46e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027fb46b7f76c69472f5fbf3b093430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218505f516ce0a84009f3619f290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd05f40367c4440c392de7689580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cd21b6a4dad80d08122aefb04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021212de540fd4d72cb7c861300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c4501aa9aea4165fb973c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024ece0d6a7d140db3c5d 0x3b081b24565d52ab6f05b028f8f0c20cd4fea5e4d8f71d02eaf46c112984bb1b134830511960f93c89f52cba8d51a7b25c55564bf 0x1b4cf47fd4b763c3dfb3c76cf5679b5358e708aece2a44de7228db2becbbbed8c83a2000906b4dc6fc53a1e6effd01d0437fa3d09,
  BSMonomPM.mk 56 0x3b071921821cfaf0a2 0x111783e4fc5964ac71a5 true 0x10619f37ff5c608fa731a49ba734fbbe8a78e43d0971767d259eea036f184171bb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b281b59ce9f67b588192cbc823c8758d1d3ce4325585987a1a5f60a2b22fa9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002075959024a8d24c0da97a50de47cce6971ef3a859d29a30dd81ff19c46db11581c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f5e6eb14e3359dfcadb5873e4080d1d870311c52b11a57d2b623c52e26ddaa5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a512949260f60f39bb40fe0b076a863908bea16850217af274d68e51796d5ac36a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059ffd2a27a3f13290907fea6ecc0f6d581ffb1d6ab7cf2d0cb6a991d7bf8f5fcc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000142743094522156d5fd13198cddced28f7f805394ce11e7b09a44f999c55efd80a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c97e8b6289e1cda6317aefd8db3fd03ec972d0a15fe07358bca964daa88f4270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001433bff26b1199b3bc0e9e1758714bf25ef93a997ab547294d11b303dbb3f75dec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e69b5afc52d67029d190f7b3e654808f67ce549bcccf8f05d1ed8aea98f1d022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c099d4bcdd004ea51248c98651b82c756375e379c1ff1483692b908f5fcbbdbe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c615e0735918aac67d7cc22591360e288fdd2c87aa757574d767f21f29d88500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a86ee840f34bfe5c4d072179e32aff601e10377e5731385e6f3431984a937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044ae4e53367df7b53f4fb321113b6aca77ecfc8685aa811090bf77d3aae2124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013db08685a76073fc7cb76dba2a14d07e7f03e6a075d3c84a88f551780776f580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b86ca674b7fef5f87e143571043df22197f6691becef07f759026bde92500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cb56cb001833b0fca7bb050e2f3d29b68e6507648d1c49895dd82d57d00be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004797f89563647f8d554b9a9dbd78b89eee89a4abe5cf37fa31eccbd2fcec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089237240defb097a5d82a46095c5b88ea5faadd7dfd246f954842407eab2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b66be5460ceadf6fae6ca2d96967a1cacdb929d2e929f3bce78b769ce7e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9ee93bacbe4a1cfc6f8e56042090bd9a6c5c947cf46e22c4d7e216a46400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e58afc6603ab1b977c6f16f6b173bfa1fc2f7135046eee8229d3ff8200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001323cfacd37da6503f8bd77f18aa18a9c7fc1150140e832659902aa9ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020357ab5c75cc96a84eaab11ae3b879f842bb066da13370d1b04480480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013752407163c6143a41a4e419d24a91ac759fcfd7a1e9658a0bb0e73000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b45aa973a831ade83803cba8b2af5f1d1f4c7beb92df7fc36768580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7db59f6a1404d528aae9deabb724b4377da449084aeec1d0bcd9e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a746813c839013362dfda92406999d7fbbe335946fa6e404c0f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b6d280c2c569075b445db1dcc3e60f8e2a4c68600810e9f8fee600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c69dbc2c7673771171a125078bcdee962034f773dd09a87e7dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d0c64944d132d1ab6665bc79d296aea7399d7b4a7b46b142c0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c785f1675efb42c7b11270ac56254777ed5cea2397739d9a3e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e42b052c73a016a182840340e456a51520b2d3aeb844bbb2f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005596dd8c36efbf13b943703607608c17b2ecdc3ce17b743740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096e164b0c5fd672de03dc2db0df8fb4a0b8fe52a21b98b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c9e31930b5c59fc381c841768234cc6d55de95ecf640480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000255cbb451574b9c16e8611a30d972acb2b97ada70bbe5200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000764c77385580907838cb9f6ced84bbe6bda88c45d977000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075cd90c5f6940343a830d3e3f5a7c990c641188457100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001750588c2115f085c1cd99748299df2c24261b96978000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001277193af576f414fb07ab0243581ac47521b5d5c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003714fc024609a63cb96f3dbdf399e0ad38b6271680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248aff7f9ae7f12dfdd11cdac09027c31c51c248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f2a674d91b157947c35c0967b016117973ebe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037b246c85526982d58615bd47abc9d80e14dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000744ba9f9f824d94aaf2a955dc0b9390d0a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e3ccb4c3969442eccd3bf559fce3b5c06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fdc611f107412fdfaad0fd9a42aa10340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f106b8d5a6bc647ac2c710b537f95900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000318a2d982a7927d18e6c4df42f1b618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001551c82a2c0ecc12fe578dbd7e23e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2edaf8254c3c9be1c4a0f706880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004af550ed643db04930fa256d2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c663031f0a07e5d07c032a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ad4d20cd620befc45eb6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019825798dcf872108cf6 0x830cf9bffae3047d398d24dd39a7ddf453c721e84b8bb3e92cf7501b78c20b8ddc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039b46390ed6b6e198c6b74e6d2bfd7b3e611400ee8d0e5adbfafea383644a9414000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054f0b4d6816d370ecb3a4c0aa55e94999e98c56269da8c500570e3542d1579443e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b2f3557e180e67609f29be95cf5f4eafa4cc6718261ec8e8f985751085b86fb100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0df7ad1bcf8aff9dff93a9994f967fc3572066074591d2c65953f6cf5cb88cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000945dd6e2b640c5901a7e4d9a3b412a51b18a18ed2effed120fb882420a45ecd48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015b0d35d440aee07adff3d7c0059788253a23b5970e22159ad9e07ba2b527e56500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e7d2fe951b859ad91d0eff8d12271e9f2d72d3f1c43768680bc7c4ee1d2d34b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001088fbfdddf7843abb204decea35cd10b383e2c6ea702620120243da39ea99e56c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c96e25fd08e6a57c19772070df9adb9f722b05fe895fbdfeefce32e44a60486c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007decbaa80848c2f9fb4c0fbd4d24070458d7c24c2e9d55a310e192262731bfcc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cf5dbf2d44877604f5b8ec9c399f015925b826199ab47ea26a7d7eb2c8e7d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000283074167cd4d33850a4cc386ea565054730cff848ce878fa0b8fac153d6e3b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000276c321f2e2e5a359b5acd0282c941cb330818c9db3704372111f4b599cf5e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009077aaf4717d5a05d2d395b37834553e4a76071f65269ffd59d97921150ed80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a04dd7a823b8f44dfd3eb154b35fd4f6b6f989150ad528fb279541783acd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a79e5556cbf73e650f9cd234071547adb9ee72849ebc4207f370dd33b95800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da244a114141ee304e23aea4c35a8a99e1c23d0b20119b1e0b793c0763f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e536ab440c052163cf1cb1387d14743cfc25486a5f74ac2a82364864de80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004166c94af2068cac27997ca35a6b7997544deaaaa0d54419004b1ad8110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000451b7ef5c3fb1dbe5b95088b6b9b4341deaeaa0f416cbec42479753cb7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006dbd46b008a58f89ec063e300ee14413729035ad6ae788dfb53f03e4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f9fa60b6a3ba8b64dec209f0e23cdb5434a778751aed5c6d4c429bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008de9a64b4aa8f1a39bd18168a625117caaf15938343844cbad15254a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000479212baf4c1dc2d5be0aed14242892c236a1982d17de6c8446dd6f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ec871e878e300409b13835f06f60b9e3844eeb0440e09370587bd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000328a82b69af81f49a6a8731587ab6b6750ad7e6776dbe2e402a788000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000706fa7f86f8cab293b3ae1e7b60493c55d65fd766f8b2cce7a13a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c2b4ddc2c33589a2f8ab2c6a95e0950ea9dbcefa4416564354d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000457c680c2aba8962e372d814a4c0b37f707243bbe9684891e62800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6d3df2db79ec5ce80c6943560b36d05b71fd2ddf57d7ccd9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021b096d1d1e7f5a3cd0b1b27ac34fe30131d993c16d6b042610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000458bf310537ba58b810c984b340f5ffa539a0e20810fa806c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc522c7e65c4ad5ef8d44f9a7a73b3258e5a81d1844e5220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001350cc79215e8f4cdf6abebdd5385ce7a484d7e95c4456000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c2207fb897d9da8fc1fc58a8feec8d8fbda8f70f8f7fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044429ff7c772aeba35cfb8464664ae99cdbab738113d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d98335d26fff7c7a606f6cbc7fc5bf7bb1c2172b83800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0047da70cccb1abf8a0e2a7bc088d774a4845ba14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002533b9b4b9a958d2b082fb07aacfc4341dcc193c760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ac8cf81e0641e6fd3a8c206b1de6acf2956de21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b6d7101f086a59aebefb607dd2977cd55c99000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002eb9626bfd8385e689ab8eb216d523045476f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e2288b30092637c82400011332550a3c482e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d76c7bdc2f9267c9b2005846221434f63a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f54907f1f8d25421e2fc8bcfb25f6d9bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039319593f23abd5fbc76c44587dbe200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049808c4826eebddf7da46c253defed760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221c837c73d5fd6a3f9c2bf08216160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd97d76ea6890db6b12eeb3dbb1300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b294ccaafb3beb1a0b0236ac1e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b277e2779c465182d7d7c8560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017682497cb66ca15d68baeac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062008d042cc87948a8429c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000165b03fd8b7655159cbf 0x127b0c0b11dca6a5a4fd7d13bceae4ec130693eb45882b32d4e6bea8a1281303643fb8d6f4d12a20396353da7211b8c57f7c0c5ce2 0x88a86c598fad727945f13daf0718202c4893da91c55ed09aeb78f35c048e58f2910521c843e85528bc1df2af48e2c0a086cc0381b
]

private theorem bx_HH_3_hne :
    (bsSlice 12 4 raw_sep_bH_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem bx_HH_3_hp0 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice 12 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_HH_3_r0) = true := by decide +kernel

private theorem bx_HH_3_hp1 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (12 + 1) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_HH_3_r1) = true := by decide +kernel

private theorem bx_HH_3_hp2 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice (12 + 2) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_HH_3_r2) = true := by decide +kernel

private theorem bx_HH_3_hp3 :
    bBSTube2DListEq (bsBCxT2DSubFast10 false (bsSlice ((12 + 2) + 1) 1 raw_sep_bH_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt bx_HH_3_r3) = true := by decide +kernel

private theorem bx_HH_3_hpm :
    bBSMonomPMListEq (bsChunkPMsPos litMctx56 12 4 raw_sep_bH_cH_2a_uvs) bx_HH_3_pms = true := by decide +kernel

private theorem bx_HH_3_hs0 :
    bsCheckSliceFast 56 80 8 0 bx_HH_3_pms ((bx_HH_3_r0 ++ bx_HH_3_r1) ++ (bx_HH_3_r2 ++ bx_HH_3_r3)) st_HH_bxc3.1 11788489903287779 = true := by decide +kernel

private theorem bx_HH_3_hs1 :
    bsCheckSliceFast 56 80 8 8 bx_HH_3_pms ((bx_HH_3_r0 ++ bx_HH_3_r1) ++ (bx_HH_3_r2 ++ bx_HH_3_r3)) st_HH_bxc3.1 2797039805822002 = true := by decide +kernel

private theorem bx_HH_3_hs2 :
    bsCheckSliceFast 56 80 8 16 bx_HH_3_pms ((bx_HH_3_r0 ++ bx_HH_3_r1) ++ (bx_HH_3_r2 ++ bx_HH_3_r3)) st_HH_bxc3.1 148564355687166 = true := by decide +kernel

private theorem bx_HH_3_hs3 :
    bsCheckSliceFast 56 80 8 24 bx_HH_3_pms ((bx_HH_3_r0 ++ bx_HH_3_r1) ++ (bx_HH_3_r2 ++ bx_HH_3_r3)) st_HH_bxc3.1 880579441025 = true := by decide +kernel

private theorem bx_HH_3_hs4 :
    bsCheckSliceFast 56 80 8 32 bx_HH_3_pms ((bx_HH_3_r0 ++ bx_HH_3_r1) ++ (bx_HH_3_r2 ++ bx_HH_3_r3)) st_HH_bxc3.1 342273161173 = true := by decide +kernel

private theorem bx_HH_3_hs5 :
    bsCheckSliceFast 56 80 8 40 bx_HH_3_pms ((bx_HH_3_r0 ++ bx_HH_3_r1) ++ (bx_HH_3_r2 ++ bx_HH_3_r3)) st_HH_bxc3.1 236705555068 = true := by decide +kernel

private theorem bx_HH_3_hs6 :
    bsCheckSliceFast 56 80 8 48 bx_HH_3_pms ((bx_HH_3_r0 ++ bx_HH_3_r1) ++ (bx_HH_3_r2 ++ bx_HH_3_r3)) st_HH_bxc3.1 112063834635 = true := by decide +kernel

private theorem bx_HH_3_hs7 :
    bsCheckSliceFast 56 80 8 56 bx_HH_3_pms ((bx_HH_3_r0 ++ bx_HH_3_r1) ++ (bx_HH_3_r2 ++ bx_HH_3_r3)) st_HH_bxc3.1 38111065639 = true := by decide +kernel

private theorem bx_HH_3_hs8 :
    bsCheckSliceFast 56 80 8 64 bx_HH_3_pms ((bx_HH_3_r0 ++ bx_HH_3_r1) ++ (bx_HH_3_r2 ++ bx_HH_3_r3)) st_HH_bxc3.1 6413072831 = true := by decide +kernel

private theorem bx_HH_3_hs9 :
    bsCheckSliceFast 56 80 8 72 bx_HH_3_pms ((bx_HH_3_r0 ++ bx_HH_3_r1) ++ (bx_HH_3_r2 ++ bx_HH_3_r3)) st_HH_bxc3.1 489269512 = true := by decide +kernel

private theorem bx_HH_3_hj :
    bsCheckConv80JoinFast bx_HH_3_pms ((bx_HH_3_r0 ++ bx_HH_3_r1) ++ (bx_HH_3_r2 ++ bx_HH_3_r3)) st_HH_bxc3 (11788489903287779 + 2797039805822002) (148564355687166 + 880579441025) (342273161173 + 236705555068) (112063834635 + 38111065639) (6413072831 + 489269512) = true := by decide +kernel

theorem cert_HH_bxc3 :
    bTube2DEq (fStageBCxChunk false 12 4 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_HH_bxc3 = true :=
  cert_fStageBCxChunk_v10 false 12 raw_sep_bpH_cH_2a_uvs raw_sep_bH_cH_2a_uvs lit_pURev_bpH_cH_2a
    bx_HH_3_r0 bx_HH_3_r1 bx_HH_3_r2 bx_HH_3_r3 bx_HH_3_pms st_HH_bxc3 11788489903287779 2797039805822002 148564355687166 880579441025 342273161173 236705555068 112063834635 38111065639 6413072831 489269512
    eq_pURev_bpH_cH_2a bx_HH_3_hne bx_HH_3_hp0 bx_HH_3_hp1 bx_HH_3_hp2 bx_HH_3_hp3 bx_HH_3_hpm bx_HH_3_hs0 bx_HH_3_hs1 bx_HH_3_hs2 bx_HH_3_hs3 bx_HH_3_hs4 bx_HH_3_hs5 bx_HH_3_hs6 bx_HH_3_hs7 bx_HH_3_hs8 bx_HH_3_hs9 bx_HH_3_hj

end TruthMines.UnconditionalPrimeGaps
